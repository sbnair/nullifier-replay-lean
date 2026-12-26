/-!
# Model of `ZeroHumanEVMVerifier.verifyReceipt`

Hand-written model of `contracts/ZeroHumanEVMVerifier.sol` (commit ea84c19).

The signature is idealised: `issued m = true` means "the attestor key signed
message `m`". `ecrecover(..) == edgeAttestor` is modelled as `issued m`, so
forgery is impossible *by assumption*. Hashing is modelled as collision-free.
-/
namespace NullifierReplay.Contract

abbrev Addr := Nat
abbrev Nullifier := Nat
local notation "Time" => Nat

/-- Call environment: `msg.sender`, `block.timestamp`, `block.chainid`, `address(this)`. -/
structure Env where
  sender  : Addr
  now     : Time
  chainId : Nat
  self    : Addr
deriving DecidableEq, Repr

structure Receipt where
  nullifier : Nullifier
  expiry    : Time
deriving DecidableEq, Repr

/-- What the attestor signs. `contract` is `none` in the deployed code, because
the Solidity digest omits `address(this)`. -/
structure Msg where
  account   : Addr
  nullifier : Nullifier
  expiry    : Time
  chainId   : Nat
  contract  : Option Addr
deriving DecidableEq, Repr

inductive Err | expired | replay | badSig
deriving DecidableEq, Repr

/-- The nullifiers marked in `usedNullifiers`. -/
abbrev Storage := List Nullifier

/-- How a digest is built from a call. -/
abbrev Digest := Env → Receipt → Msg

/-- Digest used by the current Solidity code. -/
def digestV62 : Digest := fun e r =>
  ⟨e.sender, r.nullifier, r.expiry, e.chainId, none⟩

/-- Proposed digest: also binds `address(this)` (as an EIP-712 domain does). -/
def digestFixed : Digest := fun e r =>
  ⟨e.sender, r.nullifier, r.expiry, e.chainId, some e.self⟩

/-- `verifyReceipt`, with the three `require`s in source order. -/
def verify (d : Digest) (issued : Msg → Bool) (S : Storage) (e : Env) (r : Receipt) :
    Except Err Storage :=
  if r.expiry < e.now then .error .expired
  else if r.nullifier ∈ S then .error .replay
  else if issued (d e r) then .ok (r.nullifier :: S)
  else .error .badSig

/-- A receipt is accepted **iff** it is unexpired, unused and signed. -/
theorem verify_ok_iff {d issued S e r S'} :
    verify d issued S e r = .ok S' ↔
      e.now ≤ r.expiry ∧ r.nullifier ∉ S ∧ issued (d e r) = true ∧
        S' = r.nullifier :: S := by
  unfold verify
  split
  · next hexp => exact ⟨fun h => by simp at h, fun h => absurd h.1 (by omega)⟩
  · next hexp =>
    split
    · next hused => exact ⟨fun h => by simp at h, fun h => absurd hused h.2.1⟩
    · next hused =>
      split
      · next hsig =>
        refine ⟨fun h => ?_, fun h => by rw [h.2.2.2]⟩
        injection h with h
        exact ⟨by omega, hused, hsig, h.symm⟩
      · next hsig => exact ⟨fun h => by simp at h, fun h => absurd h.2.2.1 hsig⟩

/-- Run a sequence of transactions. A revert leaves storage unchanged.
Returns the final storage and the accepted nullifiers, in order. -/
def run (d : Digest) (issued : Msg → Bool) :
    Storage → List (Env × Receipt) → Storage × List Nullifier
  | S, [] => (S, [])
  | S, (e, r) :: rest =>
    match verify d issued S e r with
    | .ok S' => ((run d issued S' rest).1, r.nullifier :: (run d issued S' rest).2)
    | .error _ => run d issued S rest

/-- Nothing already used is ever accepted, and no nullifier is accepted twice. -/
theorem run_fresh_nodup (d : Digest) (issued : Msg → Bool) (txs : List (Env × Receipt)) :
    ∀ S, (∀ n ∈ (run d issued S txs).2, n ∉ S) ∧ (run d issued S txs).2.Nodup := by
  induction txs with
  | nil => intro S; simp [run]
  | cons tx rest ih =>
    intro S
    obtain ⟨e, r⟩ := tx
    cases h : verify d issued S e r with
    | error err => simpa [run, h] using ih S
    | ok S' =>
      obtain ⟨_, hnot, _, rfl⟩ := verify_ok_iff.mp h
      obtain ⟨hf, hn⟩ := ih (r.nullifier :: S)
      simp only [run, h]
      refine ⟨?_, ?_⟩
      · intro n hmem
        rcases List.mem_cons.mp hmem with rfl | hmem
        · exact hnot
        · exact fun hs => hf n hmem (List.mem_cons_of_mem _ hs)
      · refine List.nodup_cons.mpr ⟨?_, hn⟩
        exact fun hmem => hf _ hmem (List.mem_cons_self ..)

/-- **C1. No replay within one deployment**, for every transaction sequence,
sender, time and attestor behaviour. -/
theorem no_replay (d : Digest) (issued : Msg → Bool) (S : Storage)
    (txs : List (Env × Receipt)) : (run d issued S txs).2.Nodup :=
  (run_fresh_nodup d issued txs S).2

/-- Used nullifiers stay used. -/
theorem used_monotone (d : Digest) (issued : Msg → Bool) (txs : List (Env × Receipt)) :
    ∀ S n, n ∈ S → n ∈ (run d issued S txs).1 := by
  induction txs with
  | nil => intro S n h; simpa [run] using h
  | cons tx rest ih =>
    intro S n hn
    obtain ⟨e, r⟩ := tx
    cases h : verify d issued S e r with
    | error err => simpa [run, h] using ih S n hn
    | ok S' =>
      obtain ⟨_, _, _, rfl⟩ := verify_ok_iff.mp h
      simpa [run, h] using ih _ n (List.mem_cons_of_mem _ hn)

/-- **C2. A stolen receipt is useless to another account.** Acceptance implies
the attestor signed for exactly this sender, nullifier, expiry and chain. -/
theorem accepted_was_issued_to_sender {issued S e r S'}
    (h : verify digestV62 issued S e r = .ok S') :
    issued ⟨e.sender, r.nullifier, r.expiry, e.chainId, none⟩ = true :=
  (verify_ok_iff.mp h).2.2.1

/-- **C3. FINDING: cross-deployment replay.** Any receipt accepted by one
deployment is also accepted by every other deployment on the same chain with the
same attestor, if the nullifier is unused there. -/
theorem cross_deployment_replay {issued S e r S'}
    (h : verify digestV62 issued S e r = .ok S')
    (otherContract : Addr) (T : Storage) (hT : r.nullifier ∉ T) :
    verify digestV62 issued T { e with self := otherContract } r
      = .ok (r.nullifier :: T) := by
  obtain ⟨h1, _, h3, _⟩ := verify_ok_iff.mp h
  exact verify_ok_iff.mpr ⟨h1, hT, h3, rfl⟩

/-- **C4. FIX.** With `address(this)` in the digest, a deployment rejects every
receipt if the attestor never signed for that deployment. -/
theorem fixed_blocks_cross_deployment {issued : Msg → Bool} {A : Addr}
    (onlyA : ∀ m, issued m = true → m.contract = some A)
    {e : Env} (hne : e.self ≠ A) (T : Storage) (r : Receipt) (T' : Storage) :
    verify digestFixed issued T e r ≠ .ok T' := by
  intro h
  have := onlyA _ (verify_ok_iff.mp h).2.2.1
  simp [digestFixed] at this
  exact hne this

/-- **C5. FINDING: no renewal.** After a nullifier is accepted, every later
receipt carrying it is rejected, including a newly signed one with a later
expiry. With a deterministic per-app nullifier, a user can attest only once, ever. -/
theorem no_renewal {d issued S e r S'} (h : verify d issued S e r = .ok S')
    (later : List (Env × Receipt)) (e2 : Env) (r2 : Receipt)
    (same : r2.nullifier = r.nullifier) (S2 : Storage) :
    verify d issued (run d issued S' later).1 e2 r2 ≠ .ok S2 := by
  intro h2
  obtain ⟨_, _, _, rfl⟩ := verify_ok_iff.mp h
  have hused := used_monotone d issued later (r.nullifier :: S) r.nullifier List.mem_cons_self
  exact (verify_ok_iff.mp h2).2.1 (by rw [same]; exact hused)

/-- **C6. FINDING: single point of trust.** If the attestor key is compromised
(it signs anything), every unexpired receipt with an unused nullifier is accepted. -/
theorem compromised_attestor (d : Digest) (S : Storage) (e : Env) (r : Receipt)
    (hexp : e.now ≤ r.expiry) (hnew : r.nullifier ∉ S) :
    verify d (fun _ => true) S e r = .ok (r.nullifier :: S) :=
  verify_ok_iff.mpr ⟨hexp, hnew, rfl, rfl⟩

end NullifierReplay.Contract
