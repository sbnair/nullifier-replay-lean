/-!
# Nullifier rules: how many accounts can one credential open?

A site registers a nullifier if its proof check passes and it is unused.
We compare the v6.2 rule (hash of a fresh random nonce) with a rule that proves
the nullifier was derived from an enrolled secret.
-/
namespace NullifierReplay.Nullifier

abbrev Secret := Nat
abbrev Ctx := Nat
abbrev Nonce := Nat
abbrev Null := Nat

/-- Process registrations; return the accounts opened. `ok` is the proof check. -/
def register (ok : Null → Prop) [DecidablePred ok] : List Null → List Null → List Null
  | _, [] => []
  | used, n :: rest =>
    if ok n ∧ n ∉ used then n :: register ok (n :: used) rest
    else register ok used rest

theorem register_spec (ok : Null → Prop) [DecidablePred ok] (reqs : List Null) :
    ∀ used, (∀ n ∈ register ok used reqs, ok n ∧ n ∉ used) ∧
      (register ok used reqs).Nodup := by
  induction reqs with
  | nil => intro used; simp [register]
  | cons n rest ih =>
    intro used
    by_cases h : ok n ∧ n ∉ used
    · obtain ⟨hf, hn⟩ := ih (n :: used)
      simp only [register, ite_eq_left h]
      refine ⟨?_, List.nodup_cons.mpr ⟨?_, hn⟩⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact h
        · exact ⟨(hf m hm).1, fun hu => (hf m hm).2 (List.mem_cons_of_mem _ hu)⟩
      · exact fun hm => (hf n hm).2 (List.mem_cons_self ..)
    · simpa [register, ite_eq_right h] using ih used

/-- If every request is new, distinct and passes the check, all are registered. -/
theorem register_all (ok : Null → Prop) [DecidablePred ok] (reqs : List Null) :
    ∀ used, reqs.Nodup → (∀ n ∈ reqs, ok n ∧ n ∉ used) →
      register ok used reqs = reqs := by
  induction reqs with
  | nil => intros; rfl
  | cons n rest ih =>
    intro used hnd hall
    obtain ⟨hnr, hnd'⟩ := List.nodup_cons.mp hnd
    have hn := hall n (List.mem_cons_self ..)
    simp only [register, ite_eq_left hn]
    congr 1
    refine ih (n :: used) hnd' fun m hm => ?_
    have hm' := hall m (List.mem_cons_of_mem _ hm)
    refine ⟨hm'.1, fun hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hnr hm
    · exact hm'.2 hu

/-- v6.2: the nullifier hashes context, time and a **fresh nonce**. No device
secret appears in it, and no check ties it to one, so `ok` is always true. -/
def nullV62 (H : Ctx → Nat → Nonce → Null) (c : Ctx) (t : Nat) (nonce : Nonce) : Null :=
  H c t nonce

/-- **N1. FINDING: unlimited accounts.** For every `k`, one device can open `k`
accounts in one app, at one instant, by drawing `k` nonces. (`hH`: distinct nonces
give distinct hashes. Real nonces are 256-bit, so `k` is bounded only by hash size.) -/
theorem v62_unbounded_sybil (H : Ctx → Nat → Nonce → Null)
    (hH : ∀ c t a b, H c t a = H c t b → a = b) (c : Ctx) (t k : Nat) :
    (register (fun _ => True) [] ((List.range k).map (nullV62 H c t))).length = k := by
  rw [register_all]
  · simp
  · refine List.pairwise_map.mpr ?_
    exact List.Pairwise.imp (fun hne heq => hne (hH c t _ _ heq)) List.nodup_range
  · simp

/-- Fixed rule. The ZK statement is: "I know an enrolled secret `s` with
`N = F s ctx`". Soundness of the proof system is the modelling assumption. -/
def Bound (F : Secret → Ctx → Null) (enrolled : List Secret) (c : Ctx) (n : Null) : Prop :=
  ∃ s ∈ enrolled, n = F s c

instance (F : Secret → Ctx → Null) (enrolled : List Secret) (c : Ctx) :
    DecidablePred (Bound F enrolled c) := fun n =>
  inferInstanceAs (Decidable (∃ s ∈ enrolled, n = F s c))

theorem nodup_length_le {l : List Nat} : ∀ {m : List Nat}, l.Nodup → (∀ x ∈ l, x ∈ m) →
    l.length ≤ m.length := by
  induction l with
  | nil => intros; simp
  | cons a l ih =>
    intro m hnd hsub
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have ham := hsub a (List.mem_cons_self ..)
    have := @ih (m.erase a) hnd' fun x hx =>
      (List.mem_erase_of_ne (fun h => ha (by rw [← h]; exact hx))).mpr (hsub x (List.mem_cons_of_mem _ hx))
    have hlen := List.length_erase_of_mem ham
    have hpos := List.length_pos_of_mem ham
    simp only [List.length_cons]
    omega

/-- **N2. FIX: Sybil bound.** For any request sequence, an app opens at most one
account per enrolled credential. Needs proof soundness only, not collision resistance. -/
theorem fixed_sybil_bound (F : Secret → Ctx → Null) (enrolled : List Secret) (c : Ctx)
    (reqs : List Null) :
    (register (Bound F enrolled c) [] reqs).length ≤ enrolled.length := by
  obtain ⟨hf, hn⟩ := register_spec (Bound F enrolled c) reqs []
  have h := @nodup_length_le _ (enrolled.map (F · c)) hn fun x hx => by
    obtain ⟨s, hs, rfl⟩ := (hf x hx).1
    exact List.mem_map_of_mem (f := (F · c)) hs
  simpa using h

/-- **N3. FIX: honest users are not blocked by others.** If `F` is collision-free
within a context, all enrolled users can register, once each. -/
theorem fixed_no_false_rejection (F : Secret → Ctx → Null)
    (hF : ∀ c a b, F a c = F b c → a = b) (enrolled : List Secret)
    (hnd : enrolled.Nodup) (c : Ctx) :
    register (Bound F enrolled c) [] (enrolled.map (F · c)) = enrolled.map (F · c) := by
  apply register_all
  · refine List.pairwise_map.mpr ?_
    exact List.Pairwise.imp (fun hne heq => hne (hF c _ _ heq)) hnd
  · intro n hn
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hn
    exact ⟨⟨s, hs, rfl⟩, by simp⟩

end NullifierReplay.Nullifier
