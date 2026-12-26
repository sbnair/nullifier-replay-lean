/-!
# Replay rules for web tokens

Compares the v6.2 offline check, a 300-second window on its own, and a window
plus a single-use challenge issued by the verifier.
-/
namespace NullifierReplay.Freshness

local notation "Time" => Nat
def window : Nat := 300

/-- A token. `prefixOk`: the last field starts with `P384_MLDSA65_`.
`sigValid`: a real signature check over the token would pass. -/
structure Token where
  ts       : Time
  prefixOk : Bool
  sigValid : Bool
deriving DecidableEq, Repr

/-- `runV()` in `index.html`: looks only at the format. -/
def offlineV62 (t : Token) (_now : Time) : Bool := t.prefixOk

/-- **F1. FINDING.** The offline check accepts an unsigned token of any age. -/
theorem offline_accepts_forged_and_expired (ts now : Time) :
    offlineV62 ⟨ts, true, false⟩ now = true := rfl

/-- The documented rule: valid signature and a 300-second window. -/
def windowOnly (t : Token) (now : Time) : Bool :=
  t.sigValid && decide (t.ts ≤ now) && decide (now ≤ t.ts + window)

/-- **F2. FINDING.** A window alone does not stop replay: an accepted token is
accepted again at every later moment inside the window. -/
theorem window_only_replayable {t : Token} {now later : Time}
    (h : windowOnly t now = true) (h1 : now ≤ later) (h2 : later ≤ t.ts + window) :
    windowOnly t later = true := by
  simp only [windowOnly, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨⟨h.1.1, by omega⟩, h2⟩

/-! ## Fix: single-use challenge -/

/-- Verifier state: next unused challenge id, and issue time of each open one. -/
structure State where
  next : Nat
  openAt : Nat → Option Time

def init : State := ⟨0, fun _ => none⟩

inductive Action
  | issue  (now : Time)
  | submit (challenge : Nat) (sigValid : Bool) (now : Time)

/-- Accept only a validly signed, open, in-window challenge. -/
def accepts (s : State) (c : Nat) (sigValid : Bool) (now : Time) : Bool :=
  match s.openAt c with
  | none => false
  | some t => sigValid && decide (t ≤ now) && decide (now ≤ t + window)

def close (s : State) (c : Nat) : State :=
  { s with openAt := fun i => if i = c then none else s.openAt i }

def step (s : State) : Action → State
  | .issue now => ⟨s.next + 1, fun i => if i = s.next then some now else s.openAt i⟩
  | .submit c v now => if accepts s c v now then close s c else s

def exec (s : State) (as : List Action) : State := as.foldl step s

/-- Only issued ids can be open. -/
def Inv (s : State) : Prop := ∀ c, s.next ≤ c → s.openAt c = none

theorem inv_step {s : State} (h : Inv s) (a : Action) : Inv (step s a) := by
  cases a with
  | issue now =>
    intro c hc
    simp only [step] at *
    rw [ite_eq_right (by omega)]
    exact h c (by omega)
  | submit c v now =>
    simp only [step]
    split
    · intro i hi
      simp only [close] at *
      split
      · rfl
      · exact h i hi
    · exact h

theorem inv_exec (as : List Action) : ∀ {s : State}, Inv s → Inv (exec s as) := by
  induction as with
  | nil => intro s h; exact h
  | cons a as ih => intro s h; exact ih (inv_step h a)

/-- An issued and closed id stays closed. -/
def Spent (s : State) (c : Nat) : Prop := c < s.next ∧ s.openAt c = none

theorem spent_step {s : State} {c : Nat} (h : Spent s c) (a : Action) : Spent (step s a) c := by
  obtain ⟨h1, h2⟩ := h
  cases a with
  | issue now =>
    refine ⟨by simp only [step]; omega, ?_⟩
    simp only [step]
    rw [ite_eq_right (by omega)]
    exact h2
  | submit i v now =>
    simp only [step]
    split
    · refine ⟨h1, ?_⟩
      simp only [close]
      split
      · rfl
      · exact h2
    · exact ⟨h1, h2⟩

theorem spent_exec (as : List Action) : ∀ {s : State} {c : Nat}, Spent s c → Spent (exec s as) c := by
  induction as with
  | nil => intro s c h; exact h
  | cons a as ih => intro s c h; exact ih (spent_step h a)

/-- **F3. FIX: accepted at most once.** From any reachable state, once a challenge
is accepted it is never accepted again, whatever happens in between. -/
theorem challenge_single_use (before later : List Action) (c : Nat) (v v2 : Bool)
    (now now2 : Time) (h : accepts (exec init before) c v now = true) :
    accepts (exec (step (exec init before) (.submit c v now)) later) c v2 now2 = false := by
  have hinv : Inv (exec init before) := inv_exec before (fun _ _ => rfl)
  have hlt : c < (exec init before).next := by
    refine Nat.lt_of_not_le fun hle => ?_
    simp [accepts, hinv c hle] at h
  have hs : Spent (step (exec init before) (.submit c v now)) c := by
    simp only [step, ite_eq_left h]
    exact ⟨hlt, by simp [close]⟩
  simp [accepts, (spent_exec later hs).2]

/-- **F4. FIX: accepted means signed and fresh.** -/
theorem accepted_is_signed_and_fresh {s : State} {c : Nat} {v : Bool} {now : Time}
    (h : accepts s c v now = true) :
    v = true ∧ ∃ t, s.openAt c = some t ∧ t ≤ now ∧ now ≤ t + window := by
  unfold accepts at h
  split at h
  · simp at h
  · next t ht =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, t, ht, h.1.2, h.2⟩

/-- **F5. FIX: honest users get in.** A signed reply inside the window to a
just-issued challenge is accepted, so the fix is not vacuous. -/
theorem honest_accepted (s : State) (t now : Time) (h1 : t ≤ now) (h2 : now ≤ t + window) :
    accepts (step s (.issue t)) s.next true now = true := by
  simp [accepts, step, h1, h2]

end NullifierReplay.Freshness
