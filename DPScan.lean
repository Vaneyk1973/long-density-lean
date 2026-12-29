import ReplayTypes

namespace LongReplay
open LongCert

def asScore : Option Int → WithBot Int
  | none => ⊥
  | some a => ↑a

private theorem step_bounds (a b : Option Int) :
    asScore a ≤ asScore (stepMax a b) ∧ asScore b ≤ asScore (stepMax a b) := by
  cases a <;> cases b <;> simp [stepMax, asScore]

/-- Every returned scan entry witnesses the existence of both input entries
at every earlier column, and dominates the corresponding transition. -/
theorem scan_bounds (xs : List (Option Int)) (vs : List Int) (lo hi k : Nat)
    (best z : Option Int) (s : Nat) (hz : (scan xs vs lo hi k best)[s]? = some z) :
    asScore best ≤ asScore z ∧ ∀ j ≤ s, ∃ a v, xs[j]? = some a ∧ vs[j]? = some v ∧
      asScore (cell a v lo hi (k+j)) ≤ asScore z := by
  induction s generalizing xs vs k best with
  | zero =>
    cases xs with
    | nil => simp [scan] at hz
    | cons a xs =>
      cases vs with
      | nil => simp [scan] at hz
      | cons v vs =>
        simp [scan] at hz
        subst z
        exact ⟨(step_bounds _ _).1, fun j hj => by
          obtain rfl := Nat.eq_zero_of_le_zero hj
          exact ⟨a, v, rfl, rfl, (step_bounds _ _).2⟩⟩
  | succ s ih =>
    cases xs with
    | nil => simp [scan] at hz
    | cons a xs =>
      cases vs with
      | nil => simp [scan] at hz
      | cons v vs =>
        simp only [scan, List.getElem?_cons_succ] at hz
        obtain ⟨hb, h⟩ := ih xs vs (k+1) _ hz
        refine ⟨(step_bounds _ _).1.trans hb, ?_⟩
        rintro (_ | j) hj
        · exact ⟨a, v, rfl, rfl, (step_bounds _ _).2.trans hb⟩
        · rw [show k + (j+1) = k+1+j by omega]
          exact h j (Nat.le_of_succ_le_succ hj)

end LongReplay
