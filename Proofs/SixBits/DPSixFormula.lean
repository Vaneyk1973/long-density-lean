import DPSixResult

namespace LongReplay.Six
open Frankl.Literature.LongAudit

theorem score_eq_sum (f : ℕ → ℕ) (c : ℚ) (l z : ℕ) (js : List ℕ) :
    score f c l z js =
      ∑ i ∈ Finset.range js.length,
        let j := js.getD i 0
        let tau := min 1 (max 0 (2 - (j : ℚ) / l))
        (1 - c * tau) * (2 * f j / (j : ℚ)) -
          (boundary f (z + (js.take (i+1)).sum) - boundary f (z + (js.take i).sum)) /
            max j l := by
  induction js generalizing z with
  | nil => simp [score]
  | cons j js ih =>
    rw [score, ih, List.length_cons, Finset.sum_range_succ', add_comm]
    simp only [List.take_succ_cons, List.getD_cons_succ, List.getD_cons_zero, List.take_zero,
      List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc]

/-- The displayed Section 8 inequality. The sum uses indices starting at zero. -/
theorem six_bit_section (xs : List ℕ) (hs : (1 :: xs).Pairwise (· ≤ ·))
    (hk : (1 :: xs).sum ≤ 21) :
    let js := 1 :: xs
    let Q := fun m : ℕ => 6 * (m : ℚ) - 2 * F m m
    let Z := fun i => (js.take i).sum
    ∃ c : ℚ, (∀ x, x ≤ c ↔ x ≤ 1 ∧ ∀ m, 1 ≤ m → m ≤ 64-js.sum → x ≤ Q m / m) ∧
      ∃ l : ℕ, 1 ≤ l ∧ l ≤ 5 ∧
        let bound := ∑ i ∈ Finset.range js.length,
          let j := js.getD i 0
          let tau := min 1 (max 0 (2 - (j : ℚ) / l))
          (1 - c * tau) * (2 * F j j / (j : ℚ)) -
            (Q (Z (i+1)) - Q (Z i)) / max j l
        2 * ((bound / 2).floor : ℚ) + 4/3 * js.length ≤ 2/3 := by
  obtain ⟨l, hl, hr, h⟩ := six_bit_numeric xs hs hk
  refine ⟨ratio (fun j => F j j) (1::xs).sum, ratio_spec _ _, l, hl, hr, ?_⟩
  rw [rounded, score_eq_sum] at h
  simp only [Nat.zero_add] at h
  exact h

#print axioms six_bit_section
end LongReplay.Six
