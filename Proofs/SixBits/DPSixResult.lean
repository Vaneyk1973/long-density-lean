import DPSixTheory
import DPSixAll
open Frankl.Literature.LongAudit

namespace LongReplay.Six

/-- Long Section 8, six-bit calculation only. The first class has size one.
The score and the minimum ratio are evaluated over the rationals. -/
theorem six_bit_numeric (xs : List ℕ) (hs : (1 :: xs).Pairwise (· ≤ ·))
    (hk : (1 :: xs).sum ≤ 21) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 5 ∧ rounded (fun j => F j j) (1 :: xs) l ≤ 2/3 := by
  exact score_of_check xs
    (List.all_eq_true.mp all_checked xs ((mem_tails xs).mpr ⟨hs, hk⟩))

/-- Apply the even rounding step to any sign sum dominated by the five cuts. -/
theorem six_bit_even (xs : List ℕ) (hs : (1 :: xs).Pairwise (· ≤ ·))
    (hk : (1 :: xs).sum ≤ 21) (t : ℤ)
    (ht : ∀ l : ℕ, 1 ≤ l → l ≤ 5 → 2 * (t : ℚ) ≤
      score (fun j => F j j) (ratio (fun j => F j j) (1 :: xs).sum) l 0 (1 :: xs)) :
    2 * (t : ℚ) + 4/3 * (1 :: xs).length ≤ 2/3 := by
  obtain ⟨l, hl, hr, h⟩ := six_bit_numeric xs hs hk
  exact even_bound _ _ l h t (ht l hl hr)

#print axioms six_bit_numeric
#print axioms six_bit_even
#print axioms distinct_count
end LongReplay.Six
