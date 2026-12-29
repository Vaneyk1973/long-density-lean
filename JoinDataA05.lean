import JoinGrid

namespace Frankl.Literature.LongAudit

def zsA05 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48]

theorem gridA05 : JoinGridOK 5 32 (joinGrid zsA05 192) ((1 : ℝ) / 4) := by
  have checked : JoinGridQ 5 32 192 zsA05 ((1 : ℚ) / 4) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 32 192 zsA05 ((1 : ℚ) / 4) checked

theorem ratioA05 : JoinRatioTests 5 ((11 : ℝ) / 48) ((2 : ℝ) / 3) := by
  have checked : JoinRatioQ 5 ((11 : ℚ) / 48) ((2 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((11 : ℚ) / 48) ((2 : ℚ) / 3) checked

end Frankl.Literature.LongAudit
