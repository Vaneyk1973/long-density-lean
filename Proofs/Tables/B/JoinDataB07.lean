import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB07 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36]

theorem gridB07 : JoinGridOK 5 24 (joinGrid zsB07 192) ((3 : ℝ) / 16) := by
  have checked : JoinGridQ 5 24 192 zsB07 ((3 : ℚ) / 16) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 24 192 zsB07 ((3 : ℚ) / 16) checked

theorem ratioB07 : JoinRatioTests 5 ((11 : ℝ) / 64) ((32 : ℝ) / 53) := by
  have checked : JoinRatioQ 5 ((11 : ℚ) / 64) ((32 : ℚ) / 53) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((11 : ℚ) / 64) ((32 : ℚ) / 53) checked

end Frankl.Literature.LongAudit
