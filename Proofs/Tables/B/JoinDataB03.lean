import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB03 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24]

theorem gridB03 : JoinGridOK 5 16 (joinGrid zsB03 192) ((1 : ℝ) / 8) := by
  have checked : JoinGridQ 5 16 192 zsB03 ((1 : ℚ) / 8) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 16 192 zsB03 ((1 : ℚ) / 8) checked

theorem ratioB03 : JoinRatioTests 5 ((3 : ℝ) / 32) ((11 : ℝ) / 29) := by
  have checked : JoinRatioQ 5 ((3 : ℚ) / 32) ((11 : ℚ) / 29) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((3 : ℚ) / 32) ((11 : ℚ) / 29) checked

end Frankl.Literature.LongAudit
