import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB06 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33]

theorem gridB06 : JoinGridOK 5 22 (joinGrid zsB06 192) ((11 : ℝ) / 64) := by
  have checked : JoinGridQ 5 22 192 zsB06 ((11 : ℚ) / 64) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 22 192 zsB06 ((11 : ℚ) / 64) checked

theorem ratioB06 : JoinRatioTests 5 ((5 : ℝ) / 32) ((5 : ℝ) / 9) := by
  have checked : JoinRatioQ 5 ((5 : ℚ) / 32) ((5 : ℚ) / 9) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((5 : ℚ) / 32) ((5 : ℚ) / 9) checked

end Frankl.Literature.LongAudit
