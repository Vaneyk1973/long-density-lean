import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB10 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42]

theorem gridB10 : JoinGridOK 5 28 (joinGrid zsB10 192) ((7 : ℝ) / 32) := by
  have checked : JoinGridQ 5 28 192 zsB10 ((7 : ℚ) / 32) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 28 192 zsB10 ((7 : ℚ) / 32) checked

theorem ratioB10 : JoinRatioTests 5 ((5 : ℝ) / 24) ((2 : ℝ) / 3) := by
  have checked : JoinRatioQ 5 ((5 : ℚ) / 24) ((2 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((5 : ℚ) / 24) ((2 : ℚ) / 3) checked

end Frankl.Literature.LongAudit
