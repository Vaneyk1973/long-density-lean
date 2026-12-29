import JoinGrid

namespace Frankl.Literature.LongAudit

def zsD01 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56, 57, 58, 60]

theorem gridD01 : JoinGridOK 5 40 (joinGrid zsD01 192) ((5 : ℝ) / 16) := by
  have checked : JoinGridQ 5 40 192 zsD01 ((5 : ℚ) / 16) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 40 192 zsD01 ((5 : ℚ) / 16) checked

theorem ratioD01 : JoinRatioTests 5 ((7 : ℝ) / 24) ((15 : ℝ) / 17) := by
  have checked : JoinRatioQ 5 ((7 : ℚ) / 24) ((15 : ℚ) / 17) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((7 : ℚ) / 24) ((15 : ℚ) / 17) checked

end Frankl.Literature.LongAudit
