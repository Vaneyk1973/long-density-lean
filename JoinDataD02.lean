import JoinGrid

namespace Frankl.Literature.LongAudit

def zsD02 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56, 57, 58, 60, 62, 63, 64]

theorem gridD02 : JoinGridOK 5 43 (joinGrid zsD02 192) ((1 : ℝ) / 3) := by
  have checked : JoinGridQ 5 43 192 zsD02 ((1 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 43 192 zsD02 ((1 : ℚ) / 3) checked

theorem ratioD02 : JoinRatioTests 5 ((5 : ℝ) / 16) ((10 : ℝ) / 11) := by
  have checked : JoinRatioQ 5 ((5 : ℚ) / 16) ((10 : ℚ) / 11) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((5 : ℚ) / 16) ((10 : ℚ) / 11) checked

end Frankl.Literature.LongAudit
