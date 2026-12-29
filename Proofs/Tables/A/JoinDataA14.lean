import JoinGrid

namespace Frankl.Literature.LongAudit

def zsA14 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56, 57, 58, 60, 61]

theorem gridA14 : JoinGridOK 5 41 (joinGrid zsA14 192) ((61 : ℝ) / 192) := by
  have checked : JoinGridQ 5 41 192 zsA14 ((61 : ℚ) / 192) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 41 192 zsA14 ((61 : ℚ) / 192) checked

theorem ratioA14 : JoinRatioTests 5 ((5 : ℝ) / 16) ((10 : ℝ) / 11) := by
  have checked : JoinRatioQ 5 ((5 : ℚ) / 16) ((10 : ℚ) / 11) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((5 : ℚ) / 16) ((10 : ℚ) / 11) checked

end Frankl.Literature.LongAudit
