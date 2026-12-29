import JoinGrid

namespace Frankl.Literature.LongAudit

def zsA15 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56, 57, 58, 60, 62]

theorem gridA15 : JoinGridOK 5 41 (joinGrid zsA15 192) ((31 : ℝ) / 96) := by
  have checked : JoinGridQ 5 41 192 zsA15 ((31 : ℚ) / 96) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 41 192 zsA15 ((31 : ℚ) / 96) checked

theorem ratioA15 : JoinRatioTests 5 ((61 : ℝ) / 192) ((123 : ℝ) / 131) := by
  have checked : JoinRatioQ 5 ((61 : ℚ) / 192) ((123 : ℚ) / 131) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((61 : ℚ) / 192) ((123 : ℚ) / 131) checked

end Frankl.Literature.LongAudit
