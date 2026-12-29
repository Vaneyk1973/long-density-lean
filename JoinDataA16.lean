import JoinGrid

namespace Frankl.Literature.LongAudit

def zsA16 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56, 57, 58, 60, 62, 63, 64, 66, 68, 69, 70, 72, 74, 75, 76, 78, 80, 81, 82, 84, 86, 87, 88, 90, 92, 93, 94, 96, 98, 99, 100, 102, 104, 105, 106, 108, 110, 111, 112, 114, 116, 117, 118, 120, 122, 123, 124, 126, 128]

theorem gridA16 : JoinGridOK 6 85 (joinGrid zsA16 384) ((1 : ℝ) / 3) := by
  have checked : JoinGridQ 6 85 384 zsA16 ((1 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 6 85 384 zsA16 ((1 : ℚ) / 3) checked

theorem ratioA16 : JoinRatioTests 6 ((31 : ℝ) / 96) ((63 : ℝ) / 65) := by
  have checked : JoinRatioQ 6 ((31 : ℚ) / 96) ((63 : ℚ) / 65) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 6 ((31 : ℚ) / 96) ((63 : ℚ) / 65) checked

end Frankl.Literature.LongAudit
