import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB13 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56, 57, 58, 60, 62, 63, 64, 66, 68, 69, 70, 72, 74, 75, 76, 78, 80, 81, 82, 84, 86, 87, 88, 90, 92, 93, 94, 96]

theorem gridB13 : JoinGridOK 6 64 (joinGrid zsB13 384) ((1 : ℝ) / 4) := by
  have checked : JoinGridQ 6 64 384 zsB13 ((1 : ℚ) / 4) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 6 64 384 zsB13 ((1 : ℚ) / 4) checked

theorem ratioB13 : JoinRatioTests 6 ((23 : ℝ) / 96) ((2 : ℝ) / 3) := by
  have checked : JoinRatioQ 6 ((23 : ℚ) / 96) ((2 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 6 ((23 : ℚ) / 96) ((2 : ℚ) / 3) checked

end Frankl.Literature.LongAudit
