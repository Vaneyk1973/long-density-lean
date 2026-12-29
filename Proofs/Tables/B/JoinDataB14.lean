import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB14 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56, 57, 58, 60, 62, 63, 64, 66, 68, 69, 70, 72, 74, 75, 76, 78, 80, 81, 82, 84, 86, 87, 88, 90, 92, 93, 94, 96, 98]

theorem gridB14 : JoinGridOK 6 65 (joinGrid zsB14 384) ((49 : ℝ) / 192) := by
  have checked : JoinGridQ 6 65 384 zsB14 ((49 : ℚ) / 192) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 6 65 384 zsB14 ((49 : ℚ) / 192) checked

theorem ratioB14 : JoinRatioTests 6 ((1 : ℝ) / 4) ((2 : ℝ) / 3) := by
  have checked : JoinRatioQ 6 ((1 : ℚ) / 4) ((2 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 6 ((1 : ℚ) / 4) ((2 : ℚ) / 3) checked

end Frankl.Literature.LongAudit
