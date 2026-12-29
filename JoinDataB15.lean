import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB15 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56, 57, 58, 60, 62, 63, 64, 66, 68, 69, 70, 72, 74, 75, 76, 78, 80, 81, 82, 84, 86, 87, 88, 90, 92, 93, 94, 96, 98, 99, 100]

theorem gridB15 : JoinGridOK 6 67 (joinGrid zsB15 384) ((25 : ℝ) / 96) := by
  have checked : JoinGridQ 6 67 384 zsB15 ((25 : ℚ) / 96) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 6 67 384 zsB15 ((25 : ℚ) / 96) checked

theorem ratioB15 : JoinRatioTests 6 ((49 : ℝ) / 192) ((102 : ℝ) / 143) := by
  have checked : JoinRatioQ 6 ((49 : ℚ) / 192) ((102 : ℚ) / 143) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 6 ((49 : ℚ) / 192) ((102 : ℚ) / 143) checked

end Frankl.Literature.LongAudit
