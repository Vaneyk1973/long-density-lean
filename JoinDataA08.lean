import JoinGrid

namespace Frankl.Literature.LongAudit

def zsA08 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 49]

theorem gridA08 : JoinGridOK 5 33 (joinGrid zsA08 192) ((49 : ℝ) / 192) := by
  have checked : JoinGridQ 5 33 192 zsA08 ((49 : ℚ) / 192) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 33 192 zsA08 ((49 : ℚ) / 192) checked

theorem ratioA08 : JoinRatioTests 5 ((97 : ℝ) / 384) ((197 : ℝ) / 287) := by
  have checked : JoinRatioQ 5 ((97 : ℚ) / 384) ((197 : ℚ) / 287) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((97 : ℚ) / 384) ((197 : ℚ) / 287) checked

end Frankl.Literature.LongAudit
