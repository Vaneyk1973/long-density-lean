import JoinGrid

namespace Frankl.Literature.LongAudit

def zsA09 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50]

theorem gridA09 : JoinGridOK 5 33 (joinGrid zsA09 192) ((25 : ℝ) / 96) := by
  have checked : JoinGridQ 5 33 192 zsA09 ((25 : ℚ) / 96) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 33 192 zsA09 ((25 : ℚ) / 96) checked

theorem ratioA09 : JoinRatioTests 5 ((49 : ℝ) / 192) ((101 : ℝ) / 143) := by
  have checked : JoinRatioQ 5 ((49 : ℚ) / 192) ((101 : ℚ) / 143) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((49 : ℚ) / 192) ((101 : ℚ) / 143) checked

end Frankl.Literature.LongAudit
