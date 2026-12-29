import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB16 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52]

theorem gridB16 : JoinGridOK 5 35 (joinGrid zsB16 192) ((13 : ℝ) / 48) := by
  have checked : JoinGridQ 5 35 192 zsB16 ((13 : ℚ) / 48) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 35 192 zsB16 ((13 : ℚ) / 48) checked

theorem ratioB16 : JoinRatioTests 5 ((25 : ℝ) / 96) ((53 : ℝ) / 71) := by
  have checked : JoinRatioQ 5 ((25 : ℚ) / 96) ((53 : ℚ) / 71) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((25 : ℚ) / 96) ((53 : ℚ) / 71) checked

end Frankl.Literature.LongAudit
