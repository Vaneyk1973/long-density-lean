import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB08 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38]

theorem gridB08 : JoinGridOK 5 25 (joinGrid zsB08 192) ((19 : ℝ) / 96) := by
  have checked : JoinGridQ 5 25 192 zsB08 ((19 : ℚ) / 96) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 25 192 zsB08 ((19 : ℚ) / 96) checked

theorem ratioB08 : JoinRatioTests 5 ((3 : ℝ) / 16) ((8 : ℝ) / 13) := by
  have checked : JoinRatioQ 5 ((3 : ℚ) / 16) ((8 : ℚ) / 13) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((3 : ℚ) / 16) ((8 : ℚ) / 13) checked

end Frankl.Literature.LongAudit
