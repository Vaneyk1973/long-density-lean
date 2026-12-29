import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB05 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30]

theorem gridB05 : JoinGridOK 5 20 (joinGrid zsB05 192) ((5 : ℝ) / 32) := by
  have checked : JoinGridQ 5 20 192 zsB05 ((5 : ℚ) / 32) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 20 192 zsB05 ((5 : ℚ) / 32) checked

theorem ratioB05 : JoinRatioTests 5 ((9 : ℝ) / 64) ((28 : ℝ) / 55) := by
  have checked : JoinRatioQ 5 ((9 : ℚ) / 64) ((28 : ℚ) / 55) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((9 : ℚ) / 64) ((28 : ℚ) / 55) checked

end Frankl.Literature.LongAudit
