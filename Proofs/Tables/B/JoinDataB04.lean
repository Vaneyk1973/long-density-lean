import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB04 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27]

theorem gridB04 : JoinGridOK 5 18 (joinGrid zsB04 192) ((9 : ℝ) / 64) := by
  have checked : JoinGridQ 5 18 192 zsB04 ((9 : ℚ) / 64) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 18 192 zsB04 ((9 : ℚ) / 64) checked

theorem ratioB04 : JoinRatioTests 5 ((1 : ℝ) / 8) ((3 : ℝ) / 7) := by
  have checked : JoinRatioQ 5 ((1 : ℚ) / 8) ((3 : ℚ) / 7) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((1 : ℚ) / 8) ((3 : ℚ) / 7) checked

end Frankl.Literature.LongAudit
