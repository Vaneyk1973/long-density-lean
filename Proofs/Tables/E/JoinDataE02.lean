import JoinGrid

namespace Frankl.Literature.LongAudit

def zsE02 : List ℕ := [0, 10, 15, 20, 30, 40, 45, 50, 54]

theorem gridE02 : JoinGridOK 3 8 (joinGrid zsE02 240) ((9 : ℝ) / 40) := by
  have checked : JoinGridQ 3 8 240 zsE02 ((9 : ℚ) / 40) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 8 240 zsE02 ((9 : ℚ) / 40) checked

theorem ratioE02 : JoinRatioTests 3 ((3 : ℝ) / 20) ((9 : ℝ) / 17) := by
  have checked : JoinRatioQ 3 ((3 : ℚ) / 20) ((9 : ℚ) / 17) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((3 : ℚ) / 20) ((9 : ℚ) / 17) checked

end Frankl.Literature.LongAudit
