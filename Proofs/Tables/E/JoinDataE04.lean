import JoinGrid

namespace Frankl.Literature.LongAudit

def zsE04 : List ℕ := [0, 4, 6, 8, 12, 16, 18, 20, 24, 27]

theorem gridE04 : JoinGridOK 3 9 (joinGrid zsE04 96) ((9 : ℝ) / 32) := by
  have checked : JoinGridQ 3 9 96 zsE04 ((9 : ℚ) / 32) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 9 96 zsE04 ((9 : ℚ) / 32) checked

theorem ratioE04 : JoinRatioTests 3 ((21 : ℝ) / 80) ((43 : ℝ) / 59) := by
  have checked : JoinRatioQ 3 ((21 : ℚ) / 80) ((43 : ℚ) / 59) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((21 : ℚ) / 80) ((43 : ℚ) / 59) checked

end Frankl.Literature.LongAudit
