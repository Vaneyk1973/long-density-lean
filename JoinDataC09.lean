import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC09 : List ℕ := [0, 4, 6, 8, 12, 16, 18, 20, 24, 28, 30, 31]

theorem gridC09 : JoinGridOK 3 11 (joinGrid zsC09 96) ((31 : ℝ) / 96) := by
  have checked : JoinGridQ 3 11 96 zsC09 ((31 : ℚ) / 96) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 11 96 zsC09 ((31 : ℚ) / 96) checked

theorem ratioC09 : JoinRatioTests 3 ((5 : ℝ) / 16) ((10 : ℝ) / 11) := by
  have checked : JoinRatioQ 3 ((5 : ℚ) / 16) ((10 : ℚ) / 11) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((5 : ℚ) / 16) ((10 : ℚ) / 11) checked

end Frankl.Literature.LongAudit
