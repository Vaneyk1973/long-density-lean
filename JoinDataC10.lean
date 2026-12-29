import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC10 : List ℕ := [0, 8, 12, 16, 24, 32, 36, 40, 48, 56, 60, 63]

theorem gridC10 : JoinGridOK 3 11 (joinGrid zsC10 192) ((21 : ℝ) / 64) := by
  have checked : JoinGridQ 3 11 192 zsC10 ((21 : ℚ) / 64) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 11 192 zsC10 ((21 : ℚ) / 64) checked

theorem ratioC10 : JoinRatioTests 3 ((31 : ℝ) / 96) ((62 : ℝ) / 65) := by
  have checked : JoinRatioQ 3 ((31 : ℚ) / 96) ((62 : ℚ) / 65) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((31 : ℚ) / 96) ((62 : ℚ) / 65) checked

end Frankl.Literature.LongAudit
