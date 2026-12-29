import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC11 : List ℕ := [0, 16, 24, 32, 48, 64, 72, 80, 96, 112, 120, 127]

theorem gridC11 : JoinGridOK 3 11 (joinGrid zsC11 384) ((127 : ℝ) / 384) := by
  have checked : JoinGridQ 3 11 384 zsC11 ((127 : ℚ) / 384) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 11 384 zsC11 ((127 : ℚ) / 384) checked

theorem ratioC11 : JoinRatioTests 3 ((21 : ℝ) / 64) ((42 : ℝ) / 43) := by
  have checked : JoinRatioQ 3 ((21 : ℚ) / 64) ((42 : ℚ) / 43) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((21 : ℚ) / 64) ((42 : ℚ) / 43) checked

end Frankl.Literature.LongAudit
