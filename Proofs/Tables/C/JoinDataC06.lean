import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC06 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 13]

theorem gridC06 : JoinGridOK 3 9 (joinGrid zsC06 48) ((13 : ℝ) / 48) := by
  have checked : JoinGridQ 3 9 48 zsC06 ((13 : ℚ) / 48) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 9 48 zsC06 ((13 : ℚ) / 48) checked

theorem ratioC06 : JoinRatioTests 3 ((1 : ℝ) / 4) ((2 : ℝ) / 3) := by
  have checked : JoinRatioQ 3 ((1 : ℚ) / 4) ((2 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((1 : ℚ) / 4) ((2 : ℚ) / 3) checked

end Frankl.Literature.LongAudit
