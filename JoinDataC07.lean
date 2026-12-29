import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC07 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14]

theorem gridC07 : JoinGridOK 3 9 (joinGrid zsC07 48) ((7 : ℝ) / 24) := by
  have checked : JoinGridQ 3 9 48 zsC07 ((7 : ℚ) / 24) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 9 48 zsC07 ((7 : ℚ) / 24) checked

theorem ratioC07 : JoinRatioTests 3 ((13 : ℝ) / 48) ((27 : ℝ) / 35) := by
  have checked : JoinRatioQ 3 ((13 : ℚ) / 48) ((27 : ℚ) / 35) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((13 : ℚ) / 48) ((27 : ℚ) / 35) checked

end Frankl.Literature.LongAudit
