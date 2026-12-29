import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC08 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15]

theorem gridC08 : JoinGridOK 3 10 (joinGrid zsC08 48) ((5 : ℝ) / 16) := by
  have checked : JoinGridQ 3 10 48 zsC08 ((5 : ℚ) / 16) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 10 48 zsC08 ((5 : ℚ) / 16) checked

theorem ratioC08 : JoinRatioTests 3 ((7 : ℝ) / 24) ((15 : ℝ) / 17) := by
  have checked : JoinRatioQ 3 ((7 : ℚ) / 24) ((15 : ℚ) / 17) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((7 : ℚ) / 24) ((15 : ℚ) / 17) checked

end Frankl.Literature.LongAudit
