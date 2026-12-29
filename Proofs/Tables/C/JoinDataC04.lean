import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC04 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 11]

theorem gridC04 : JoinGridOK 3 8 (joinGrid zsC04 48) ((11 : ℝ) / 48) := by
  have checked : JoinGridQ 3 8 48 zsC04 ((11 : ℚ) / 48) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 8 48 zsC04 ((11 : ℚ) / 48) checked

theorem ratioC04 : JoinRatioTests 3 ((5 : ℝ) / 24) ((2 : ℝ) / 3) := by
  have checked : JoinRatioQ 3 ((5 : ℚ) / 24) ((2 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((5 : ℚ) / 24) ((2 : ℚ) / 3) checked

end Frankl.Literature.LongAudit
