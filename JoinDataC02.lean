import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC02 : List ℕ := [0, 2, 3, 4, 6, 8, 9]

theorem gridC02 : JoinGridOK 3 6 (joinGrid zsC02 48) ((3 : ℝ) / 16) := by
  have checked : JoinGridQ 3 6 48 zsC02 ((3 : ℚ) / 16) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 6 48 zsC02 ((3 : ℚ) / 16) checked

theorem ratioC02 : JoinRatioTests 3 ((1 : ℝ) / 8) ((3 : ℝ) / 7) := by
  have checked : JoinRatioQ 3 ((1 : ℚ) / 8) ((3 : ℚ) / 7) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((1 : ℚ) / 8) ((3 : ℚ) / 7) checked

end Frankl.Literature.LongAudit
