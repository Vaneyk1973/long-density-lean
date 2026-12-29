import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC03 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10]

theorem gridC03 : JoinGridOK 3 7 (joinGrid zsC03 48) ((5 : ℝ) / 24) := by
  have checked : JoinGridQ 3 7 48 zsC03 ((5 : ℚ) / 24) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 7 48 zsC03 ((5 : ℚ) / 24) checked

theorem ratioC03 : JoinRatioTests 3 ((3 : ℝ) / 16) ((8 : ℝ) / 13) := by
  have checked : JoinRatioQ 3 ((3 : ℚ) / 16) ((8 : ℚ) / 13) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((3 : ℚ) / 16) ((8 : ℚ) / 13) checked

end Frankl.Literature.LongAudit
