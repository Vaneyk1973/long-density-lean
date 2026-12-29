import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC05 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12]

theorem gridC05 : JoinGridOK 3 8 (joinGrid zsC05 48) ((1 : ℝ) / 4) := by
  have checked : JoinGridQ 3 8 48 zsC05 ((1 : ℚ) / 4) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 8 48 zsC05 ((1 : ℚ) / 4) checked

theorem ratioC05 : JoinRatioTests 3 ((11 : ℝ) / 48) ((2 : ℝ) / 3) := by
  have checked : JoinRatioQ 3 ((11 : ℚ) / 48) ((2 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((11 : ℚ) / 48) ((2 : ℚ) / 3) checked

end Frankl.Literature.LongAudit
