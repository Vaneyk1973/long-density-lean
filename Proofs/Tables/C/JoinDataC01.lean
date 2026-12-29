import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC01 : List ℕ := [0, 2, 3, 4, 6]

theorem gridC01 : JoinGridOK 3 4 (joinGrid zsC01 48) ((1 : ℝ) / 8) := by
  have checked : JoinGridQ 3 4 48 zsC01 ((1 : ℚ) / 8) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 4 48 zsC01 ((1 : ℚ) / 8) checked

theorem ratioC01 : JoinRatioTests 3 ((0 : ℝ)) ((0 : ℝ)) := by
  have checked : JoinRatioQ 3 ((0 : ℚ)) ((0 : ℚ)) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((0 : ℚ)) ((0 : ℚ)) checked

end Frankl.Literature.LongAudit
