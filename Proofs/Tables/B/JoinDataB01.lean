import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB01 : List ℕ := [0, 2, 3]

theorem gridB01 : JoinGridOK 3 2 (joinGrid zsB01 48) ((1 : ℝ) / 16) := by
  have checked : JoinGridQ 3 2 48 zsB01 ((1 : ℚ) / 16) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 2 48 zsB01 ((1 : ℚ) / 16) checked

theorem ratioB01 : JoinRatioTests 3 ((0 : ℝ)) ((0 : ℝ)) := by
  have checked : JoinRatioQ 3 ((0 : ℚ)) ((0 : ℚ)) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((0 : ℚ)) ((0 : ℚ)) checked

end Frankl.Literature.LongAudit
