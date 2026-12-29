import JoinGrid

namespace Frankl.Literature.LongAudit

def zsE01 : List ℕ := [0, 10, 15, 20, 30, 36]

theorem gridE01 : JoinGridOK 3 5 (joinGrid zsE01 240) ((3 : ℝ) / 20) := by
  have checked : JoinGridQ 3 5 240 zsE01 ((3 : ℚ) / 20) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 5 240 zsE01 ((3 : ℚ) / 20) checked

theorem ratioE01 : JoinRatioTests 3 ((0 : ℝ)) ((0 : ℝ)) := by
  have checked : JoinRatioQ 3 ((0 : ℚ)) ((0 : ℚ)) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((0 : ℚ)) ((0 : ℚ)) checked

end Frankl.Literature.LongAudit
