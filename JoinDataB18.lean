import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB18 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30]

theorem gridB18 : JoinGridOK 4 20 (joinGrid zsB18 96) ((5 : ℝ) / 16) := by
  have checked : JoinGridQ 4 20 96 zsB18 ((5 : ℚ) / 16) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 4 20 96 zsB18 ((5 : ℚ) / 16) checked

theorem ratioB18 : JoinRatioTests 4 ((7 : ℝ) / 24) ((15 : ℝ) / 17) := by
  have checked : JoinRatioQ 4 ((7 : ℚ) / 24) ((15 : ℚ) / 17) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 4 ((7 : ℚ) / 24) ((15 : ℚ) / 17) checked

end Frankl.Literature.LongAudit
