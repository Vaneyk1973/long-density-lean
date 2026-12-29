import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB19 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16]

theorem gridB19 : JoinGridOK 3 11 (joinGrid zsB19 48) ((1 : ℝ) / 3) := by
  have checked : JoinGridQ 3 11 48 zsB19 ((1 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 11 48 zsB19 ((1 : ℚ) / 3) checked

theorem ratioB19 : JoinRatioTests 3 ((5 : ℝ) / 16) ((10 : ℝ) / 11) := by
  have checked : JoinRatioQ 3 ((5 : ℚ) / 16) ((10 : ℚ) / 11) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((5 : ℚ) / 16) ((10 : ℚ) / 11) checked

end Frankl.Literature.LongAudit
