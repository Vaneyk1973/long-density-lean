import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB09 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40]

theorem gridB09 : JoinGridOK 5 27 (joinGrid zsB09 192) ((5 : ℝ) / 24) := by
  have checked : JoinGridQ 5 27 192 zsB09 ((5 : ℚ) / 24) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 27 192 zsB09 ((5 : ℚ) / 24) checked

theorem ratioB09 : JoinRatioTests 5 ((19 : ℝ) / 96) ((51 : ℝ) / 77) := by
  have checked : JoinRatioQ 5 ((19 : ℚ) / 96) ((51 : ℚ) / 77) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((19 : ℚ) / 96) ((51 : ℚ) / 77) checked

end Frankl.Literature.LongAudit
