import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB11 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44]

theorem gridB11 : JoinGridOK 5 29 (joinGrid zsB11 192) ((11 : ℝ) / 48) := by
  have checked : JoinGridQ 5 29 192 zsB11 ((11 : ℚ) / 48) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 29 192 zsB11 ((11 : ℚ) / 48) checked

theorem ratioB11 : JoinRatioTests 5 ((7 : ℝ) / 32) ((2 : ℝ) / 3) := by
  have checked : JoinRatioQ 5 ((7 : ℚ) / 32) ((2 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((7 : ℚ) / 32) ((2 : ℚ) / 3) checked

end Frankl.Literature.LongAudit
