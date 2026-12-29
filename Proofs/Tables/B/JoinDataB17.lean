import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB17 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56]

theorem gridB17 : JoinGridOK 5 37 (joinGrid zsB17 192) ((7 : ℝ) / 24) := by
  have checked : JoinGridQ 5 37 192 zsB17 ((7 : ℚ) / 24) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 37 192 zsB17 ((7 : ℚ) / 24) checked

theorem ratioB17 : JoinRatioTests 5 ((13 : ℝ) / 48) ((4 : ℝ) / 5) := by
  have checked : JoinRatioQ 5 ((13 : ℚ) / 48) ((4 : ℚ) / 5) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((13 : ℚ) / 48) ((4 : ℚ) / 5) checked

end Frankl.Literature.LongAudit
