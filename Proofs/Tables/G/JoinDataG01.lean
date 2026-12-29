import JoinGrid

namespace Frankl.Literature.LongAudit

def zsG01 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 50, 51, 52, 54, 56]

theorem gridG01 : JoinGridOK 5 37 (joinGrid zsG01 192) ((7 : ℝ) / 24) := by
  have checked : JoinGridQ 5 37 192 zsG01 ((7 : ℚ) / 24) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 37 192 zsG01 ((7 : ℚ) / 24) checked

theorem ratioG01 : JoinRatioTests 5 ((3 : ℝ) / 10) ((101 : ℝ) / 112) := by
  have checked : JoinRatioQ 5 ((3 : ℚ) / 10) ((101 : ℚ) / 112) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((3 : ℚ) / 10) ((101 : ℚ) / 112) checked

end Frankl.Literature.LongAudit
