import JoinGrid

namespace Frankl.Literature.LongAudit

def zsA07 : List ℕ := [0, 4, 6, 8, 12, 16, 18, 20, 24, 28, 30, 32, 36, 40, 42, 44, 48, 52, 54, 56, 60, 64, 66, 68, 72, 76, 78, 80, 84, 88, 90, 92, 96, 97]

theorem gridA07 : JoinGridOK 5 33 (joinGrid zsA07 384) ((97 : ℝ) / 384) := by
  have checked : JoinGridQ 5 33 384 zsA07 ((97 : ℚ) / 384) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 33 384 zsA07 ((97 : ℚ) / 384) checked

theorem ratioA07 : JoinRatioTests 5 ((193 : ℝ) / 768) ((389 : ℝ) / 575) := by
  have checked : JoinRatioQ 5 ((193 : ℚ) / 768) ((389 : ℚ) / 575) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((193 : ℚ) / 768) ((389 : ℚ) / 575) checked

end Frankl.Literature.LongAudit
