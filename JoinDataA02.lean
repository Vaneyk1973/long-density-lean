import JoinGrid

namespace Frankl.Literature.LongAudit

def zsA02 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18]

theorem gridA02 : JoinGridOK 4 12 (joinGrid zsA02 96) ((3 : ℝ) / 16) := by
  have checked : JoinGridQ 4 12 96 zsA02 ((3 : ℚ) / 16) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 4 12 96 zsA02 ((3 : ℚ) / 16) checked

theorem ratioA02 : JoinRatioTests 4 ((1 : ℝ) / 8) ((3 : ℝ) / 7) := by
  have checked : JoinRatioQ 4 ((1 : ℚ) / 8) ((3 : ℚ) / 7) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 4 ((1 : ℚ) / 8) ((3 : ℚ) / 7) checked

end Frankl.Literature.LongAudit
