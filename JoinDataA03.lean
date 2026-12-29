import JoinGrid

namespace Frankl.Literature.LongAudit

def zsA03 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20]

theorem gridA03 : JoinGridOK 4 13 (joinGrid zsA03 96) ((5 : ℝ) / 24) := by
  have checked : JoinGridQ 4 13 96 zsA03 ((5 : ℚ) / 24) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 4 13 96 zsA03 ((5 : ℚ) / 24) checked

theorem ratioA03 : JoinRatioTests 4 ((3 : ℝ) / 16) ((8 : ℝ) / 13) := by
  have checked : JoinRatioQ 4 ((3 : ℚ) / 16) ((8 : ℚ) / 13) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 4 ((3 : ℚ) / 16) ((8 : ℚ) / 13) checked

end Frankl.Literature.LongAudit
