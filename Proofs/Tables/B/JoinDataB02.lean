import JoinGrid

namespace Frankl.Literature.LongAudit

def zsB02 : List ℕ := [0, 2, 3, 4, 6, 8, 9]

theorem gridB02 : JoinGridOK 4 6 (joinGrid zsB02 96) ((3 : ℝ) / 32) := by
  have checked : JoinGridQ 4 6 96 zsB02 ((3 : ℚ) / 32) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 4 6 96 zsB02 ((3 : ℚ) / 32) checked

theorem ratioB02 : JoinRatioTests 4 ((1 : ℝ) / 16) ((4 : ℝ) / 15) := by
  have checked : JoinRatioQ 4 ((1 : ℚ) / 16) ((4 : ℚ) / 15) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 4 ((1 : ℚ) / 16) ((4 : ℚ) / 15) checked

end Frankl.Literature.LongAudit
