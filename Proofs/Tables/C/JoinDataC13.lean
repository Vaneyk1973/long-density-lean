import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC13 : List ℕ := [0, 64, 96, 128, 192, 256, 288, 320, 384, 448, 480, 511]

theorem gridC13 : JoinGridOK 3 11 (joinGrid zsC13 1536) ((511 : ℝ) / 1536) := by
  have checked : JoinGridQ 3 11 1536 zsC13 ((511 : ℚ) / 1536) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 11 1536 zsC13 ((511 : ℚ) / 1536) checked

theorem ratioC13 : JoinRatioTests 3 ((85 : ℝ) / 256) ((170 : ℝ) / 171) := by
  have checked : JoinRatioQ 3 ((85 : ℚ) / 256) ((170 : ℚ) / 171) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((85 : ℚ) / 256) ((170 : ℚ) / 171) checked

end Frankl.Literature.LongAudit
