import JoinGrid

namespace Frankl.Literature.LongAudit

def zsA06 : List ℕ := [0, 4, 6, 8, 12, 16, 18, 20, 24, 28, 30, 32, 36, 40, 42, 44, 48, 52, 54, 56, 60, 64, 66, 68, 72, 76, 78, 80, 84, 88, 90, 92, 96, 100, 102, 104, 108, 112, 114, 116, 120, 124, 126, 128, 132, 136, 138, 140, 144, 148, 150, 152, 156, 160, 162, 164, 168, 172, 174, 176, 180, 184, 186, 188, 192, 193]

theorem gridA06 : JoinGridOK 6 65 (joinGrid zsA06 768) ((193 : ℝ) / 768) := by
  have checked : JoinGridQ 6 65 768 zsA06 ((193 : ℚ) / 768) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 6 65 768 zsA06 ((193 : ℚ) / 768) checked

theorem ratioA06 : JoinRatioTests 6 ((1 : ℝ) / 4) ((2 : ℝ) / 3) := by
  have checked : JoinRatioQ 6 ((1 : ℚ) / 4) ((2 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 6 ((1 : ℚ) / 4) ((2 : ℚ) / 3) checked

end Frankl.Literature.LongAudit
