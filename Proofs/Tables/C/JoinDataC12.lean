import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC12 : List ℕ := [0, 32, 48, 64, 96, 128, 144, 160, 192, 224, 240, 255]

theorem gridC12 : JoinGridOK 3 11 (joinGrid zsC12 768) ((85 : ℝ) / 256) := by
  have checked : JoinGridQ 3 11 768 zsC12 ((85 : ℚ) / 256) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 11 768 zsC12 ((85 : ℚ) / 256) checked

theorem ratioC12 : JoinRatioTests 3 ((127 : ℝ) / 384) ((254 : ℝ) / 257) := by
  have checked : JoinRatioQ 3 ((127 : ℚ) / 384) ((254 : ℚ) / 257) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((127 : ℚ) / 384) ((254 : ℚ) / 257) checked

end Frankl.Literature.LongAudit
