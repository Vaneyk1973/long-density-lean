import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC14 : List ℕ := [0, 128, 192, 256, 384, 512, 576, 640, 768, 896, 960, 1023]

theorem gridC14 : JoinGridOK 3 11 (joinGrid zsC14 3072) ((341 : ℝ) / 1024) := by
  have checked : JoinGridQ 3 11 3072 zsC14 ((341 : ℚ) / 1024) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 11 3072 zsC14 ((341 : ℚ) / 1024) checked

theorem ratioC14 : JoinRatioTests 3 ((511 : ℝ) / 1536) ((1022 : ℝ) / 1025) := by
  have checked : JoinRatioQ 3 ((511 : ℚ) / 1536) ((1022 : ℚ) / 1025) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((511 : ℚ) / 1536) ((1022 : ℚ) / 1025) checked

end Frankl.Literature.LongAudit
