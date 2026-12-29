import JoinGrid

namespace Frankl.Literature.LongAudit

def zsC15 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16]

theorem gridC15 : JoinGridOK 3 11 (joinGrid zsC15 48) ((1 : ℝ) / 3) := by
  have checked : JoinGridQ 3 11 48 zsC15 ((1 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 11 48 zsC15 ((1 : ℚ) / 3) checked

theorem ratioC15 : JoinRatioTests 3 ((341 : ℝ) / 1024) ((682 : ℝ) / 683) := by
  have checked : JoinRatioQ 3 ((341 : ℚ) / 1024) ((682 : ℚ) / 683) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((341 : ℚ) / 1024) ((682 : ℚ) / 683) checked

end Frankl.Literature.LongAudit
