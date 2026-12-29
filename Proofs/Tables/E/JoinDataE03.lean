import JoinGrid

namespace Frankl.Literature.LongAudit

def zsE03 : List ℕ := [0, 10, 15, 20, 30, 40, 45, 50, 60, 63]

theorem gridE03 : JoinGridOK 3 9 (joinGrid zsE03 240) ((21 : ℝ) / 80) := by
  have checked : JoinGridQ 3 9 240 zsE03 ((21 : ℚ) / 80) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 3 9 240 zsE03 ((21 : ℚ) / 80) checked

theorem ratioE03 : JoinRatioTests 3 ((9 : ℝ) / 40) ((2 : ℝ) / 3) := by
  have checked : JoinRatioQ 3 ((9 : ℚ) / 40) ((2 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 3 ((9 : ℚ) / 40) ((2 : ℚ) / 3) checked

end Frankl.Literature.LongAudit
