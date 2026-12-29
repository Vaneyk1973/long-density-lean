import JoinGrid

namespace Frankl.Literature.LongAudit

def zsA04 : List ℕ := [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22]

theorem gridA04 : JoinGridOK 4 15 (joinGrid zsA04 96) ((11 : ℝ) / 48) := by
  have checked : JoinGridQ 4 15 96 zsA04 ((11 : ℚ) / 48) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 4 15 96 zsA04 ((11 : ℚ) / 48) checked

theorem ratioA04 : JoinRatioTests 4 ((5 : ℝ) / 24) ((2 : ℝ) / 3) := by
  have checked : JoinRatioQ 4 ((5 : ℚ) / 24) ((2 : ℚ) / 3) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 4 ((5 : ℚ) / 24) ((2 : ℚ) / 3) checked

end Frankl.Literature.LongAudit
