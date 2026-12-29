import JoinGrid

namespace Frankl.Literature.LongAudit

def zsE05 : List ℕ := [0, 10, 15, 20, 30, 40, 45, 50, 60, 70, 75, 80, 90, 100, 105, 110, 120, 130, 135, 140, 150, 160, 165, 170, 180, 190, 195, 200, 210, 220, 225, 230, 240, 250, 255, 260, 270, 280, 285, 288]

theorem gridE05 : JoinGridOK 5 39 (joinGrid zsE05 960) ((3 : ℝ) / 10) := by
  have checked : JoinGridQ 5 39 960 zsE05 ((3 : ℚ) / 10) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using joinGrid_of_check 5 39 960 zsE05 ((3 : ℚ) / 10) checked

theorem ratioE05 : JoinRatioTests 5 ((9 : ℝ) / 32) ((19 : ℝ) / 23) := by
  have checked : JoinRatioQ 5 ((9 : ℚ) / 32) ((19 : ℚ) / 23) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_zero, Rat.cast_one] using
    joinRatio_of_check 5 ((9 : ℚ) / 32) ((19 : ℚ) / 23) checked

end Frankl.Literature.LongAudit
