import ScaleRatio
import JoinDataE01
import JoinDataE02
import JoinDataE03
import JoinDataE04
import JoinDataE05
open Frankl.Literature.LongAudit
namespace LongReplay.Scale

theorem min_E01 : RatioMin 3 0 0 := by
  apply ratio_min ratioE01 (by norm_num) (by norm_num) (1 : ℚ)
  · norm_num
  · norm_num
  · have hh : (0 : ℚ) * 1 = joinProfileQ 3 1 := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_E02 : RatioMin 3 (3/20) (9/17) := by
  apply ratio_min ratioE02 (by norm_num) (by norm_num) ((17/20) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((9/17) : ℚ) * (17/20) = joinProfileQ 3 (17/20) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_E03 : RatioMin 3 (9/40) (2/3) := by
  apply ratio_min ratioE03 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 3 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_E04 : RatioMin 3 (21/80) (43/59) := by
  apply ratio_min ratioE04 (by norm_num) (by norm_num) ((59/80) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((43/59) : ℚ) * (59/80) = joinProfileQ 3 (59/80) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_E05 : RatioMin 5 (9/32) (19/23) := by
  apply ratio_min ratioE05 (by norm_num) (by norm_num) ((23/32) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((19/23) : ℚ) * (23/32) = joinProfileQ 5 (23/32) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr
end LongReplay.Scale
