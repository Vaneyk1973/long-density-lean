import ScaleRatio
import JoinDataD01
import JoinDataD02
open Frankl.Literature.LongAudit
namespace LongReplay.Scale

theorem min_D01 : RatioMin 5 (7/24) (15/17) := by
  apply ratio_min ratioD01 (by norm_num) (by norm_num) ((17/24) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((15/17) : ℚ) * (17/24) = joinProfileQ 5 (17/24) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_D02 : RatioMin 5 (5/16) (10/11) := by
  apply ratio_min ratioD02 (by norm_num) (by norm_num) ((11/16) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((10/11) : ℚ) * (11/16) = joinProfileQ 5 (11/16) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr
end LongReplay.Scale
