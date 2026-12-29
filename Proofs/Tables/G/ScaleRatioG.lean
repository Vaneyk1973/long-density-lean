import ScaleRatio
import JoinDataG01
open Frankl.Literature.LongAudit
namespace LongReplay.Scale

theorem min_G01 : RatioMin 5 (3/10) (101/112) := by
  apply ratio_min ratioG01 (by norm_num) (by norm_num) ((7/10) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((101/112) : ℚ) * (7/10) = joinProfileQ 5 (7/10) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr
end LongReplay.Scale
