import ScaleRatio
import JoinDataC01
import JoinDataC02
import JoinDataC03
import JoinDataC04
import JoinDataC05
import JoinDataC06
import JoinDataC07
import JoinDataC08
import JoinDataC09
import JoinDataC10
import JoinDataC11
import JoinDataC12
import JoinDataC13
import JoinDataC14
import JoinDataC15
open Frankl.Literature.LongAudit
namespace LongReplay.Scale

theorem min_C01 : RatioMin 3 0 0 := by
  apply ratio_min ratioC01 (by norm_num) (by norm_num) (1 : ℚ)
  · norm_num
  · norm_num
  · have hh : (0 : ℚ) * 1 = joinProfileQ 3 1 := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C02 : RatioMin 3 (1/8) (3/7) := by
  apply ratio_min ratioC02 (by norm_num) (by norm_num) ((7/8) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((3/7) : ℚ) * (7/8) = joinProfileQ 3 (7/8) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C03 : RatioMin 3 (3/16) (8/13) := by
  apply ratio_min ratioC03 (by norm_num) (by norm_num) ((13/16) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((8/13) : ℚ) * (13/16) = joinProfileQ 3 (13/16) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C04 : RatioMin 3 (5/24) (2/3) := by
  apply ratio_min ratioC04 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 3 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C05 : RatioMin 3 (11/48) (2/3) := by
  apply ratio_min ratioC05 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 3 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C06 : RatioMin 3 (1/4) (2/3) := by
  apply ratio_min ratioC06 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 3 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C07 : RatioMin 3 (13/48) (27/35) := by
  apply ratio_min ratioC07 (by norm_num) (by norm_num) ((35/48) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((27/35) : ℚ) * (35/48) = joinProfileQ 3 (35/48) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C08 : RatioMin 3 (7/24) (15/17) := by
  apply ratio_min ratioC08 (by norm_num) (by norm_num) ((17/24) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((15/17) : ℚ) * (17/24) = joinProfileQ 3 (17/24) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C09 : RatioMin 3 (5/16) (10/11) := by
  apply ratio_min ratioC09 (by norm_num) (by norm_num) ((11/16) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((10/11) : ℚ) * (11/16) = joinProfileQ 3 (11/16) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C10 : RatioMin 3 (31/96) (62/65) := by
  apply ratio_min ratioC10 (by norm_num) (by norm_num) ((65/96) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((62/65) : ℚ) * (65/96) = joinProfileQ 3 (65/96) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C11 : RatioMin 3 (21/64) (42/43) := by
  apply ratio_min ratioC11 (by norm_num) (by norm_num) ((43/64) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((42/43) : ℚ) * (43/64) = joinProfileQ 3 (43/64) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C12 : RatioMin 3 (127/384) (254/257) := by
  apply ratio_min ratioC12 (by norm_num) (by norm_num) ((257/384) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((254/257) : ℚ) * (257/384) = joinProfileQ 3 (257/384) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C13 : RatioMin 3 (85/256) (170/171) := by
  apply ratio_min ratioC13 (by norm_num) (by norm_num) ((171/256) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((170/171) : ℚ) * (171/256) = joinProfileQ 3 (171/256) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C14 : RatioMin 3 (511/1536) (1022/1025) := by
  apply ratio_min ratioC14 (by norm_num) (by norm_num) ((1025/1536) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((1022/1025) : ℚ) * (1025/1536) = joinProfileQ 3 (1025/1536) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_C15 : RatioMin 3 (341/1024) (682/683) := by
  apply ratio_min ratioC15 (by norm_num) (by norm_num) ((683/1024) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((682/683) : ℚ) * (683/1024) = joinProfileQ 3 (683/1024) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr
end LongReplay.Scale
