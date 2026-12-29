import ScaleRatio
import JoinDataB01
import JoinDataB02
import JoinDataB03
import JoinDataB04
import JoinDataB05
import JoinDataB06
import JoinDataB07
import JoinDataB08
import JoinDataB09
import JoinDataB10
import JoinDataB11
import JoinDataB12
import JoinDataB13
import JoinDataB14
import JoinDataB15
import JoinDataB16
import JoinDataB17
import JoinDataB18
import JoinDataB19
open Frankl.Literature.LongAudit
namespace LongReplay.Scale

theorem min_B01 : RatioMin 3 0 0 := by
  apply ratio_min ratioB01 (by norm_num) (by norm_num) (1 : ℚ)
  · norm_num
  · norm_num
  · have hh : (0 : ℚ) * 1 = joinProfileQ 3 1 := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B02 : RatioMin 4 (1/16) (4/15) := by
  apply ratio_min ratioB02 (by norm_num) (by norm_num) ((15/16) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((4/15) : ℚ) * (15/16) = joinProfileQ 4 (15/16) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B03 : RatioMin 5 (3/32) (11/29) := by
  apply ratio_min ratioB03 (by norm_num) (by norm_num) ((29/32) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((11/29) : ℚ) * (29/32) = joinProfileQ 5 (29/32) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B04 : RatioMin 5 (1/8) (3/7) := by
  apply ratio_min ratioB04 (by norm_num) (by norm_num) ((7/8) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((3/7) : ℚ) * (7/8) = joinProfileQ 5 (7/8) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B05 : RatioMin 5 (9/64) (28/55) := by
  apply ratio_min ratioB05 (by norm_num) (by norm_num) ((55/64) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((28/55) : ℚ) * (55/64) = joinProfileQ 5 (55/64) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B06 : RatioMin 5 (5/32) (5/9) := by
  apply ratio_min ratioB06 (by norm_num) (by norm_num) ((27/32) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((5/9) : ℚ) * (27/32) = joinProfileQ 5 (27/32) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B07 : RatioMin 5 (11/64) (32/53) := by
  apply ratio_min ratioB07 (by norm_num) (by norm_num) ((53/64) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((32/53) : ℚ) * (53/64) = joinProfileQ 5 (53/64) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B08 : RatioMin 5 (3/16) (8/13) := by
  apply ratio_min ratioB08 (by norm_num) (by norm_num) ((13/16) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((8/13) : ℚ) * (13/16) = joinProfileQ 5 (13/16) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B09 : RatioMin 5 (19/96) (51/77) := by
  apply ratio_min ratioB09 (by norm_num) (by norm_num) ((77/96) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((51/77) : ℚ) * (77/96) = joinProfileQ 5 (77/96) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B10 : RatioMin 5 (5/24) (2/3) := by
  apply ratio_min ratioB10 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 5 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B11 : RatioMin 5 (7/32) (2/3) := by
  apply ratio_min ratioB11 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 5 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B12 : RatioMin 6 (11/48) (2/3) := by
  apply ratio_min ratioB12 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 6 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B13 : RatioMin 6 (23/96) (2/3) := by
  apply ratio_min ratioB13 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 6 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B14 : RatioMin 6 (1/4) (2/3) := by
  apply ratio_min ratioB14 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 6 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B15 : RatioMin 6 (49/192) (102/143) := by
  apply ratio_min ratioB15 (by norm_num) (by norm_num) ((143/192) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((102/143) : ℚ) * (143/192) = joinProfileQ 6 (143/192) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B16 : RatioMin 5 (25/96) (53/71) := by
  apply ratio_min ratioB16 (by norm_num) (by norm_num) ((71/96) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((53/71) : ℚ) * (71/96) = joinProfileQ 5 (71/96) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B17 : RatioMin 5 (13/48) (4/5) := by
  apply ratio_min ratioB17 (by norm_num) (by norm_num) ((35/48) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((4/5) : ℚ) * (35/48) = joinProfileQ 5 (35/48) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B18 : RatioMin 4 (7/24) (15/17) := by
  apply ratio_min ratioB18 (by norm_num) (by norm_num) ((17/24) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((15/17) : ℚ) * (17/24) = joinProfileQ 4 (17/24) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_B19 : RatioMin 3 (5/16) (10/11) := by
  apply ratio_min ratioB19 (by norm_num) (by norm_num) ((11/16) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((10/11) : ℚ) * (11/16) = joinProfileQ 3 (11/16) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr
end LongReplay.Scale
