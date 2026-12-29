import ScaleRatio
import JoinDataA01
import JoinDataA02
import JoinDataA03
import JoinDataA04
import JoinDataA05
import JoinDataA06
import JoinDataA07
import JoinDataA08
import JoinDataA09
import JoinDataA10
import JoinDataA11
import JoinDataA12
import JoinDataA13
import JoinDataA14
import JoinDataA15
import JoinDataA16
open Frankl.Literature.LongAudit
namespace LongReplay.Scale

theorem min_A01 : RatioMin 3 0 0 := by
  apply ratio_min ratioA01 (by norm_num) (by norm_num) (1 : ℚ)
  · norm_num
  · norm_num
  · have hh : (0 : ℚ) * 1 = joinProfileQ 3 1 := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A02 : RatioMin 4 (1/8) (3/7) := by
  apply ratio_min ratioA02 (by norm_num) (by norm_num) ((7/8) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((3/7) : ℚ) * (7/8) = joinProfileQ 4 (7/8) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A03 : RatioMin 4 (3/16) (8/13) := by
  apply ratio_min ratioA03 (by norm_num) (by norm_num) ((13/16) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((8/13) : ℚ) * (13/16) = joinProfileQ 4 (13/16) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A04 : RatioMin 4 (5/24) (2/3) := by
  apply ratio_min ratioA04 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 4 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A05 : RatioMin 5 (11/48) (2/3) := by
  apply ratio_min ratioA05 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 5 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A06 : RatioMin 6 (1/4) (2/3) := by
  apply ratio_min ratioA06 (by norm_num) (by norm_num) ((3/4) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((2/3) : ℚ) * (3/4) = joinProfileQ 6 (3/4) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A07 : RatioMin 5 (193/768) (389/575) := by
  apply ratio_min ratioA07 (by norm_num) (by norm_num) ((575/768) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((389/575) : ℚ) * (575/768) = joinProfileQ 5 (575/768) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A08 : RatioMin 5 (97/384) (197/287) := by
  apply ratio_min ratioA08 (by norm_num) (by norm_num) ((287/384) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((197/287) : ℚ) * (287/384) = joinProfileQ 5 (287/384) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A09 : RatioMin 5 (49/192) (101/143) := by
  apply ratio_min ratioA09 (by norm_num) (by norm_num) ((143/192) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((101/143) : ℚ) * (143/192) = joinProfileQ 5 (143/192) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A10 : RatioMin 5 (25/96) (53/71) := by
  apply ratio_min ratioA10 (by norm_num) (by norm_num) ((71/96) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((53/71) : ℚ) * (71/96) = joinProfileQ 5 (71/96) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A11 : RatioMin 5 (13/48) (4/5) := by
  apply ratio_min ratioA11 (by norm_num) (by norm_num) ((35/48) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((4/5) : ℚ) * (35/48) = joinProfileQ 5 (35/48) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A12 : RatioMin 5 (7/24) (15/17) := by
  apply ratio_min ratioA12 (by norm_num) (by norm_num) ((17/24) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((15/17) : ℚ) * (17/24) = joinProfileQ 5 (17/24) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A13 : RatioMin 5 (29/96) (10/11) := by
  apply ratio_min ratioA13 (by norm_num) (by norm_num) ((11/16) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((10/11) : ℚ) * (11/16) = joinProfileQ 5 (11/16) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A14 : RatioMin 5 (5/16) (10/11) := by
  apply ratio_min ratioA14 (by norm_num) (by norm_num) ((11/16) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((10/11) : ℚ) * (11/16) = joinProfileQ 5 (11/16) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A15 : RatioMin 5 (61/192) (123/131) := by
  apply ratio_min ratioA15 (by norm_num) (by norm_num) ((131/192) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((123/131) : ℚ) * (131/192) = joinProfileQ 5 (131/192) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr

theorem min_A16 : RatioMin 6 (31/96) (63/65) := by
  apply ratio_min ratioA16 (by norm_num) (by norm_num) ((65/96) : ℚ)
  · norm_num
  · norm_num
  · have hh : ((63/65) : ℚ) * (65/96) = joinProfileQ 6 (65/96) := by decide +kernel
    have hr := congrArg (fun y : ℚ => (y : ℝ)) hh
    simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hr
end LongReplay.Scale
