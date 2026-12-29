import ScalePtsC05
import DPProof
import BlockC05_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C05_0000 : Params := ⟨[(1, 3529412), (2, 4088235), (3, 2382353)], 6, 7, 2, 3, 10, 48024900000000, 14949900000000, [(50896976317110, 8474982917940), (25472030764950, 6097278923505), (20381809537320, 4002075000000), (25472030231340, 2401245000000), (21394622092536, 1600830000000), (21344400000000, 1143450000000), (19928700000000, 857587500000), (20010375000000, 667012500000), (17194100000000, 533610000000), (16008300000000, 436590000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C05_0000 : p_C05_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C05_0000 : (p_C05_0000).Matrix ptsC05 m_C05_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C05_0000 : Leaf (7/3) (2/3) (1/4) (139/1000) 10 3 8 (joinGrid zsC05 48) m_C05_0000 := by
  have hh := Params.leaf (h := (1/4)) leaf_C05_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C05_0000)
    ok_C05_0000 ptsC05_ok (by rfl) mat_C05_0000 (by rfl) (by rfl)
  rw [show p_C05_0000.a = (7/3) by norm_num [Params.a,p_C05_0000],
      show p_C05_0000.c = (2/3) by norm_num [Params.c,p_C05_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C05_0001 : Params := ⟨[(1, 10000000)], 1, 7, 2, 3, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C05_0001 : p_C05_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C05_0001 : (p_C05_0001).Matrix ptsC05 m_C05_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C05_0001 : Leaf (7/3) (2/3) (1/4) (139/1000) 10 3 8 (joinGrid zsC05 48) m_C05_0001 := by
  have hh := Params.leaf (h := (1/4)) leaf_C05_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C05_0001)
    ok_C05_0001 ptsC05_ok (by rfl) mat_C05_0001 (by rfl) (by rfl)
  rw [show p_C05_0001.a = (7/3) by norm_num [Params.a,p_C05_0001],
      show p_C05_0001.c = (2/3) by norm_num [Params.c,p_C05_0001],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
