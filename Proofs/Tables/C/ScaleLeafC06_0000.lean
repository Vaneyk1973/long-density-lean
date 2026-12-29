import ScalePtsC06
import DPProof
import BlockC06_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C06_0000 : Params := ⟨[(1, 3529412), (2, 2272727), (3, 866310), (4, 3331551)], 12, 7, 2, 3, 10, 96049800000000, 29899800000000, [(112939838764830, 16949965835880), (62089947660510, 9288238175370), (43513470598290, 5337526606335), (43513469708940, 4802490000000), (37683709168644, 3201660000000), (38540719165410, 2286900000000), (37898248118940, 1715175000000), (40020750000000, 1334025000000), (34388200000000, 1067220000000), (32016600000000, 873180000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C06_0000 : p_C06_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C06_0000 : (p_C06_0000).Matrix ptsC06 m_C06_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C06_0000 : Leaf (7/3) (2/3) (13/48) (139/1000) 10 3 9 (joinGrid zsC06 48) m_C06_0000 := by
  have hh := Params.leaf (h := (13/48)) leaf_C06_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C06_0000)
    ok_C06_0000 ptsC06_ok (by rfl) mat_C06_0000 (by rfl) (by rfl)
  rw [show p_C06_0000.a = (7/3) by norm_num [Params.a,p_C06_0000],
      show p_C06_0000.c = (2/3) by norm_num [Params.c,p_C06_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C06_0001 : Params := ⟨[(1, 3529412), (2, 6470588)], 2, 7, 2, 3, 10, 2401245000000, 747495000000, [(2354161708206, 423749145897), (1082914430598, 400207500000), (1103840302488, 200103750000), (1400726250000, 120062250000), (1120581000000, 80041500000), (1067220000000, 57172500000), (996435000000, 42879375000), (1000518750000, 33350625000), (859705000000, 26680500000), (800415000000, 21829500000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C06_0001 : p_C06_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C06_0001 : (p_C06_0001).Matrix ptsC06 m_C06_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C06_0001 : Leaf (7/3) (2/3) (13/48) (139/1000) 10 3 9 (joinGrid zsC06 48) m_C06_0001 := by
  have hh := Params.leaf (h := (13/48)) leaf_C06_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C06_0001)
    ok_C06_0001 ptsC06_ok (by rfl) mat_C06_0001 (by rfl) (by rfl)
  rw [show p_C06_0001.a = (7/3) by norm_num [Params.a,p_C06_0001],
      show p_C06_0001.c = (2/3) by norm_num [Params.c,p_C06_0001],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C06_0002 : Params := ⟨[(1, 10000000)], 1, 7, 2, 3, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C06_0002 : p_C06_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C06_0002 : (p_C06_0002).Matrix ptsC06 m_C06_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C06_0002 : Leaf (7/3) (2/3) (13/48) (139/1000) 10 3 9 (joinGrid zsC06 48) m_C06_0002 := by
  have hh := Params.leaf (h := (13/48)) leaf_C06_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C06_0002)
    ok_C06_0002 ptsC06_ok (by rfl) mat_C06_0002 (by rfl) (by rfl)
  rw [show p_C06_0002.a = (7/3) by norm_num [Params.a,p_C06_0002],
      show p_C06_0002.c = (2/3) by norm_num [Params.c,p_C06_0002],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
