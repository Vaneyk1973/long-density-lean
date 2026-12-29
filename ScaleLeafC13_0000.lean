import ScalePtsC13
import DPProof
import BlockC13_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C13_0000 : Params := ⟨[(1, 3882927), (2, 2342390), (4, 3438082), (8, 336602)], 8, 7, 170, 171, 10, 32849034884903160, 10032684475232160, [(37519835950687860, 6377519586174660), (18387275050253340, 3408260580883620), (13413924893435220, 1704130290441810), (13274883324084690, 1587166495572042), (11687393511438876, 1058110997048028), (12081063387351420, 755793569320020), (12235802359867020, 566845176990015), (13274883295269750, 456236595623655), (11452028735063840, 364989276498924), (10702349550903780, 298627589862756)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C13_0000 : p_C13_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C13_0000 : (p_C13_0000).Matrix ptsC13 m_C13_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C13_0000 : Leaf (7/3) (170/171) (511/1536) (139/1000) 10 3 11 (joinGrid zsC13 1536) m_C13_0000 := by
  have hh := Params.leaf (h := (511/1536)) leaf_C13_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C13_0000)
    ok_C13_0000 ptsC13_ok (by rfl) mat_C13_0000 (by rfl) (by rfl)
  rw [show p_C13_0000.a = (7/3) by norm_num [Params.a,p_C13_0000],
      show p_C13_0000.c = (170/171) by norm_num [Params.c,p_C13_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C13_0001 : Params := ⟨[(1, 3882927), (2, 3003278), (3, 3113795)], 6, 7, 170, 171, 10, 182494620000000, 56809620000000, [(191406525774156, 35430664367637), (85114542009420, 20944922745285), (64169624867040, 15207885000000), (87624270633900, 9124731000000), (77631786253560, 6083154000000), (81108720000000, 4345110000000), (75729060000000, 3258832500000), (76039425000000, 2534647500000), (65337580000000, 2027718000000), (60831540000000, 1659042000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C13_0001 : p_C13_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C13_0001 : (p_C13_0001).Matrix ptsC13 m_C13_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C13_0001 : Leaf (7/3) (170/171) (511/1536) (139/1000) 10 3 11 (joinGrid zsC13 1536) m_C13_0001 := by
  have hh := Params.leaf (h := (511/1536)) leaf_C13_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C13_0001)
    ok_C13_0001 ptsC13_ok (by rfl) mat_C13_0001 (by rfl) (by rfl)
  rw [show p_C13_0001.a = (7/3) by norm_num [Params.a,p_C13_0001],
      show p_C13_0001.c = (170/171) by norm_num [Params.c,p_C13_0001],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C13_0002 : Params := ⟨[(1, 10000000)], 1, 7, 170, 171, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C13_0002 : p_C13_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C13_0002 : (p_C13_0002).Matrix ptsC13 m_C13_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C13_0002 : Leaf (7/3) (170/171) (511/1536) (139/1000) 10 3 11 (joinGrid zsC13 1536) m_C13_0002 := by
  have hh := Params.leaf (h := (511/1536)) leaf_C13_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C13_0002)
    ok_C13_0002 ptsC13_ok (by rfl) mat_C13_0002 (by rfl) (by rfl)
  rw [show p_C13_0002.a = (7/3) by norm_num [Params.a,p_C13_0002],
      show p_C13_0002.c = (170/171) by norm_num [Params.c,p_C13_0002],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C13_0003 : Params := ⟨[(1, 3882927), (2, 6117073)], 2, 7, 170, 171, 10, 182494620000000, 56809620000000, [(172464831264726, 35430664367637), (66172847499990, 30415770000000), (76723574444440, 15207885000000), (106455195000000, 9124731000000), (85164156000000, 6083154000000), (81108720000000, 4345110000000), (75729060000000, 3258832500000), (76039425000000, 2534647500000), (65337580000000, 2027718000000), (60831540000000, 1659042000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C13_0003 : p_C13_0003.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C13_0003 : (p_C13_0003).Matrix ptsC13 m_C13_0003 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C13_0003 : Leaf (7/3) (170/171) (511/1536) (139/1000) 10 3 11 (joinGrid zsC13 1536) m_C13_0003 := by
  have hh := Params.leaf (h := (511/1536)) leaf_C13_0003
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C13_0003)
    ok_C13_0003 ptsC13_ok (by rfl) mat_C13_0003 (by rfl) (by rfl)
  rw [show p_C13_0003.a = (7/3) by norm_num [Params.a,p_C13_0003],
      show p_C13_0003.c = (170/171) by norm_num [Params.c,p_C13_0003],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C13_0004 : Params := ⟨[(1, 8323529), (2, 1676471)], 2, 7, 170, 171, 10, 182494620000000, 56809620000000, [(91426233808602, 75949963095699), (106455191264730, 30415770000000), (94626838339880, 15207885000000), (106455195000000, 9124731000000), (85164156000000, 6083154000000), (81108720000000, 4345110000000), (75729060000000, 3258832500000), (76039425000000, 2534647500000), (65337580000000, 2027718000000), (60831540000000, 1659042000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C13_0004 : p_C13_0004.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C13_0004 : (p_C13_0004).Matrix ptsC13 m_C13_0004 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C13_0004 : Leaf (7/3) (170/171) (511/1536) (139/1000) 10 3 11 (joinGrid zsC13 1536) m_C13_0004 := by
  have hh := Params.leaf (h := (511/1536)) leaf_C13_0004
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C13_0004)
    ok_C13_0004 ptsC13_ok (by rfl) mat_C13_0004 (by rfl) (by rfl)
  rw [show p_C13_0004.a = (7/3) by norm_num [Params.a,p_C13_0004],
      show p_C13_0004.c = (170/171) by norm_num [Params.c,p_C13_0004],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C13_0005 : Params := ⟨[(1, 10000000)], 1, 7, 170, 171, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C13_0005 : p_C13_0005.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C13_0005 : (p_C13_0005).Matrix ptsC13 m_C13_0005 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C13_0005 : Leaf (7/3) (170/171) (511/1536) (139/1000) 10 3 11 (joinGrid zsC13 1536) m_C13_0005 := by
  have hh := Params.leaf (h := (511/1536)) leaf_C13_0005
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C13_0005)
    ok_C13_0005 ptsC13_ok (by rfl) mat_C13_0005 (by rfl) (by rfl)
  rw [show p_C13_0005.a = (7/3) by norm_num [Params.a,p_C13_0005],
      show p_C13_0005.c = (170/171) by norm_num [Params.c,p_C13_0005],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
