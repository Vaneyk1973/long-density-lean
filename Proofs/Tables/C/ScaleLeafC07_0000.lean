import ScalePtsC07
import DPProof
import BlockC07_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C07_0000 : Params := ⟨[(1, 3646865), (2, 2077239), (3, 887508), (4, 3388388)], 12, 7, 27, 35, 10, 1680871500000000, 523246500000000, [(1962669326829750, 306495572142375), (1043182762481475, 160358054610600), (722466689812560, 92610584832150), (722466697283100, 84043575000000), (637253740300716, 56029050000000), (661622327697870, 40020750000000), (657154847192580, 30015562500000), (700363125000000, 23345437500000), (601793500000000, 18676350000000), (560290500000000, 15280650000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C07_0000 : p_C07_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C07_0000 : (p_C07_0000).Matrix ptsC07 m_C07_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C07_0000 : Leaf (7/3) (27/35) (7/24) (139/1000) 10 3 9 (joinGrid zsC07 48) m_C07_0000 := by
  have hh := Params.leaf (h := (7/24)) leaf_C07_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C07_0000)
    ok_C07_0000 ptsC07_ok (by rfl) mat_C07_0000 (by rfl) (by rfl)
  rw [show p_C07_0000.a = (7/3) by norm_num [Params.a,p_C07_0000],
      show p_C07_0000.c = (27/35) by norm_num [Params.c,p_C07_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C07_0001 : Params := ⟨[(1, 3646865), (2, 6353135)], 2, 7, 27, 35, 10, 9604980000000, 2989980000000, [(9303833461230, 1751403269385), (4049624522097, 1600830000000), (4290013120932, 800415000000), (5602905000000, 480249000000), (4482324000000, 320166000000), (4268880000000, 228690000000), (3985740000000, 171517500000), (4002075000000, 133402500000), (3438820000000, 106722000000), (3201660000000, 87318000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C07_0001 : p_C07_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C07_0001 : (p_C07_0001).Matrix ptsC07 m_C07_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C07_0001 : Leaf (7/3) (27/35) (7/24) (139/1000) 10 3 9 (joinGrid zsC07 48) m_C07_0001 := by
  have hh := Params.leaf (h := (7/24)) leaf_C07_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C07_0001)
    ok_C07_0001 ptsC07_ok (by rfl) mat_C07_0001 (by rfl) (by rfl)
  rw [show p_C07_0001.a = (7/3) by norm_num [Params.a,p_C07_0001],
      show p_C07_0001.c = (27/35) by norm_num [Params.c,p_C07_0001],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C07_0002 : Params := ⟨[(1, 10000000)], 1, 7, 27, 35, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C07_0002 : p_C07_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C07_0002 : (p_C07_0002).Matrix ptsC07 m_C07_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C07_0002 : Leaf (7/3) (27/35) (7/24) (139/1000) 10 3 9 (joinGrid zsC07 48) m_C07_0002 := by
  have hh := Params.leaf (h := (7/24)) leaf_C07_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C07_0002)
    ok_C07_0002 ptsC07_ok (by rfl) mat_C07_0002 (by rfl) (by rfl)
  rw [show p_C07_0002.a = (7/3) by norm_num [Params.a,p_C07_0002],
      show p_C07_0002.c = (27/35) by norm_num [Params.c,p_C07_0002],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
