import ScalePtsC15
import DPProof
import BlockC15_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C15_0000 : Params := ⟨[(1, 3887397), (2, 2780375), (4, 3332228)], 4, 7, 682, 683, 10, 32801006700000000, 10210781700000000, [(36448643743440390, 6375526752127995), (17322060707215110, 3645160567434540), (13170091430408220, 1822580283717270), (13676900423127480, 1640050335000000), (12032924368876488, 1093366890000000), (12456050696494020, 780976350000000), (12608992276186680, 585732262500000), (13667086125000000, 455569537500000), (11743570300000000, 364455630000000), (10933668900000000, 298190970000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C15_0000 : p_C15_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C15_0000 : (p_C15_0000).Matrix ptsC15 m_C15_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C15_0000 : Leaf (7/3) (682/683) (1/3) (139/1000) 10 3 11 (joinGrid zsC15 48) m_C15_0000 := by
  have hh := Params.leaf (h := (1/3)) leaf_C15_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C15_0000)
    ok_C15_0000 ptsC15_ok (by rfl) mat_C15_0000 (by rfl) (by rfl)
  rw [show p_C15_0000.a = (7/3) by norm_num [Params.a,p_C15_0000],
      show p_C15_0000.c = (682/683) by norm_num [Params.c,p_C15_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C15_0001 : Params := ⟨[(1, 10000000)], 1, 7, 682, 683, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C15_0001 : p_C15_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C15_0001 : (p_C15_0001).Matrix ptsC15 m_C15_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C15_0001 : Leaf (7/3) (682/683) (1/3) (139/1000) 10 3 11 (joinGrid zsC15 48) m_C15_0001 := by
  have hh := Params.leaf (h := (1/3)) leaf_C15_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C15_0001)
    ok_C15_0001 ptsC15_ok (by rfl) mat_C15_0001 (by rfl) (by rfl)
  rw [show p_C15_0001.a = (7/3) by norm_num [Params.a,p_C15_0001],
      show p_C15_0001.c = (682/683) by norm_num [Params.c,p_C15_0001],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C15_0002 : Params := ⟨[(1, 3887397), (2, 6112603)], 2, 7, 682, 683, 10, 6560201340000000, 2042156340000000, [(6196724419148802, 1275105350425599), (2371407811903746, 1093366890000000), (2754751967512776, 546683445000000), (3826784115000000, 328010067000000), (3061427292000000, 218673378000000), (2915645040000000, 156195270000000), (2722260420000000, 117146452500000), (2733417225000000, 91113907500000), (2348714060000000, 72891126000000), (2186733780000000, 59638194000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C15_0002 : p_C15_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C15_0002 : (p_C15_0002).Matrix ptsC15 m_C15_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C15_0002 : Leaf (7/3) (682/683) (1/3) (139/1000) 10 3 11 (joinGrid zsC15 48) m_C15_0002 := by
  have hh := Params.leaf (h := (1/3)) leaf_C15_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C15_0002)
    ok_C15_0002 ptsC15_ok (by rfl) mat_C15_0002 (by rfl) (by rfl)
  rw [show p_C15_0002.a = (7/3) by norm_num [Params.a,p_C15_0002],
      show p_C15_0002.c = (682/683) by norm_num [Params.c,p_C15_0002],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C15_0003 : Params := ⟨[(1, 8330890), (2, 1669110)], 2, 7, 682, 683, 10, 656020134000000, 204215634000000, [(328170354586074, 273261578706963), (382678426547802, 109336689000000), (340158594687912, 54668344500000), (382678411500000, 32801006700000), (306142729200000, 21867337800000), (291564504000000, 15619527000000), (272226042000000, 11714645250000), (273341722500000, 9111390750000), (234871406000000, 7289112600000), (218673378000000, 5963819400000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C15_0003 : p_C15_0003.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C15_0003 : (p_C15_0003).Matrix ptsC15 m_C15_0003 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C15_0003 : Leaf (7/3) (682/683) (1/3) (139/1000) 10 3 11 (joinGrid zsC15 48) m_C15_0003 := by
  have hh := Params.leaf (h := (1/3)) leaf_C15_0003
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C15_0003)
    ok_C15_0003 ptsC15_ok (by rfl) mat_C15_0003 (by rfl) (by rfl)
  rw [show p_C15_0003.a = (7/3) by norm_num [Params.a,p_C15_0003],
      show p_C15_0003.c = (682/683) by norm_num [Params.c,p_C15_0003],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C15_0004 : Params := ⟨[(1, 10000000)], 1, 7, 682, 683, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C15_0004 : p_C15_0004.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C15_0004 : (p_C15_0004).Matrix ptsC15 m_C15_0004 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C15_0004 : Leaf (7/3) (682/683) (1/3) (139/1000) 10 3 11 (joinGrid zsC15 48) m_C15_0004 := by
  have hh := Params.leaf (h := (1/3)) leaf_C15_0004
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C15_0004)
    ok_C15_0004 ptsC15_ok (by rfl) mat_C15_0004 (by rfl) (by rfl)
  rw [show p_C15_0004.a = (7/3) by norm_num [Params.a,p_C15_0004],
      show p_C15_0004.c = (682/683) by norm_num [Params.c,p_C15_0004],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
