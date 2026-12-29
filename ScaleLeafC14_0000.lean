import ScalePtsC14
import DPProof
import BlockC14_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C14_0000 : Params := ⟨[(1, 3885906), (2, 2782973), (4, 3331121)], 4, 7, 1022, 1025, 10, 98451045000000000, 30647295000000000, [(109408526526395250, 19128575323588500), (52022788623042930, 10942635108809250), (39557127303089550, 5471317554404625), (41080152102301620, 4922552250000000), (36134046511380972, 3281701500000000), (37397832831450630, 2344072500000000), (37850842809606420, 1758054375000000), (41021268750000000, 1367375625000000), (35247905000000000, 1093900500000000), (32817015000000000, 895009500000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C14_0000 : p_C14_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C14_0000 : (p_C14_0000).Matrix ptsC14 m_C14_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C14_0000 : Leaf (7/3) (1022/1025) (341/1024) (139/1000) 10 3 11 (joinGrid zsC14 3072) m_C14_0000 := by
  have hh := Params.leaf (h := (341/1024)) leaf_C14_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C14_0000)
    ok_C14_0000 ptsC14_ok (by rfl) mat_C14_0000 (by rfl) (by rfl)
  rw [show p_C14_0000.a = (7/3) by norm_num [Params.a,p_C14_0000],
      show p_C14_0000.c = (1022/1025) by norm_num [Params.c,p_C14_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C14_0001 : Params := ⟨[(1, 10000000)], 1, 7, 1022, 1025, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C14_0001 : p_C14_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C14_0001 : (p_C14_0001).Matrix ptsC14 m_C14_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C14_0001 : Leaf (7/3) (1022/1025) (341/1024) (139/1000) 10 3 11 (joinGrid zsC14 3072) m_C14_0001 := by
  have hh := Params.leaf (h := (341/1024)) leaf_C14_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C14_0001)
    ok_C14_0001 ptsC14_ok (by rfl) mat_C14_0001 (by rfl) (by rfl)
  rw [show p_C14_0001.a = (7/3) by norm_num [Params.a,p_C14_0001],
      show p_C14_0001.c = (1022/1025) by norm_num [Params.c,p_C14_0001],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C14_0002 : Params := ⟨[(1, 3885906), (2, 6114094)], 2, 7, 1022, 1025, 10, 4922552250000000, 1532364750000000, [(4650545467641150, 956428766179425), (1781258572473534, 820425375000000), (2067887726654904, 410212687500000), (2871488812500000, 246127612500000), (2297191050000000, 164085075000000), (2187801000000000, 117203625000000), (2042691750000000, 87902718750000), (2051063437500000, 68368781250000), (1762395250000000, 54695025000000), (1640850750000000, 44750475000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C14_0002 : p_C14_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C14_0002 : (p_C14_0002).Matrix ptsC14 m_C14_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C14_0002 : Leaf (7/3) (1022/1025) (341/1024) (139/1000) 10 3 11 (joinGrid zsC14 3072) m_C14_0002 := by
  have hh := Params.leaf (h := (341/1024)) leaf_C14_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C14_0002)
    ok_C14_0002 ptsC14_ok (by rfl) mat_C14_0002 (by rfl) (by rfl)
  rw [show p_C14_0002.a = (7/3) by norm_num [Params.a,p_C14_0002],
      show p_C14_0002.c = (1022/1025) by norm_num [Params.c,p_C14_0002],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C14_0003 : Params := ⟨[(1, 8328441), (2, 1671559)], 2, 7, 1022, 1025, 10, 9845104500000000, 3064729500000000, [(4927368803291550, 4099718598354225), (5742977641968798, 1640850750000000), (5104869007541688, 820425375000000), (5742977625000000, 492255225000000), (4594382100000000, 328170150000000), (4375602000000000, 234407250000000), (4085383500000000, 175805437500000), (4102126875000000, 136737562500000), (3524790500000000, 109390050000000), (3281701500000000, 89500950000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C14_0003 : p_C14_0003.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C14_0003 : (p_C14_0003).Matrix ptsC14 m_C14_0003 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C14_0003 : Leaf (7/3) (1022/1025) (341/1024) (139/1000) 10 3 11 (joinGrid zsC14 3072) m_C14_0003 := by
  have hh := Params.leaf (h := (341/1024)) leaf_C14_0003
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C14_0003)
    ok_C14_0003 ptsC14_ok (by rfl) mat_C14_0003 (by rfl) (by rfl)
  rw [show p_C14_0003.a = (7/3) by norm_num [Params.a,p_C14_0003],
      show p_C14_0003.c = (1022/1025) by norm_num [Params.c,p_C14_0003],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C14_0004 : Params := ⟨[(1, 10000000)], 1, 7, 1022, 1025, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C14_0004 : p_C14_0004.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C14_0004 : (p_C14_0004).Matrix ptsC14 m_C14_0004 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C14_0004 : Leaf (7/3) (1022/1025) (341/1024) (139/1000) 10 3 11 (joinGrid zsC14 3072) m_C14_0004 := by
  have hh := Params.leaf (h := (341/1024)) leaf_C14_0004
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C14_0004)
    ok_C14_0004 ptsC14_ok (by rfl) mat_C14_0004 (by rfl) (by rfl)
  rw [show p_C14_0004.a = (7/3) by norm_num [Params.a,p_C14_0004],
      show p_C14_0004.c = (1022/1025) by norm_num [Params.c,p_C14_0004],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
