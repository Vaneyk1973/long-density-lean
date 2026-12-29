import ScalePtsC03
import DPProof
import BlockC03_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C03_0000 : Params := ⟨[(1, 6060606), (2, 1977607), (4, 1961787)], 4, 7, 8, 13, 10, 178378200000000, 55528200000000, [(147226602773250, 54053999459460), (114794201359530, 23897366102610), (90536229013230, 11948683051305), (93286564343280, 8918910000000), (76782728605968, 5945940000000), (75091883355720, 4247100000000), (72043202634480, 3185325000000), (74324250000000, 2477475000000), (63863800000000, 1981980000000), (59459400000000, 1621620000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C03_0000 : p_C03_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C03_0000 : (p_C03_0000).Matrix ptsC03 m_C03_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C03_0000 : Leaf (7/3) (8/13) (5/24) (139/1000) 10 3 7 (joinGrid zsC03 48) m_C03_0000 := by
  have hh := Params.leaf (h := (5/24)) leaf_C03_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C03_0000)
    ok_C03_0000 ptsC03_ok (by rfl) mat_C03_0000 (by rfl) (by rfl)
  rw [show p_C03_0000.a = (7/3) by norm_num [Params.a,p_C03_0000],
      show p_C03_0000.c = (8/13) by norm_num [Params.c,p_C03_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
