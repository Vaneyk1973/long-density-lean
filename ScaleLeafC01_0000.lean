import ScalePtsC01
import DPProof
import BlockC01_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C01_0000 : Params := ⟨[(1, 10000000)], 1, 7, 0, 1, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C01_0000 : p_C01_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C01_0000 : (p_C01_0000).Matrix ptsC01 m_C01_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C01_0000 : Leaf (7/3) 0 (1/8) (139/1000) 10 3 4 (joinGrid zsC01 48) m_C01_0000 := by
  have hh := Params.leaf (h := (1/8)) leaf_C01_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C01_0000)
    ok_C01_0000 ptsC01_ok (by rfl) mat_C01_0000 (by rfl) (by rfl)
  rw [show p_C01_0000.a = (7/3) by norm_num [Params.a,p_C01_0000],
      show p_C01_0000.c = 0 by norm_num [Params.c,p_C01_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
