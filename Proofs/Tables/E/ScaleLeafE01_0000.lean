import ScalePtsE01
import DPProof
import BlockE01_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_E01_0000 : Params := ⟨[(1, 10000000)], 1, 7, 0, 1, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_E01_0000 : p_E01_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_E01_0000 : (p_E01_0000).Matrix ptsE01 m_E01_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_E01_0000 : Leaf (7/3) 0 (3/20) (63/500) 10 3 5 (joinGrid zsE01 240) m_E01_0000 := by
  have hh := Params.leaf (h := (3/20)) leaf_E01_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_E01_0000)
    ok_E01_0000 ptsE01_ok (by rfl) mat_E01_0000 (by rfl) (by rfl)
  rw [show p_E01_0000.a = (7/3) by norm_num [Params.a,p_E01_0000],
      show p_E01_0000.c = 0 by norm_num [Params.c,p_E01_0000],
      show ((63:ℤ):ℝ) / ((500:ℤ):ℝ) = (63/500) by norm_num] at hh
  exact hh
end LongReplay
