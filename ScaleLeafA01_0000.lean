import ScalePtsA01
import DPProof
import BlockA01_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_A01_0000 : Params := ⟨[(2, 10000000)], 2, 4, 0, 1, 10, 1746360, 388080, [(582120, 0), (291060, 291060), (388080, 145530), (582120, 87318), (465696, 58212), (485100, 41580), (475200, 31185), (509355, 24255), (431200, 19404), (407484, 15876)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_A01_0000 : p_A01_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_A01_0000 : (p_A01_0000).Matrix ptsA01 m_A01_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_A01_0000 : Leaf (4/3) 0 (1/8) (67/2000) 10 3 4 (joinGrid zsA01 48) m_A01_0000 := by
  have hh := Params.leaf (h := (1/8)) leaf_A01_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_A01_0000)
    ok_A01_0000 ptsA01_ok (by rfl) mat_A01_0000 (by rfl) (by rfl)
  rw [show p_A01_0000.a = (4/3) by norm_num [Params.a,p_A01_0000],
      show p_A01_0000.c = 0 by norm_num [Params.c,p_A01_0000],
      show ((67:ℤ):ℝ) / ((2000:ℤ):ℝ) = (67/2000) by norm_num] at hh
  exact hh
end LongReplay
