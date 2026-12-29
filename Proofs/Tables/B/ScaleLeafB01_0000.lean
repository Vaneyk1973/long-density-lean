import ScalePtsB01
import DPProof
import BlockB01_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_B01_0000 : Params := ⟨[(3, 10000000)], 3, 1, 0, 1, 10, 3492720, 509355, [(-1164240, 0), (0, 0), (-388080, 291060), (291060, 174636), (232848, 116424), (388080, 83160), (451440, 62370), (582120, 48510), (474320, 38808), (465696, 31752)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_B01_0000 : p_B01_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_B01_0000 : (p_B01_0000).Matrix ptsB01 m_B01_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_B01_0000 : Leaf (1/3) 0 (1/16) (1/100) 10 3 2 (joinGrid zsB01 48) m_B01_0000 := by
  have hh := Params.leaf (h := (1/16)) leaf_B01_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_B01_0000)
    ok_B01_0000 ptsB01_ok (by rfl) mat_B01_0000 (by rfl) (by rfl)
  rw [show p_B01_0000.a = (1/3) by norm_num [Params.a,p_B01_0000],
      show p_B01_0000.c = 0 by norm_num [Params.c,p_B01_0000],
      show ((1:ℤ):ℝ) / ((100:ℤ):ℝ) = (1/100) by norm_num] at hh
  exact hh
end LongReplay
