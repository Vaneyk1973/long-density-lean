import ScalePtsE02
import DPProof
import BlockE02_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_E02_0000 : Params := ⟨[(1, 6506849), (2, 1857629), (3, 1635521)], 6, 7, 9, 17, 10, 362854763714520, 112954788704520, [(267484100545200, 118052069626260), (228133428101040, 50584849863240), (179692298782920, 30237896976210), (201192514503750, 18142738185726), (165143117334888, 12095158790484), (161268783873120, 8639399136060), (150572384942760, 6479549352045), (151189484881050, 5039649496035), (129910964786680, 4031719596828), (120951587904840, 3298679670132)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_E02_0000 : p_E02_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_E02_0000 : (p_E02_0000).Matrix ptsE02 m_E02_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_E02_0000 : Leaf (7/3) (9/17) (9/40) (63/500) 10 3 8 (joinGrid zsE02 240) m_E02_0000 := by
  have hh := Params.leaf (h := (9/40)) leaf_E02_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_E02_0000)
    ok_E02_0000 ptsE02_ok (by rfl) mat_E02_0000 (by rfl) (by rfl)
  rw [show p_E02_0000.a = (7/3) by norm_num [Params.a,p_E02_0000],
      show p_E02_0000.c = (9/17) by norm_num [Params.c,p_E02_0000],
      show ((63:ℤ):ℝ) / ((500:ℤ):ℝ) = (63/500) by norm_num] at hh
  exact hh
end LongReplay
