import ScalePtsC02
import DPProof
import BlockC02_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C02_0000 : Params := ⟨[(1, 5692308), (2, 2313929), (4, 1993763)], 4, 7, 3, 7, 10, 672348600000000, 209298600000000, [(580768456632210, 191360765728440), (453194644829850, 89716370636970), (355518496532430, 44858185318485), (363478269390390, 33617430000000), (296527631634234, 22411620000000), (287650735318485, 16008300000000), (273725764785990, 12006225000000), (280145250000000, 9338175000000), (240717400000000, 7470540000000), (224116200000000, 6112260000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C02_0000 : p_C02_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C02_0000 : (p_C02_0000).Matrix ptsC02 m_C02_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C02_0000 : Leaf (7/3) (3/7) (3/16) (139/1000) 10 3 6 (joinGrid zsC02 48) m_C02_0000 := by
  have hh := Params.leaf (h := (3/16)) leaf_C02_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C02_0000)
    ok_C02_0000 ptsC02_ok (by rfl) mat_C02_0000 (by rfl) (by rfl)
  rw [show p_C02_0000.a = (7/3) by norm_num [Params.a,p_C02_0000],
      show p_C02_0000.c = (3/7) by norm_num [Params.c,p_C02_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
