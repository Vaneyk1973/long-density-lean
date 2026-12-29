import ScalePtsC04
import DPProof
import BlockC04_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C04_0000 : Params := ⟨[(1, 6804124), (2, 2182275), (4, 1013601)], 4, 7, 2, 3, 10, 96049800000000, 29899800000000, [(67580733728970, 32676737468760), (58668900312330, 14385697111170), (48993685496910, 7192848555585), (52783844222340, 4802490000000), (42876116533404, 3201660000000), (41426775530910, 2286900000000), (39261341795940, 1715175000000), (40020750000000, 1334025000000), (34388200000000, 1067220000000), (32016600000000, 873180000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C04_0000 : p_C04_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C04_0000 : (p_C04_0000).Matrix ptsC04 m_C04_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C04_0000 : Leaf (7/3) (2/3) (11/48) (139/1000) 10 3 8 (joinGrid zsC04 48) m_C04_0000 := by
  have hh := Params.leaf (h := (11/48)) leaf_C04_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C04_0000)
    ok_C04_0000 ptsC04_ok (by rfl) mat_C04_0000 (by rfl) (by rfl)
  rw [show p_C04_0000.a = (7/3) by norm_num [Params.a,p_C04_0000],
      show p_C04_0000.c = (2/3) by norm_num [Params.c,p_C04_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
