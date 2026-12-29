import ScaleMax
import ScaleLeafC15_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_C15 :
((p_C15_0000.ExactMax ∧
p_C15_0001.ExactMax) ∧
(p_C15_0002.ExactMax ∧
(p_C15_0003.ExactMax ∧
p_C15_0004.ExactMax))) :=
⟨⟨ok_C15_0000.exactMax 11 (by decide +kernel),
ok_C15_0001.exactMax 11 (by decide +kernel)⟩,
⟨ok_C15_0002.exactMax 11 (by decide +kernel),
⟨ok_C15_0003.exactMax 11 (by decide +kernel),
ok_C15_0004.exactMax 11 (by decide +kernel)⟩⟩⟩
end LongReplay
