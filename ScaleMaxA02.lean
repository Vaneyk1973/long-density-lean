import ScaleMax
import ScaleLeafA02_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A02 :
((p_A02_0000.ExactMax ∧
p_A02_0001.ExactMax) ∧
(p_A02_0002.ExactMax ∧
(p_A02_0003.ExactMax ∧
p_A02_0004.ExactMax))) :=
⟨⟨ok_A02_0000.exactMax 17 (by decide +kernel),
ok_A02_0001.exactMax 17 (by decide +kernel)⟩,
⟨ok_A02_0002.exactMax 17 (by decide +kernel),
⟨ok_A02_0003.exactMax 17 (by decide +kernel),
ok_A02_0004.exactMax 17 (by decide +kernel)⟩⟩⟩
end LongReplay
