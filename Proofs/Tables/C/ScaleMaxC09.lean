import ScaleMax
import ScaleLeafC09_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_C09 :
((p_C09_0000.ExactMax ∧
p_C09_0001.ExactMax) ∧
(p_C09_0002.ExactMax ∧
p_C09_0003.ExactMax)) :=
⟨⟨ok_C09_0000.exactMax 11 (by decide +kernel),
ok_C09_0001.exactMax 11 (by decide +kernel)⟩,
⟨ok_C09_0002.exactMax 11 (by decide +kernel),
ok_C09_0003.exactMax 11 (by decide +kernel)⟩⟩
end LongReplay
