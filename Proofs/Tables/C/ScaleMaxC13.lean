import ScaleMax
import ScaleLeafC13_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_C13 :
((p_C13_0000.ExactMax ∧
(p_C13_0001.ExactMax ∧
p_C13_0002.ExactMax)) ∧
(p_C13_0003.ExactMax ∧
(p_C13_0004.ExactMax ∧
p_C13_0005.ExactMax))) :=
⟨⟨ok_C13_0000.exactMax 11 (by decide +kernel),
⟨ok_C13_0001.exactMax 11 (by decide +kernel),
ok_C13_0002.exactMax 11 (by decide +kernel)⟩⟩,
⟨ok_C13_0003.exactMax 11 (by decide +kernel),
⟨ok_C13_0004.exactMax 11 (by decide +kernel),
ok_C13_0005.exactMax 11 (by decide +kernel)⟩⟩⟩
end LongReplay
