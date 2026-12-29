import ScaleMax
import ScaleLeafE04_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_E04 :
(p_E04_0000.ExactMax ∧
(p_E04_0001.ExactMax ∧
p_E04_0002.ExactMax)) :=
⟨ok_E04_0000.exactMax 11 (by decide +kernel),
⟨ok_E04_0001.exactMax 11 (by decide +kernel),
ok_E04_0002.exactMax 11 (by decide +kernel)⟩⟩
end LongReplay
