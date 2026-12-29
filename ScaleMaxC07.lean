import ScaleMax
import ScaleLeafC07_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_C07 :
(p_C07_0000.ExactMax ∧
(p_C07_0001.ExactMax ∧
p_C07_0002.ExactMax)) :=
⟨ok_C07_0000.exactMax 11 (by decide +kernel),
⟨ok_C07_0001.exactMax 11 (by decide +kernel),
ok_C07_0002.exactMax 11 (by decide +kernel)⟩⟩
end LongReplay
