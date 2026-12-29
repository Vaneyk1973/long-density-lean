import ScaleMax
import ScaleLeafE05_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_E05 :
((p_E05_0000.ExactMax ∧
p_E05_0001.ExactMax) ∧
(p_E05_0002.ExactMax ∧
p_E05_0003.ExactMax)) :=
⟨⟨ok_E05_0000.exactMax 25 (by decide +kernel),
ok_E05_0001.exactMax 25 (by decide +kernel)⟩,
⟨ok_E05_0002.exactMax 25 (by decide +kernel),
ok_E05_0003.exactMax 25 (by decide +kernel)⟩⟩
end LongReplay
