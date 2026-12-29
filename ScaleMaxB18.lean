import ScaleMax
import ScaleLeafB18_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B18 :
((p_B18_0000.ExactMax ∧
(p_B18_0001.ExactMax ∧
p_B18_0002.ExactMax)) ∧
(p_B18_0003.ExactMax ∧
(p_B18_0004.ExactMax ∧
p_B18_0005.ExactMax))) :=
⟨⟨ok_B18_0000.exactMax 64 (by decide +kernel),
⟨ok_B18_0001.exactMax 128 (by decide +kernel),
ok_B18_0002.exactMax 64 (by decide +kernel)⟩⟩,
⟨ok_B18_0003.exactMax 56 (by decide +kernel),
⟨ok_B18_0004.exactMax 56 (by decide +kernel),
ok_B18_0005.exactMax 17 (by decide +kernel)⟩⟩⟩
end LongReplay
