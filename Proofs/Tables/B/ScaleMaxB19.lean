import ScaleMax
import ScaleLeafB19_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B19 :
((p_B19_0000.ExactMax ∧
(p_B19_0001.ExactMax ∧
p_B19_0002.ExactMax)) ∧
(p_B19_0003.ExactMax ∧
(p_B19_0004.ExactMax ∧
p_B19_0005.ExactMax))) :=
⟨⟨ok_B19_0000.exactMax 64 (by decide +kernel),
⟨ok_B19_0001.exactMax 128 (by decide +kernel),
ok_B19_0002.exactMax 64 (by decide +kernel)⟩⟩,
⟨ok_B19_0003.exactMax 56 (by decide +kernel),
⟨ok_B19_0004.exactMax 56 (by decide +kernel),
ok_B19_0005.exactMax 16 (by decide +kernel)⟩⟩⟩
end LongReplay
