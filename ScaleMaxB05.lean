import ScaleMax
import ScaleLeafB05_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B05 :
(((p_B05_0000.ExactMax ∧
p_B05_0001.ExactMax) ∧
(p_B05_0002.ExactMax ∧
(p_B05_0003.ExactMax ∧
p_B05_0004.ExactMax))) ∧
((p_B05_0005.ExactMax ∧
(p_B05_0006.ExactMax ∧
p_B05_0007.ExactMax)) ∧
(p_B05_0008.ExactMax ∧
(p_B05_0009.ExactMax ∧
p_B05_0010.ExactMax)))) :=
⟨⟨⟨ok_B05_0000.exactMax 64 (by decide +kernel),
ok_B05_0001.exactMax 64 (by decide +kernel)⟩,
⟨ok_B05_0002.exactMax 64 (by decide +kernel),
⟨ok_B05_0003.exactMax 32 (by decide +kernel),
ok_B05_0004.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B05_0005.exactMax 32 (by decide +kernel),
⟨ok_B05_0006.exactMax 32 (by decide +kernel),
ok_B05_0007.exactMax 32 (by decide +kernel)⟩⟩,
⟨ok_B05_0008.exactMax 32 (by decide +kernel),
⟨ok_B05_0009.exactMax 32 (by decide +kernel),
ok_B05_0010.exactMax 32 (by decide +kernel)⟩⟩⟩⟩
end LongReplay
