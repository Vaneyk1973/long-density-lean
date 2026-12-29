import ScaleMax
import ScaleLeafB04_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B04 :
(((p_B04_0000.ExactMax ∧
(p_B04_0001.ExactMax ∧
p_B04_0002.ExactMax)) ∧
((p_B04_0003.ExactMax ∧
p_B04_0004.ExactMax) ∧
(p_B04_0005.ExactMax ∧
p_B04_0006.ExactMax))) ∧
(((p_B04_0007.ExactMax ∧
p_B04_0008.ExactMax) ∧
(p_B04_0009.ExactMax ∧
p_B04_0010.ExactMax)) ∧
((p_B04_0011.ExactMax ∧
p_B04_0012.ExactMax) ∧
(p_B04_0013.ExactMax ∧
p_B04_0014.ExactMax)))) :=
⟨⟨⟨ok_B04_0000.exactMax 32 (by decide +kernel),
⟨ok_B04_0001.exactMax 32 (by decide +kernel),
ok_B04_0002.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_B04_0003.exactMax 32 (by decide +kernel),
ok_B04_0004.exactMax 32 (by decide +kernel)⟩,
⟨ok_B04_0005.exactMax 32 (by decide +kernel),
ok_B04_0006.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_B04_0007.exactMax 32 (by decide +kernel),
ok_B04_0008.exactMax 32 (by decide +kernel)⟩,
⟨ok_B04_0009.exactMax 32 (by decide +kernel),
ok_B04_0010.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_B04_0011.exactMax 32 (by decide +kernel),
ok_B04_0012.exactMax 32 (by decide +kernel)⟩,
⟨ok_B04_0013.exactMax 32 (by decide +kernel),
ok_B04_0014.exactMax 25 (by decide +kernel)⟩⟩⟩⟩
end LongReplay
