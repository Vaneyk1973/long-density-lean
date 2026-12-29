import ScaleMax
import ScaleLeafB06_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B06 :
(((p_B06_0000.ExactMax ∧
(p_B06_0001.ExactMax ∧
p_B06_0002.ExactMax)) ∧
((p_B06_0003.ExactMax ∧
p_B06_0004.ExactMax) ∧
(p_B06_0005.ExactMax ∧
p_B06_0006.ExactMax))) ∧
(((p_B06_0007.ExactMax ∧
p_B06_0008.ExactMax) ∧
(p_B06_0009.ExactMax ∧
p_B06_0010.ExactMax)) ∧
((p_B06_0011.ExactMax ∧
p_B06_0012.ExactMax) ∧
(p_B06_0013.ExactMax ∧
p_B06_0014.ExactMax)))) :=
⟨⟨⟨ok_B06_0000.exactMax 64 (by decide +kernel),
⟨ok_B06_0001.exactMax 64 (by decide +kernel),
ok_B06_0002.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_B06_0003.exactMax 64 (by decide +kernel),
ok_B06_0004.exactMax 64 (by decide +kernel)⟩,
⟨ok_B06_0005.exactMax 64 (by decide +kernel),
ok_B06_0006.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_B06_0007.exactMax 64 (by decide +kernel),
ok_B06_0008.exactMax 64 (by decide +kernel)⟩,
⟨ok_B06_0009.exactMax 64 (by decide +kernel),
ok_B06_0010.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_B06_0011.exactMax 32 (by decide +kernel),
ok_B06_0012.exactMax 32 (by decide +kernel)⟩,
⟨ok_B06_0013.exactMax 25 (by decide +kernel),
ok_B06_0014.exactMax 25 (by decide +kernel)⟩⟩⟩⟩
end LongReplay
