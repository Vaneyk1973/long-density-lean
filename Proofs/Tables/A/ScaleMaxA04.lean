import ScaleMax
import ScaleLeafA04_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A04 :
(((p_A04_0000.ExactMax ∧
p_A04_0001.ExactMax) ∧
(p_A04_0002.ExactMax ∧
(p_A04_0003.ExactMax ∧
p_A04_0004.ExactMax))) ∧
((p_A04_0005.ExactMax ∧
p_A04_0006.ExactMax) ∧
(p_A04_0007.ExactMax ∧
(p_A04_0008.ExactMax ∧
p_A04_0009.ExactMax)))) :=
⟨⟨⟨ok_A04_0000.exactMax 17 (by decide +kernel),
ok_A04_0001.exactMax 17 (by decide +kernel)⟩,
⟨ok_A04_0002.exactMax 17 (by decide +kernel),
⟨ok_A04_0003.exactMax 17 (by decide +kernel),
ok_A04_0004.exactMax 17 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A04_0005.exactMax 17 (by decide +kernel),
ok_A04_0006.exactMax 17 (by decide +kernel)⟩,
⟨ok_A04_0007.exactMax 17 (by decide +kernel),
⟨ok_A04_0008.exactMax 17 (by decide +kernel),
ok_A04_0009.exactMax 17 (by decide +kernel)⟩⟩⟩⟩
end LongReplay
