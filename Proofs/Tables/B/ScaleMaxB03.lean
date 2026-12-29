import ScaleMax
import ScaleLeafB03_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B03 :
(((p_B03_0000.ExactMax ∧
p_B03_0001.ExactMax) ∧
(p_B03_0002.ExactMax ∧
(p_B03_0003.ExactMax ∧
p_B03_0004.ExactMax))) ∧
((p_B03_0005.ExactMax ∧
p_B03_0006.ExactMax) ∧
(p_B03_0007.ExactMax ∧
(p_B03_0008.ExactMax ∧
p_B03_0009.ExactMax)))) :=
⟨⟨⟨ok_B03_0000.exactMax 32 (by decide +kernel),
ok_B03_0001.exactMax 32 (by decide +kernel)⟩,
⟨ok_B03_0002.exactMax 32 (by decide +kernel),
⟨ok_B03_0003.exactMax 32 (by decide +kernel),
ok_B03_0004.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B03_0005.exactMax 32 (by decide +kernel),
ok_B03_0006.exactMax 32 (by decide +kernel)⟩,
⟨ok_B03_0007.exactMax 32 (by decide +kernel),
⟨ok_B03_0008.exactMax 32 (by decide +kernel),
ok_B03_0009.exactMax 25 (by decide +kernel)⟩⟩⟩⟩
end LongReplay
