import ScaleMax
import ScaleLeafD02_0000
import ScaleLeafD02_0015
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_D02 :
((((p_D02_0000.ExactMax ∧
p_D02_0001.ExactMax) ∧
(p_D02_0002.ExactMax ∧
p_D02_0003.ExactMax)) ∧
((p_D02_0004.ExactMax ∧
p_D02_0005.ExactMax) ∧
(p_D02_0006.ExactMax ∧
(p_D02_0007.ExactMax ∧
p_D02_0008.ExactMax)))) ∧
(((p_D02_0009.ExactMax ∧
p_D02_0010.ExactMax) ∧
(p_D02_0011.ExactMax ∧
p_D02_0012.ExactMax)) ∧
((p_D02_0013.ExactMax ∧
p_D02_0014.ExactMax) ∧
(p_D02_0015.ExactMax ∧
(p_D02_0016.ExactMax ∧
p_D02_0017.ExactMax))))) :=
⟨⟨⟨⟨ok_D02_0000.exactMax 128 (by decide +kernel),
ok_D02_0001.exactMax 64 (by decide +kernel)⟩,
⟨ok_D02_0002.exactMax 64 (by decide +kernel),
ok_D02_0003.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_D02_0004.exactMax 64 (by decide +kernel),
ok_D02_0005.exactMax 32 (by decide +kernel)⟩,
⟨ok_D02_0006.exactMax 32 (by decide +kernel),
⟨ok_D02_0007.exactMax 32 (by decide +kernel),
ok_D02_0008.exactMax 64 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_D02_0009.exactMax 32 (by decide +kernel),
ok_D02_0010.exactMax 32 (by decide +kernel)⟩,
⟨ok_D02_0011.exactMax 32 (by decide +kernel),
ok_D02_0012.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_D02_0013.exactMax 32 (by decide +kernel),
ok_D02_0014.exactMax 32 (by decide +kernel)⟩,
⟨ok_D02_0015.exactMax 32 (by decide +kernel),
⟨ok_D02_0016.exactMax 32 (by decide +kernel),
ok_D02_0017.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩
end LongReplay
