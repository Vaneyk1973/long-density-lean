import ScaleMax
import ScaleLeafB07_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B07 :
((((p_B07_0000.ExactMax ∧
p_B07_0001.ExactMax) ∧
(p_B07_0002.ExactMax ∧
(p_B07_0003.ExactMax ∧
p_B07_0004.ExactMax))) ∧
((p_B07_0005.ExactMax ∧
p_B07_0006.ExactMax) ∧
(p_B07_0007.ExactMax ∧
(p_B07_0008.ExactMax ∧
p_B07_0009.ExactMax)))) ∧
(((p_B07_0010.ExactMax ∧
p_B07_0011.ExactMax) ∧
(p_B07_0012.ExactMax ∧
(p_B07_0013.ExactMax ∧
p_B07_0014.ExactMax))) ∧
((p_B07_0015.ExactMax ∧
(p_B07_0016.ExactMax ∧
p_B07_0017.ExactMax)) ∧
(p_B07_0018.ExactMax ∧
(p_B07_0019.ExactMax ∧
p_B07_0020.ExactMax))))) :=
⟨⟨⟨⟨ok_B07_0000.exactMax 64 (by decide +kernel),
ok_B07_0001.exactMax 64 (by decide +kernel)⟩,
⟨ok_B07_0002.exactMax 32 (by decide +kernel),
⟨ok_B07_0003.exactMax 64 (by decide +kernel),
ok_B07_0004.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B07_0005.exactMax 64 (by decide +kernel),
ok_B07_0006.exactMax 64 (by decide +kernel)⟩,
⟨ok_B07_0007.exactMax 64 (by decide +kernel),
⟨ok_B07_0008.exactMax 64 (by decide +kernel),
ok_B07_0009.exactMax 64 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B07_0010.exactMax 32 (by decide +kernel),
ok_B07_0011.exactMax 64 (by decide +kernel)⟩,
⟨ok_B07_0012.exactMax 64 (by decide +kernel),
⟨ok_B07_0013.exactMax 32 (by decide +kernel),
ok_B07_0014.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B07_0015.exactMax 64 (by decide +kernel),
⟨ok_B07_0016.exactMax 64 (by decide +kernel),
ok_B07_0017.exactMax 64 (by decide +kernel)⟩⟩,
⟨ok_B07_0018.exactMax 32 (by decide +kernel),
⟨ok_B07_0019.exactMax 25 (by decide +kernel),
ok_B07_0020.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩
end LongReplay
