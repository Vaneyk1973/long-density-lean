import ScaleMax
import ScaleLeafA12_0000
import ScaleLeafA12_0016
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A12 :
((((p_A12_0000.ExactMax ∧
p_A12_0001.ExactMax) ∧
(p_A12_0002.ExactMax ∧
(p_A12_0003.ExactMax ∧
p_A12_0004.ExactMax))) ∧
((p_A12_0005.ExactMax ∧
p_A12_0006.ExactMax) ∧
(p_A12_0007.ExactMax ∧
(p_A12_0008.ExactMax ∧
p_A12_0009.ExactMax)))) ∧
(((p_A12_0010.ExactMax ∧
p_A12_0011.ExactMax) ∧
(p_A12_0012.ExactMax ∧
(p_A12_0013.ExactMax ∧
p_A12_0014.ExactMax))) ∧
((p_A12_0015.ExactMax ∧
(p_A12_0016.ExactMax ∧
p_A12_0017.ExactMax)) ∧
(p_A12_0018.ExactMax ∧
(p_A12_0019.ExactMax ∧
p_A12_0020.ExactMax))))) :=
⟨⟨⟨⟨ok_A12_0000.exactMax 32 (by decide +kernel),
ok_A12_0001.exactMax 32 (by decide +kernel)⟩,
⟨ok_A12_0002.exactMax 32 (by decide +kernel),
⟨ok_A12_0003.exactMax 32 (by decide +kernel),
ok_A12_0004.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A12_0005.exactMax 32 (by decide +kernel),
ok_A12_0006.exactMax 32 (by decide +kernel)⟩,
⟨ok_A12_0007.exactMax 32 (by decide +kernel),
⟨ok_A12_0008.exactMax 32 (by decide +kernel),
ok_A12_0009.exactMax 32 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A12_0010.exactMax 25 (by decide +kernel),
ok_A12_0011.exactMax 32 (by decide +kernel)⟩,
⟨ok_A12_0012.exactMax 25 (by decide +kernel),
⟨ok_A12_0013.exactMax 25 (by decide +kernel),
ok_A12_0014.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A12_0015.exactMax 25 (by decide +kernel),
⟨ok_A12_0016.exactMax 25 (by decide +kernel),
ok_A12_0017.exactMax 25 (by decide +kernel)⟩⟩,
⟨ok_A12_0018.exactMax 25 (by decide +kernel),
⟨ok_A12_0019.exactMax 25 (by decide +kernel),
ok_A12_0020.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩
end LongReplay
