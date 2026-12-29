import ScaleMax
import ScaleLeafB08_0000
import ScaleLeafB08_0019
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B08 :
((((p_B08_0000.ExactMax ∧
p_B08_0001.ExactMax) ∧
(p_B08_0002.ExactMax ∧
(p_B08_0003.ExactMax ∧
p_B08_0004.ExactMax))) ∧
((p_B08_0005.ExactMax ∧
p_B08_0006.ExactMax) ∧
(p_B08_0007.ExactMax ∧
(p_B08_0008.ExactMax ∧
p_B08_0009.ExactMax)))) ∧
(((p_B08_0010.ExactMax ∧
p_B08_0011.ExactMax) ∧
(p_B08_0012.ExactMax ∧
(p_B08_0013.ExactMax ∧
p_B08_0014.ExactMax))) ∧
((p_B08_0015.ExactMax ∧
(p_B08_0016.ExactMax ∧
p_B08_0017.ExactMax)) ∧
(p_B08_0018.ExactMax ∧
(p_B08_0019.ExactMax ∧
p_B08_0020.ExactMax))))) :=
⟨⟨⟨⟨ok_B08_0000.exactMax 64 (by decide +kernel),
ok_B08_0001.exactMax 64 (by decide +kernel)⟩,
⟨ok_B08_0002.exactMax 64 (by decide +kernel),
⟨ok_B08_0003.exactMax 64 (by decide +kernel),
ok_B08_0004.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B08_0005.exactMax 64 (by decide +kernel),
ok_B08_0006.exactMax 64 (by decide +kernel)⟩,
⟨ok_B08_0007.exactMax 64 (by decide +kernel),
⟨ok_B08_0008.exactMax 33 (by decide +kernel),
ok_B08_0009.exactMax 64 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B08_0010.exactMax 64 (by decide +kernel),
ok_B08_0011.exactMax 64 (by decide +kernel)⟩,
⟨ok_B08_0012.exactMax 64 (by decide +kernel),
⟨ok_B08_0013.exactMax 64 (by decide +kernel),
ok_B08_0014.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B08_0015.exactMax 64 (by decide +kernel),
⟨ok_B08_0016.exactMax 64 (by decide +kernel),
ok_B08_0017.exactMax 33 (by decide +kernel)⟩⟩,
⟨ok_B08_0018.exactMax 33 (by decide +kernel),
⟨ok_B08_0019.exactMax 33 (by decide +kernel),
ok_B08_0020.exactMax 33 (by decide +kernel)⟩⟩⟩⟩⟩
end LongReplay
