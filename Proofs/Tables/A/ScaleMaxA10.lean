import ScaleMax
import ScaleLeafA10_0000
import ScaleLeafA10_0018
import ScaleLeafA10_0036
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A10 :
(((((p_A10_0000.ExactMax ∧
p_A10_0001.ExactMax) ∧
(p_A10_0002.ExactMax ∧
p_A10_0003.ExactMax)) ∧
((p_A10_0004.ExactMax ∧
p_A10_0005.ExactMax) ∧
(p_A10_0006.ExactMax ∧
(p_A10_0007.ExactMax ∧
p_A10_0008.ExactMax)))) ∧
(((p_A10_0009.ExactMax ∧
p_A10_0010.ExactMax) ∧
(p_A10_0011.ExactMax ∧
(p_A10_0012.ExactMax ∧
p_A10_0013.ExactMax))) ∧
((p_A10_0014.ExactMax ∧
p_A10_0015.ExactMax) ∧
(p_A10_0016.ExactMax ∧
(p_A10_0017.ExactMax ∧
p_A10_0018.ExactMax))))) ∧
((((p_A10_0019.ExactMax ∧
p_A10_0020.ExactMax) ∧
(p_A10_0021.ExactMax ∧
(p_A10_0022.ExactMax ∧
p_A10_0023.ExactMax))) ∧
((p_A10_0024.ExactMax ∧
p_A10_0025.ExactMax) ∧
(p_A10_0026.ExactMax ∧
(p_A10_0027.ExactMax ∧
p_A10_0028.ExactMax)))) ∧
(((p_A10_0029.ExactMax ∧
p_A10_0030.ExactMax) ∧
(p_A10_0031.ExactMax ∧
(p_A10_0032.ExactMax ∧
p_A10_0033.ExactMax))) ∧
((p_A10_0034.ExactMax ∧
p_A10_0035.ExactMax) ∧
(p_A10_0036.ExactMax ∧
(p_A10_0037.ExactMax ∧
p_A10_0038.ExactMax)))))) :=
⟨⟨⟨⟨⟨ok_A10_0000.exactMax 32 (by decide +kernel),
ok_A10_0001.exactMax 32 (by decide +kernel)⟩,
⟨ok_A10_0002.exactMax 32 (by decide +kernel),
ok_A10_0003.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_A10_0004.exactMax 32 (by decide +kernel),
ok_A10_0005.exactMax 32 (by decide +kernel)⟩,
⟨ok_A10_0006.exactMax 32 (by decide +kernel),
⟨ok_A10_0007.exactMax 32 (by decide +kernel),
ok_A10_0008.exactMax 25 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A10_0009.exactMax 32 (by decide +kernel),
ok_A10_0010.exactMax 25 (by decide +kernel)⟩,
⟨ok_A10_0011.exactMax 25 (by decide +kernel),
⟨ok_A10_0012.exactMax 25 (by decide +kernel),
ok_A10_0013.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A10_0014.exactMax 25 (by decide +kernel),
ok_A10_0015.exactMax 25 (by decide +kernel)⟩,
⟨ok_A10_0016.exactMax 25 (by decide +kernel),
⟨ok_A10_0017.exactMax 25 (by decide +kernel),
ok_A10_0018.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A10_0019.exactMax 25 (by decide +kernel),
ok_A10_0020.exactMax 25 (by decide +kernel)⟩,
⟨ok_A10_0021.exactMax 25 (by decide +kernel),
⟨ok_A10_0022.exactMax 25 (by decide +kernel),
ok_A10_0023.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A10_0024.exactMax 25 (by decide +kernel),
ok_A10_0025.exactMax 32 (by decide +kernel)⟩,
⟨ok_A10_0026.exactMax 25 (by decide +kernel),
⟨ok_A10_0027.exactMax 25 (by decide +kernel),
ok_A10_0028.exactMax 25 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A10_0029.exactMax 25 (by decide +kernel),
ok_A10_0030.exactMax 25 (by decide +kernel)⟩,
⟨ok_A10_0031.exactMax 25 (by decide +kernel),
⟨ok_A10_0032.exactMax 25 (by decide +kernel),
ok_A10_0033.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A10_0034.exactMax 25 (by decide +kernel),
ok_A10_0035.exactMax 25 (by decide +kernel)⟩,
⟨ok_A10_0036.exactMax 25 (by decide +kernel),
⟨ok_A10_0037.exactMax 25 (by decide +kernel),
ok_A10_0038.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩⟩
end LongReplay
