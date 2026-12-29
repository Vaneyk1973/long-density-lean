import ScaleMax
import ScaleLeafA16_0000
import ScaleLeafA16_0004
import ScaleLeafA16_0008
import ScaleLeafA16_0012
import ScaleLeafA16_0016
import ScaleLeafA16_0020
import ScaleLeafA16_0024
import ScaleLeafA16_0028
import ScaleLeafA16_0032
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A16 :
(((((p_A16_0000.ExactMax ∧
p_A16_0001.ExactMax) ∧
(p_A16_0002.ExactMax ∧
p_A16_0003.ExactMax)) ∧
((p_A16_0004.ExactMax ∧
p_A16_0005.ExactMax) ∧
(p_A16_0006.ExactMax ∧
(p_A16_0007.ExactMax ∧
p_A16_0008.ExactMax)))) ∧
(((p_A16_0009.ExactMax ∧
p_A16_0010.ExactMax) ∧
(p_A16_0011.ExactMax ∧
p_A16_0012.ExactMax)) ∧
((p_A16_0013.ExactMax ∧
p_A16_0014.ExactMax) ∧
(p_A16_0015.ExactMax ∧
(p_A16_0016.ExactMax ∧
p_A16_0017.ExactMax))))) ∧
((((p_A16_0018.ExactMax ∧
p_A16_0019.ExactMax) ∧
(p_A16_0020.ExactMax ∧
p_A16_0021.ExactMax)) ∧
((p_A16_0022.ExactMax ∧
p_A16_0023.ExactMax) ∧
(p_A16_0024.ExactMax ∧
(p_A16_0025.ExactMax ∧
p_A16_0026.ExactMax)))) ∧
(((p_A16_0027.ExactMax ∧
p_A16_0028.ExactMax) ∧
(p_A16_0029.ExactMax ∧
p_A16_0030.ExactMax)) ∧
((p_A16_0031.ExactMax ∧
p_A16_0032.ExactMax) ∧
(p_A16_0033.ExactMax ∧
(p_A16_0034.ExactMax ∧
p_A16_0035.ExactMax)))))) :=
⟨⟨⟨⟨⟨ok_A16_0000.exactMax 48 (by decide +kernel),
ok_A16_0001.exactMax 41 (by decide +kernel)⟩,
⟨ok_A16_0002.exactMax 41 (by decide +kernel),
ok_A16_0003.exactMax 41 (by decide +kernel)⟩⟩,
⟨⟨ok_A16_0004.exactMax 41 (by decide +kernel),
ok_A16_0005.exactMax 41 (by decide +kernel)⟩,
⟨ok_A16_0006.exactMax 41 (by decide +kernel),
⟨ok_A16_0007.exactMax 41 (by decide +kernel),
ok_A16_0008.exactMax 41 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A16_0009.exactMax 41 (by decide +kernel),
ok_A16_0010.exactMax 41 (by decide +kernel)⟩,
⟨ok_A16_0011.exactMax 41 (by decide +kernel),
ok_A16_0012.exactMax 41 (by decide +kernel)⟩⟩,
⟨⟨ok_A16_0013.exactMax 41 (by decide +kernel),
ok_A16_0014.exactMax 41 (by decide +kernel)⟩,
⟨ok_A16_0015.exactMax 41 (by decide +kernel),
⟨ok_A16_0016.exactMax 41 (by decide +kernel),
ok_A16_0017.exactMax 41 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A16_0018.exactMax 41 (by decide +kernel),
ok_A16_0019.exactMax 41 (by decide +kernel)⟩,
⟨ok_A16_0020.exactMax 41 (by decide +kernel),
ok_A16_0021.exactMax 41 (by decide +kernel)⟩⟩,
⟨⟨ok_A16_0022.exactMax 41 (by decide +kernel),
ok_A16_0023.exactMax 41 (by decide +kernel)⟩,
⟨ok_A16_0024.exactMax 41 (by decide +kernel),
⟨ok_A16_0025.exactMax 41 (by decide +kernel),
ok_A16_0026.exactMax 41 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A16_0027.exactMax 41 (by decide +kernel),
ok_A16_0028.exactMax 41 (by decide +kernel)⟩,
⟨ok_A16_0029.exactMax 41 (by decide +kernel),
ok_A16_0030.exactMax 41 (by decide +kernel)⟩⟩,
⟨⟨ok_A16_0031.exactMax 41 (by decide +kernel),
ok_A16_0032.exactMax 41 (by decide +kernel)⟩,
⟨ok_A16_0033.exactMax 41 (by decide +kernel),
⟨ok_A16_0034.exactMax 41 (by decide +kernel),
ok_A16_0035.exactMax 41 (by decide +kernel)⟩⟩⟩⟩⟩⟩
end LongReplay
