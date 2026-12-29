import ScaleMax
import ScaleLeafA13_0000
import ScaleLeafA13_0016
import ScaleLeafA13_0032
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A13 :
(((((p_A13_0000.ExactMax ∧
p_A13_0001.ExactMax) ∧
(p_A13_0002.ExactMax ∧
p_A13_0003.ExactMax)) ∧
((p_A13_0004.ExactMax ∧
p_A13_0005.ExactMax) ∧
(p_A13_0006.ExactMax ∧
p_A13_0007.ExactMax))) ∧
(((p_A13_0008.ExactMax ∧
p_A13_0009.ExactMax) ∧
(p_A13_0010.ExactMax ∧
p_A13_0011.ExactMax)) ∧
((p_A13_0012.ExactMax ∧
p_A13_0013.ExactMax) ∧
(p_A13_0014.ExactMax ∧
(p_A13_0015.ExactMax ∧
p_A13_0016.ExactMax))))) ∧
((((p_A13_0017.ExactMax ∧
p_A13_0018.ExactMax) ∧
(p_A13_0019.ExactMax ∧
p_A13_0020.ExactMax)) ∧
((p_A13_0021.ExactMax ∧
p_A13_0022.ExactMax) ∧
(p_A13_0023.ExactMax ∧
p_A13_0024.ExactMax))) ∧
(((p_A13_0025.ExactMax ∧
p_A13_0026.ExactMax) ∧
(p_A13_0027.ExactMax ∧
p_A13_0028.ExactMax)) ∧
((p_A13_0029.ExactMax ∧
p_A13_0030.ExactMax) ∧
(p_A13_0031.ExactMax ∧
(p_A13_0032.ExactMax ∧
p_A13_0033.ExactMax)))))) :=
⟨⟨⟨⟨⟨ok_A13_0000.exactMax 32 (by decide +kernel),
ok_A13_0001.exactMax 32 (by decide +kernel)⟩,
⟨ok_A13_0002.exactMax 32 (by decide +kernel),
ok_A13_0003.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_A13_0004.exactMax 32 (by decide +kernel),
ok_A13_0005.exactMax 32 (by decide +kernel)⟩,
⟨ok_A13_0006.exactMax 32 (by decide +kernel),
ok_A13_0007.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A13_0008.exactMax 32 (by decide +kernel),
ok_A13_0009.exactMax 32 (by decide +kernel)⟩,
⟨ok_A13_0010.exactMax 32 (by decide +kernel),
ok_A13_0011.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_A13_0012.exactMax 32 (by decide +kernel),
ok_A13_0013.exactMax 32 (by decide +kernel)⟩,
⟨ok_A13_0014.exactMax 32 (by decide +kernel),
⟨ok_A13_0015.exactMax 25 (by decide +kernel),
ok_A13_0016.exactMax 32 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A13_0017.exactMax 25 (by decide +kernel),
ok_A13_0018.exactMax 25 (by decide +kernel)⟩,
⟨ok_A13_0019.exactMax 25 (by decide +kernel),
ok_A13_0020.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A13_0021.exactMax 25 (by decide +kernel),
ok_A13_0022.exactMax 25 (by decide +kernel)⟩,
⟨ok_A13_0023.exactMax 25 (by decide +kernel),
ok_A13_0024.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A13_0025.exactMax 25 (by decide +kernel),
ok_A13_0026.exactMax 25 (by decide +kernel)⟩,
⟨ok_A13_0027.exactMax 25 (by decide +kernel),
ok_A13_0028.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A13_0029.exactMax 25 (by decide +kernel),
ok_A13_0030.exactMax 25 (by decide +kernel)⟩,
⟨ok_A13_0031.exactMax 25 (by decide +kernel),
⟨ok_A13_0032.exactMax 25 (by decide +kernel),
ok_A13_0033.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩⟩
end LongReplay
