import ScaleMax
import ScaleLeafA15_0000
import ScaleLeafA15_0015
import ScaleLeafA15_0030
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A15 :
(((((p_A15_0000.ExactMax ∧
p_A15_0001.ExactMax) ∧
(p_A15_0002.ExactMax ∧
p_A15_0003.ExactMax)) ∧
((p_A15_0004.ExactMax ∧
p_A15_0005.ExactMax) ∧
(p_A15_0006.ExactMax ∧
p_A15_0007.ExactMax))) ∧
(((p_A15_0008.ExactMax ∧
p_A15_0009.ExactMax) ∧
(p_A15_0010.ExactMax ∧
p_A15_0011.ExactMax)) ∧
((p_A15_0012.ExactMax ∧
p_A15_0013.ExactMax) ∧
(p_A15_0014.ExactMax ∧
p_A15_0015.ExactMax)))) ∧
((((p_A15_0016.ExactMax ∧
p_A15_0017.ExactMax) ∧
(p_A15_0018.ExactMax ∧
p_A15_0019.ExactMax)) ∧
((p_A15_0020.ExactMax ∧
p_A15_0021.ExactMax) ∧
(p_A15_0022.ExactMax ∧
p_A15_0023.ExactMax))) ∧
(((p_A15_0024.ExactMax ∧
p_A15_0025.ExactMax) ∧
(p_A15_0026.ExactMax ∧
p_A15_0027.ExactMax)) ∧
((p_A15_0028.ExactMax ∧
p_A15_0029.ExactMax) ∧
(p_A15_0030.ExactMax ∧
(p_A15_0031.ExactMax ∧
p_A15_0032.ExactMax)))))) :=
⟨⟨⟨⟨⟨ok_A15_0000.exactMax 32 (by decide +kernel),
ok_A15_0001.exactMax 32 (by decide +kernel)⟩,
⟨ok_A15_0002.exactMax 32 (by decide +kernel),
ok_A15_0003.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_A15_0004.exactMax 32 (by decide +kernel),
ok_A15_0005.exactMax 32 (by decide +kernel)⟩,
⟨ok_A15_0006.exactMax 32 (by decide +kernel),
ok_A15_0007.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A15_0008.exactMax 32 (by decide +kernel),
ok_A15_0009.exactMax 32 (by decide +kernel)⟩,
⟨ok_A15_0010.exactMax 25 (by decide +kernel),
ok_A15_0011.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A15_0012.exactMax 25 (by decide +kernel),
ok_A15_0013.exactMax 32 (by decide +kernel)⟩,
⟨ok_A15_0014.exactMax 25 (by decide +kernel),
ok_A15_0015.exactMax 28 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A15_0016.exactMax 25 (by decide +kernel),
ok_A15_0017.exactMax 32 (by decide +kernel)⟩,
⟨ok_A15_0018.exactMax 25 (by decide +kernel),
ok_A15_0019.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A15_0020.exactMax 25 (by decide +kernel),
ok_A15_0021.exactMax 25 (by decide +kernel)⟩,
⟨ok_A15_0022.exactMax 25 (by decide +kernel),
ok_A15_0023.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A15_0024.exactMax 25 (by decide +kernel),
ok_A15_0025.exactMax 25 (by decide +kernel)⟩,
⟨ok_A15_0026.exactMax 25 (by decide +kernel),
ok_A15_0027.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A15_0028.exactMax 25 (by decide +kernel),
ok_A15_0029.exactMax 25 (by decide +kernel)⟩,
⟨ok_A15_0030.exactMax 25 (by decide +kernel),
⟨ok_A15_0031.exactMax 25 (by decide +kernel),
ok_A15_0032.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩⟩
end LongReplay
