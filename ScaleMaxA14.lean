import ScaleMax
import ScaleLeafA14_0000
import ScaleLeafA14_0015
import ScaleLeafA14_0030
import ScaleLeafA14_0045
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A14 :
(((((p_A14_0000.ExactMax ∧
(p_A14_0001.ExactMax ∧
p_A14_0002.ExactMax)) ∧
((p_A14_0003.ExactMax ∧
p_A14_0004.ExactMax) ∧
(p_A14_0005.ExactMax ∧
p_A14_0006.ExactMax))) ∧
((p_A14_0007.ExactMax ∧
(p_A14_0008.ExactMax ∧
p_A14_0009.ExactMax)) ∧
((p_A14_0010.ExactMax ∧
p_A14_0011.ExactMax) ∧
(p_A14_0012.ExactMax ∧
p_A14_0013.ExactMax)))) ∧
(((p_A14_0014.ExactMax ∧
(p_A14_0015.ExactMax ∧
p_A14_0016.ExactMax)) ∧
((p_A14_0017.ExactMax ∧
p_A14_0018.ExactMax) ∧
(p_A14_0019.ExactMax ∧
p_A14_0020.ExactMax))) ∧
((p_A14_0021.ExactMax ∧
(p_A14_0022.ExactMax ∧
p_A14_0023.ExactMax)) ∧
((p_A14_0024.ExactMax ∧
p_A14_0025.ExactMax) ∧
(p_A14_0026.ExactMax ∧
p_A14_0027.ExactMax))))) ∧
((((p_A14_0028.ExactMax ∧
(p_A14_0029.ExactMax ∧
p_A14_0030.ExactMax)) ∧
((p_A14_0031.ExactMax ∧
p_A14_0032.ExactMax) ∧
(p_A14_0033.ExactMax ∧
p_A14_0034.ExactMax))) ∧
((p_A14_0035.ExactMax ∧
(p_A14_0036.ExactMax ∧
p_A14_0037.ExactMax)) ∧
((p_A14_0038.ExactMax ∧
p_A14_0039.ExactMax) ∧
(p_A14_0040.ExactMax ∧
p_A14_0041.ExactMax)))) ∧
(((p_A14_0042.ExactMax ∧
(p_A14_0043.ExactMax ∧
p_A14_0044.ExactMax)) ∧
((p_A14_0045.ExactMax ∧
p_A14_0046.ExactMax) ∧
(p_A14_0047.ExactMax ∧
p_A14_0048.ExactMax))) ∧
(((p_A14_0049.ExactMax ∧
p_A14_0050.ExactMax) ∧
(p_A14_0051.ExactMax ∧
p_A14_0052.ExactMax)) ∧
((p_A14_0053.ExactMax ∧
p_A14_0054.ExactMax) ∧
(p_A14_0055.ExactMax ∧
p_A14_0056.ExactMax)))))) :=
⟨⟨⟨⟨⟨ok_A14_0000.exactMax 32 (by decide +kernel),
⟨ok_A14_0001.exactMax 32 (by decide +kernel),
ok_A14_0002.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0003.exactMax 32 (by decide +kernel),
ok_A14_0004.exactMax 32 (by decide +kernel)⟩,
⟨ok_A14_0005.exactMax 32 (by decide +kernel),
ok_A14_0006.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A14_0007.exactMax 32 (by decide +kernel),
⟨ok_A14_0008.exactMax 32 (by decide +kernel),
ok_A14_0009.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0010.exactMax 32 (by decide +kernel),
ok_A14_0011.exactMax 32 (by decide +kernel)⟩,
⟨ok_A14_0012.exactMax 30 (by decide +kernel),
ok_A14_0013.exactMax 32 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A14_0014.exactMax 25 (by decide +kernel),
⟨ok_A14_0015.exactMax 32 (by decide +kernel),
ok_A14_0016.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0017.exactMax 32 (by decide +kernel),
ok_A14_0018.exactMax 25 (by decide +kernel)⟩,
⟨ok_A14_0019.exactMax 25 (by decide +kernel),
ok_A14_0020.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A14_0021.exactMax 25 (by decide +kernel),
⟨ok_A14_0022.exactMax 25 (by decide +kernel),
ok_A14_0023.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0024.exactMax 25 (by decide +kernel),
ok_A14_0025.exactMax 25 (by decide +kernel)⟩,
⟨ok_A14_0026.exactMax 25 (by decide +kernel),
ok_A14_0027.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A14_0028.exactMax 25 (by decide +kernel),
⟨ok_A14_0029.exactMax 25 (by decide +kernel),
ok_A14_0030.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0031.exactMax 25 (by decide +kernel),
ok_A14_0032.exactMax 25 (by decide +kernel)⟩,
⟨ok_A14_0033.exactMax 25 (by decide +kernel),
ok_A14_0034.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A14_0035.exactMax 25 (by decide +kernel),
⟨ok_A14_0036.exactMax 25 (by decide +kernel),
ok_A14_0037.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0038.exactMax 25 (by decide +kernel),
ok_A14_0039.exactMax 25 (by decide +kernel)⟩,
⟨ok_A14_0040.exactMax 25 (by decide +kernel),
ok_A14_0041.exactMax 25 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A14_0042.exactMax 25 (by decide +kernel),
⟨ok_A14_0043.exactMax 25 (by decide +kernel),
ok_A14_0044.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0045.exactMax 25 (by decide +kernel),
ok_A14_0046.exactMax 25 (by decide +kernel)⟩,
⟨ok_A14_0047.exactMax 25 (by decide +kernel),
ok_A14_0048.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A14_0049.exactMax 25 (by decide +kernel),
ok_A14_0050.exactMax 25 (by decide +kernel)⟩,
⟨ok_A14_0051.exactMax 25 (by decide +kernel),
ok_A14_0052.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0053.exactMax 25 (by decide +kernel),
ok_A14_0054.exactMax 25 (by decide +kernel)⟩,
⟨ok_A14_0055.exactMax 25 (by decide +kernel),
ok_A14_0056.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩⟩
end LongReplay
