import ScaleMax
import ScaleLeafA11_0000
import ScaleLeafA11_0017
import ScaleLeafA11_0034
import ScaleLeafA11_0051
import ScaleLeafA11_0068
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A11 :
((((((p_A11_0000.ExactMax ∧
p_A11_0001.ExactMax) ∧
(p_A11_0002.ExactMax ∧
p_A11_0003.ExactMax)) ∧
((p_A11_0004.ExactMax ∧
p_A11_0005.ExactMax) ∧
(p_A11_0006.ExactMax ∧
(p_A11_0007.ExactMax ∧
p_A11_0008.ExactMax)))) ∧
(((p_A11_0009.ExactMax ∧
p_A11_0010.ExactMax) ∧
(p_A11_0011.ExactMax ∧
p_A11_0012.ExactMax)) ∧
((p_A11_0013.ExactMax ∧
p_A11_0014.ExactMax) ∧
(p_A11_0015.ExactMax ∧
(p_A11_0016.ExactMax ∧
p_A11_0017.ExactMax))))) ∧
((((p_A11_0018.ExactMax ∧
p_A11_0019.ExactMax) ∧
(p_A11_0020.ExactMax ∧
p_A11_0021.ExactMax)) ∧
((p_A11_0022.ExactMax ∧
p_A11_0023.ExactMax) ∧
(p_A11_0024.ExactMax ∧
(p_A11_0025.ExactMax ∧
p_A11_0026.ExactMax)))) ∧
(((p_A11_0027.ExactMax ∧
p_A11_0028.ExactMax) ∧
(p_A11_0029.ExactMax ∧
p_A11_0030.ExactMax)) ∧
((p_A11_0031.ExactMax ∧
p_A11_0032.ExactMax) ∧
(p_A11_0033.ExactMax ∧
(p_A11_0034.ExactMax ∧
p_A11_0035.ExactMax)))))) ∧
(((((p_A11_0036.ExactMax ∧
p_A11_0037.ExactMax) ∧
(p_A11_0038.ExactMax ∧
p_A11_0039.ExactMax)) ∧
((p_A11_0040.ExactMax ∧
p_A11_0041.ExactMax) ∧
(p_A11_0042.ExactMax ∧
(p_A11_0043.ExactMax ∧
p_A11_0044.ExactMax)))) ∧
(((p_A11_0045.ExactMax ∧
p_A11_0046.ExactMax) ∧
(p_A11_0047.ExactMax ∧
p_A11_0048.ExactMax)) ∧
((p_A11_0049.ExactMax ∧
p_A11_0050.ExactMax) ∧
(p_A11_0051.ExactMax ∧
(p_A11_0052.ExactMax ∧
p_A11_0053.ExactMax))))) ∧
((((p_A11_0054.ExactMax ∧
p_A11_0055.ExactMax) ∧
(p_A11_0056.ExactMax ∧
p_A11_0057.ExactMax)) ∧
((p_A11_0058.ExactMax ∧
p_A11_0059.ExactMax) ∧
(p_A11_0060.ExactMax ∧
(p_A11_0061.ExactMax ∧
p_A11_0062.ExactMax)))) ∧
(((p_A11_0063.ExactMax ∧
p_A11_0064.ExactMax) ∧
(p_A11_0065.ExactMax ∧
p_A11_0066.ExactMax)) ∧
((p_A11_0067.ExactMax ∧
p_A11_0068.ExactMax) ∧
(p_A11_0069.ExactMax ∧
(p_A11_0070.ExactMax ∧
p_A11_0071.ExactMax))))))) :=
⟨⟨⟨⟨⟨⟨ok_A11_0000.exactMax 32 (by decide +kernel),
ok_A11_0001.exactMax 30 (by decide +kernel)⟩,
⟨ok_A11_0002.exactMax 32 (by decide +kernel),
ok_A11_0003.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_A11_0004.exactMax 32 (by decide +kernel),
ok_A11_0005.exactMax 32 (by decide +kernel)⟩,
⟨ok_A11_0006.exactMax 32 (by decide +kernel),
⟨ok_A11_0007.exactMax 32 (by decide +kernel),
ok_A11_0008.exactMax 32 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A11_0009.exactMax 32 (by decide +kernel),
ok_A11_0010.exactMax 32 (by decide +kernel)⟩,
⟨ok_A11_0011.exactMax 32 (by decide +kernel),
ok_A11_0012.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_A11_0013.exactMax 25 (by decide +kernel),
ok_A11_0014.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0015.exactMax 25 (by decide +kernel),
⟨ok_A11_0016.exactMax 25 (by decide +kernel),
ok_A11_0017.exactMax 32 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A11_0018.exactMax 25 (by decide +kernel),
ok_A11_0019.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0020.exactMax 25 (by decide +kernel),
ok_A11_0021.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A11_0022.exactMax 32 (by decide +kernel),
ok_A11_0023.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0024.exactMax 32 (by decide +kernel),
⟨ok_A11_0025.exactMax 25 (by decide +kernel),
ok_A11_0026.exactMax 25 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A11_0027.exactMax 25 (by decide +kernel),
ok_A11_0028.exactMax 32 (by decide +kernel)⟩,
⟨ok_A11_0029.exactMax 25 (by decide +kernel),
ok_A11_0030.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A11_0031.exactMax 32 (by decide +kernel),
ok_A11_0032.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0033.exactMax 25 (by decide +kernel),
⟨ok_A11_0034.exactMax 25 (by decide +kernel),
ok_A11_0035.exactMax 32 (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_A11_0036.exactMax 25 (by decide +kernel),
ok_A11_0037.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0038.exactMax 25 (by decide +kernel),
ok_A11_0039.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_A11_0040.exactMax 25 (by decide +kernel),
ok_A11_0041.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0042.exactMax 25 (by decide +kernel),
⟨ok_A11_0043.exactMax 25 (by decide +kernel),
ok_A11_0044.exactMax 25 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A11_0045.exactMax 25 (by decide +kernel),
ok_A11_0046.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0047.exactMax 25 (by decide +kernel),
ok_A11_0048.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A11_0049.exactMax 25 (by decide +kernel),
ok_A11_0050.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0051.exactMax 25 (by decide +kernel),
⟨ok_A11_0052.exactMax 25 (by decide +kernel),
ok_A11_0053.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A11_0054.exactMax 25 (by decide +kernel),
ok_A11_0055.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0056.exactMax 25 (by decide +kernel),
ok_A11_0057.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A11_0058.exactMax 25 (by decide +kernel),
ok_A11_0059.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0060.exactMax 25 (by decide +kernel),
⟨ok_A11_0061.exactMax 25 (by decide +kernel),
ok_A11_0062.exactMax 25 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A11_0063.exactMax 25 (by decide +kernel),
ok_A11_0064.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0065.exactMax 25 (by decide +kernel),
ok_A11_0066.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A11_0067.exactMax 25 (by decide +kernel),
ok_A11_0068.exactMax 25 (by decide +kernel)⟩,
⟨ok_A11_0069.exactMax 25 (by decide +kernel),
⟨ok_A11_0070.exactMax 25 (by decide +kernel),
ok_A11_0071.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
