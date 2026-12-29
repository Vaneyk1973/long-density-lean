import ScaleMax
import ScaleLeafA09_0000
import ScaleLeafA09_0019
import ScaleLeafA09_0038
import ScaleLeafA09_0057
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A09 :
((((((p_A09_0000.ExactMax ∧
p_A09_0001.ExactMax) ∧
(p_A09_0002.ExactMax ∧
p_A09_0003.ExactMax)) ∧
((p_A09_0004.ExactMax ∧
p_A09_0005.ExactMax) ∧
(p_A09_0006.ExactMax ∧
p_A09_0007.ExactMax))) ∧
(((p_A09_0008.ExactMax ∧
p_A09_0009.ExactMax) ∧
(p_A09_0010.ExactMax ∧
p_A09_0011.ExactMax)) ∧
((p_A09_0012.ExactMax ∧
p_A09_0013.ExactMax) ∧
(p_A09_0014.ExactMax ∧
(p_A09_0015.ExactMax ∧
p_A09_0016.ExactMax))))) ∧
((((p_A09_0017.ExactMax ∧
p_A09_0018.ExactMax) ∧
(p_A09_0019.ExactMax ∧
p_A09_0020.ExactMax)) ∧
((p_A09_0021.ExactMax ∧
p_A09_0022.ExactMax) ∧
(p_A09_0023.ExactMax ∧
p_A09_0024.ExactMax))) ∧
(((p_A09_0025.ExactMax ∧
p_A09_0026.ExactMax) ∧
(p_A09_0027.ExactMax ∧
p_A09_0028.ExactMax)) ∧
((p_A09_0029.ExactMax ∧
p_A09_0030.ExactMax) ∧
(p_A09_0031.ExactMax ∧
(p_A09_0032.ExactMax ∧
p_A09_0033.ExactMax)))))) ∧
(((((p_A09_0034.ExactMax ∧
p_A09_0035.ExactMax) ∧
(p_A09_0036.ExactMax ∧
p_A09_0037.ExactMax)) ∧
((p_A09_0038.ExactMax ∧
p_A09_0039.ExactMax) ∧
(p_A09_0040.ExactMax ∧
p_A09_0041.ExactMax))) ∧
(((p_A09_0042.ExactMax ∧
p_A09_0043.ExactMax) ∧
(p_A09_0044.ExactMax ∧
p_A09_0045.ExactMax)) ∧
((p_A09_0046.ExactMax ∧
p_A09_0047.ExactMax) ∧
(p_A09_0048.ExactMax ∧
(p_A09_0049.ExactMax ∧
p_A09_0050.ExactMax))))) ∧
((((p_A09_0051.ExactMax ∧
p_A09_0052.ExactMax) ∧
(p_A09_0053.ExactMax ∧
p_A09_0054.ExactMax)) ∧
((p_A09_0055.ExactMax ∧
p_A09_0056.ExactMax) ∧
(p_A09_0057.ExactMax ∧
p_A09_0058.ExactMax))) ∧
(((p_A09_0059.ExactMax ∧
p_A09_0060.ExactMax) ∧
(p_A09_0061.ExactMax ∧
p_A09_0062.ExactMax)) ∧
((p_A09_0063.ExactMax ∧
p_A09_0064.ExactMax) ∧
(p_A09_0065.ExactMax ∧
(p_A09_0066.ExactMax ∧
p_A09_0067.ExactMax))))))) :=
⟨⟨⟨⟨⟨⟨ok_A09_0000.exactMax 32 (by decide +kernel),
ok_A09_0001.exactMax 32 (by decide +kernel)⟩,
⟨ok_A09_0002.exactMax 32 (by decide +kernel),
ok_A09_0003.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_A09_0004.exactMax 25 (by decide +kernel),
ok_A09_0005.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0006.exactMax 25 (by decide +kernel),
ok_A09_0007.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A09_0008.exactMax 25 (by decide +kernel),
ok_A09_0009.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0010.exactMax 25 (by decide +kernel),
ok_A09_0011.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A09_0012.exactMax 32 (by decide +kernel),
ok_A09_0013.exactMax 32 (by decide +kernel)⟩,
⟨ok_A09_0014.exactMax 32 (by decide +kernel),
⟨ok_A09_0015.exactMax 25 (by decide +kernel),
ok_A09_0016.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A09_0017.exactMax 25 (by decide +kernel),
ok_A09_0018.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0019.exactMax 28 (by decide +kernel),
ok_A09_0020.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A09_0021.exactMax 25 (by decide +kernel),
ok_A09_0022.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0023.exactMax 25 (by decide +kernel),
ok_A09_0024.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A09_0025.exactMax 25 (by decide +kernel),
ok_A09_0026.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0027.exactMax 25 (by decide +kernel),
ok_A09_0028.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A09_0029.exactMax 25 (by decide +kernel),
ok_A09_0030.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0031.exactMax 25 (by decide +kernel),
⟨ok_A09_0032.exactMax 25 (by decide +kernel),
ok_A09_0033.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_A09_0034.exactMax 25 (by decide +kernel),
ok_A09_0035.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0036.exactMax 25 (by decide +kernel),
ok_A09_0037.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A09_0038.exactMax 25 (by decide +kernel),
ok_A09_0039.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0040.exactMax 25 (by decide +kernel),
ok_A09_0041.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A09_0042.exactMax 25 (by decide +kernel),
ok_A09_0043.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0044.exactMax 25 (by decide +kernel),
ok_A09_0045.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A09_0046.exactMax 25 (by decide +kernel),
ok_A09_0047.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0048.exactMax 25 (by decide +kernel),
⟨ok_A09_0049.exactMax 25 (by decide +kernel),
ok_A09_0050.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A09_0051.exactMax 25 (by decide +kernel),
ok_A09_0052.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0053.exactMax 25 (by decide +kernel),
ok_A09_0054.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A09_0055.exactMax 25 (by decide +kernel),
ok_A09_0056.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0057.exactMax 25 (by decide +kernel),
ok_A09_0058.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A09_0059.exactMax 25 (by decide +kernel),
ok_A09_0060.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0061.exactMax 25 (by decide +kernel),
ok_A09_0062.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A09_0063.exactMax 25 (by decide +kernel),
ok_A09_0064.exactMax 25 (by decide +kernel)⟩,
⟨ok_A09_0065.exactMax 25 (by decide +kernel),
⟨ok_A09_0066.exactMax 25 (by decide +kernel),
ok_A09_0067.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
