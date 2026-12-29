import ScaleMax
import ScaleLeafA06_0000
import ScaleLeafA06_0006
import ScaleLeafA06_0012
import ScaleLeafA06_0018
import ScaleLeafA06_0024
import ScaleLeafA06_0030
import ScaleLeafA06_0036
import ScaleLeafA06_0042
import ScaleLeafA06_0048
import ScaleLeafA06_0054
import ScaleLeafA06_0060
import ScaleLeafA06_0066
import ScaleLeafA06_0072
import ScaleLeafA06_0078
import ScaleLeafA06_0084
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A06 :
((((((p_A06_0000.ExactMax ∧
p_A06_0001.ExactMax) ∧
(p_A06_0002.ExactMax ∧
(p_A06_0003.ExactMax ∧
p_A06_0004.ExactMax))) ∧
((p_A06_0005.ExactMax ∧
p_A06_0006.ExactMax) ∧
(p_A06_0007.ExactMax ∧
(p_A06_0008.ExactMax ∧
p_A06_0009.ExactMax)))) ∧
(((p_A06_0010.ExactMax ∧
p_A06_0011.ExactMax) ∧
(p_A06_0012.ExactMax ∧
(p_A06_0013.ExactMax ∧
p_A06_0014.ExactMax))) ∧
((p_A06_0015.ExactMax ∧
(p_A06_0016.ExactMax ∧
p_A06_0017.ExactMax)) ∧
(p_A06_0018.ExactMax ∧
(p_A06_0019.ExactMax ∧
p_A06_0020.ExactMax))))) ∧
((((p_A06_0021.ExactMax ∧
p_A06_0022.ExactMax) ∧
(p_A06_0023.ExactMax ∧
(p_A06_0024.ExactMax ∧
p_A06_0025.ExactMax))) ∧
((p_A06_0026.ExactMax ∧
(p_A06_0027.ExactMax ∧
p_A06_0028.ExactMax)) ∧
(p_A06_0029.ExactMax ∧
(p_A06_0030.ExactMax ∧
p_A06_0031.ExactMax)))) ∧
(((p_A06_0032.ExactMax ∧
p_A06_0033.ExactMax) ∧
(p_A06_0034.ExactMax ∧
(p_A06_0035.ExactMax ∧
p_A06_0036.ExactMax))) ∧
((p_A06_0037.ExactMax ∧
(p_A06_0038.ExactMax ∧
p_A06_0039.ExactMax)) ∧
(p_A06_0040.ExactMax ∧
(p_A06_0041.ExactMax ∧
p_A06_0042.ExactMax)))))) ∧
(((((p_A06_0043.ExactMax ∧
p_A06_0044.ExactMax) ∧
(p_A06_0045.ExactMax ∧
(p_A06_0046.ExactMax ∧
p_A06_0047.ExactMax))) ∧
((p_A06_0048.ExactMax ∧
(p_A06_0049.ExactMax ∧
p_A06_0050.ExactMax)) ∧
(p_A06_0051.ExactMax ∧
(p_A06_0052.ExactMax ∧
p_A06_0053.ExactMax)))) ∧
(((p_A06_0054.ExactMax ∧
p_A06_0055.ExactMax) ∧
(p_A06_0056.ExactMax ∧
(p_A06_0057.ExactMax ∧
p_A06_0058.ExactMax))) ∧
((p_A06_0059.ExactMax ∧
(p_A06_0060.ExactMax ∧
p_A06_0061.ExactMax)) ∧
(p_A06_0062.ExactMax ∧
(p_A06_0063.ExactMax ∧
p_A06_0064.ExactMax))))) ∧
((((p_A06_0065.ExactMax ∧
p_A06_0066.ExactMax) ∧
(p_A06_0067.ExactMax ∧
(p_A06_0068.ExactMax ∧
p_A06_0069.ExactMax))) ∧
((p_A06_0070.ExactMax ∧
(p_A06_0071.ExactMax ∧
p_A06_0072.ExactMax)) ∧
(p_A06_0073.ExactMax ∧
(p_A06_0074.ExactMax ∧
p_A06_0075.ExactMax)))) ∧
(((p_A06_0076.ExactMax ∧
p_A06_0077.ExactMax) ∧
(p_A06_0078.ExactMax ∧
(p_A06_0079.ExactMax ∧
p_A06_0080.ExactMax))) ∧
((p_A06_0081.ExactMax ∧
(p_A06_0082.ExactMax ∧
p_A06_0083.ExactMax)) ∧
(p_A06_0084.ExactMax ∧
(p_A06_0085.ExactMax ∧
p_A06_0086.ExactMax))))))) :=
⟨⟨⟨⟨⟨⟨ok_A06_0000.exactMax 41 (by decide +kernel),
ok_A06_0001.exactMax 41 (by decide +kernel)⟩,
⟨ok_A06_0002.exactMax 41 (by decide +kernel),
⟨ok_A06_0003.exactMax 41 (by decide +kernel),
ok_A06_0004.exactMax 41 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0005.exactMax 41 (by decide +kernel),
ok_A06_0006.exactMax 41 (by decide +kernel)⟩,
⟨ok_A06_0007.exactMax 41 (by decide +kernel),
⟨ok_A06_0008.exactMax 41 (by decide +kernel),
ok_A06_0009.exactMax 41 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A06_0010.exactMax 41 (by decide +kernel),
ok_A06_0011.exactMax 41 (by decide +kernel)⟩,
⟨ok_A06_0012.exactMax 41 (by decide +kernel),
⟨ok_A06_0013.exactMax 41 (by decide +kernel),
ok_A06_0014.exactMax 41 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0015.exactMax 41 (by decide +kernel),
⟨ok_A06_0016.exactMax 41 (by decide +kernel),
ok_A06_0017.exactMax 41 (by decide +kernel)⟩⟩,
⟨ok_A06_0018.exactMax 41 (by decide +kernel),
⟨ok_A06_0019.exactMax 41 (by decide +kernel),
ok_A06_0020.exactMax 41 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A06_0021.exactMax 41 (by decide +kernel),
ok_A06_0022.exactMax 41 (by decide +kernel)⟩,
⟨ok_A06_0023.exactMax 41 (by decide +kernel),
⟨ok_A06_0024.exactMax 41 (by decide +kernel),
ok_A06_0025.exactMax 41 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0026.exactMax 41 (by decide +kernel),
⟨ok_A06_0027.exactMax 41 (by decide +kernel),
ok_A06_0028.exactMax 41 (by decide +kernel)⟩⟩,
⟨ok_A06_0029.exactMax 41 (by decide +kernel),
⟨ok_A06_0030.exactMax 41 (by decide +kernel),
ok_A06_0031.exactMax 41 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A06_0032.exactMax 41 (by decide +kernel),
ok_A06_0033.exactMax 41 (by decide +kernel)⟩,
⟨ok_A06_0034.exactMax 41 (by decide +kernel),
⟨ok_A06_0035.exactMax 41 (by decide +kernel),
ok_A06_0036.exactMax 41 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0037.exactMax 41 (by decide +kernel),
⟨ok_A06_0038.exactMax 41 (by decide +kernel),
ok_A06_0039.exactMax 41 (by decide +kernel)⟩⟩,
⟨ok_A06_0040.exactMax 41 (by decide +kernel),
⟨ok_A06_0041.exactMax 41 (by decide +kernel),
ok_A06_0042.exactMax 41 (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_A06_0043.exactMax 41 (by decide +kernel),
ok_A06_0044.exactMax 41 (by decide +kernel)⟩,
⟨ok_A06_0045.exactMax 41 (by decide +kernel),
⟨ok_A06_0046.exactMax 41 (by decide +kernel),
ok_A06_0047.exactMax 41 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0048.exactMax 41 (by decide +kernel),
⟨ok_A06_0049.exactMax 41 (by decide +kernel),
ok_A06_0050.exactMax 41 (by decide +kernel)⟩⟩,
⟨ok_A06_0051.exactMax 41 (by decide +kernel),
⟨ok_A06_0052.exactMax 41 (by decide +kernel),
ok_A06_0053.exactMax 41 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A06_0054.exactMax 41 (by decide +kernel),
ok_A06_0055.exactMax 41 (by decide +kernel)⟩,
⟨ok_A06_0056.exactMax 41 (by decide +kernel),
⟨ok_A06_0057.exactMax 41 (by decide +kernel),
ok_A06_0058.exactMax 41 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0059.exactMax 41 (by decide +kernel),
⟨ok_A06_0060.exactMax 41 (by decide +kernel),
ok_A06_0061.exactMax 41 (by decide +kernel)⟩⟩,
⟨ok_A06_0062.exactMax 41 (by decide +kernel),
⟨ok_A06_0063.exactMax 41 (by decide +kernel),
ok_A06_0064.exactMax 41 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A06_0065.exactMax 41 (by decide +kernel),
ok_A06_0066.exactMax 41 (by decide +kernel)⟩,
⟨ok_A06_0067.exactMax 41 (by decide +kernel),
⟨ok_A06_0068.exactMax 41 (by decide +kernel),
ok_A06_0069.exactMax 41 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0070.exactMax 41 (by decide +kernel),
⟨ok_A06_0071.exactMax 41 (by decide +kernel),
ok_A06_0072.exactMax 41 (by decide +kernel)⟩⟩,
⟨ok_A06_0073.exactMax 41 (by decide +kernel),
⟨ok_A06_0074.exactMax 41 (by decide +kernel),
ok_A06_0075.exactMax 41 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A06_0076.exactMax 41 (by decide +kernel),
ok_A06_0077.exactMax 41 (by decide +kernel)⟩,
⟨ok_A06_0078.exactMax 41 (by decide +kernel),
⟨ok_A06_0079.exactMax 41 (by decide +kernel),
ok_A06_0080.exactMax 41 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0081.exactMax 41 (by decide +kernel),
⟨ok_A06_0082.exactMax 41 (by decide +kernel),
ok_A06_0083.exactMax 41 (by decide +kernel)⟩⟩,
⟨ok_A06_0084.exactMax 41 (by decide +kernel),
⟨ok_A06_0085.exactMax 41 (by decide +kernel),
ok_A06_0086.exactMax 41 (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
