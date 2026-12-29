import ScaleMax
import ScaleLeafB15_0000
import ScaleLeafB15_0005
import ScaleLeafB15_0010
import ScaleLeafB15_0015
import ScaleLeafB15_0020
import ScaleLeafB15_0025
import ScaleLeafB15_0030
import ScaleLeafB15_0035
import ScaleLeafB15_0040
import ScaleLeafB15_0045
import ScaleLeafB15_0050
import ScaleLeafB15_0055
import ScaleLeafB15_0060
import ScaleLeafB15_0065
import ScaleLeafB15_0070
import ScaleLeafB15_0075
import ScaleLeafB15_0080
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B15 :
((((((p_B15_0000.ExactMax ∧
p_B15_0001.ExactMax) ∧
(p_B15_0002.ExactMax ∧
(p_B15_0003.ExactMax ∧
p_B15_0004.ExactMax))) ∧
((p_B15_0005.ExactMax ∧
p_B15_0006.ExactMax) ∧
(p_B15_0007.ExactMax ∧
(p_B15_0008.ExactMax ∧
p_B15_0009.ExactMax)))) ∧
(((p_B15_0010.ExactMax ∧
p_B15_0011.ExactMax) ∧
(p_B15_0012.ExactMax ∧
(p_B15_0013.ExactMax ∧
p_B15_0014.ExactMax))) ∧
((p_B15_0015.ExactMax ∧
(p_B15_0016.ExactMax ∧
p_B15_0017.ExactMax)) ∧
(p_B15_0018.ExactMax ∧
(p_B15_0019.ExactMax ∧
p_B15_0020.ExactMax))))) ∧
((((p_B15_0021.ExactMax ∧
p_B15_0022.ExactMax) ∧
(p_B15_0023.ExactMax ∧
(p_B15_0024.ExactMax ∧
p_B15_0025.ExactMax))) ∧
((p_B15_0026.ExactMax ∧
p_B15_0027.ExactMax) ∧
(p_B15_0028.ExactMax ∧
(p_B15_0029.ExactMax ∧
p_B15_0030.ExactMax)))) ∧
(((p_B15_0031.ExactMax ∧
p_B15_0032.ExactMax) ∧
(p_B15_0033.ExactMax ∧
(p_B15_0034.ExactMax ∧
p_B15_0035.ExactMax))) ∧
((p_B15_0036.ExactMax ∧
(p_B15_0037.ExactMax ∧
p_B15_0038.ExactMax)) ∧
(p_B15_0039.ExactMax ∧
(p_B15_0040.ExactMax ∧
p_B15_0041.ExactMax)))))) ∧
(((((p_B15_0042.ExactMax ∧
p_B15_0043.ExactMax) ∧
(p_B15_0044.ExactMax ∧
(p_B15_0045.ExactMax ∧
p_B15_0046.ExactMax))) ∧
((p_B15_0047.ExactMax ∧
p_B15_0048.ExactMax) ∧
(p_B15_0049.ExactMax ∧
(p_B15_0050.ExactMax ∧
p_B15_0051.ExactMax)))) ∧
(((p_B15_0052.ExactMax ∧
p_B15_0053.ExactMax) ∧
(p_B15_0054.ExactMax ∧
(p_B15_0055.ExactMax ∧
p_B15_0056.ExactMax))) ∧
((p_B15_0057.ExactMax ∧
(p_B15_0058.ExactMax ∧
p_B15_0059.ExactMax)) ∧
(p_B15_0060.ExactMax ∧
(p_B15_0061.ExactMax ∧
p_B15_0062.ExactMax))))) ∧
((((p_B15_0063.ExactMax ∧
p_B15_0064.ExactMax) ∧
(p_B15_0065.ExactMax ∧
(p_B15_0066.ExactMax ∧
p_B15_0067.ExactMax))) ∧
((p_B15_0068.ExactMax ∧
p_B15_0069.ExactMax) ∧
(p_B15_0070.ExactMax ∧
(p_B15_0071.ExactMax ∧
p_B15_0072.ExactMax)))) ∧
(((p_B15_0073.ExactMax ∧
p_B15_0074.ExactMax) ∧
(p_B15_0075.ExactMax ∧
(p_B15_0076.ExactMax ∧
p_B15_0077.ExactMax))) ∧
((p_B15_0078.ExactMax ∧
(p_B15_0079.ExactMax ∧
p_B15_0080.ExactMax)) ∧
(p_B15_0081.ExactMax ∧
(p_B15_0082.ExactMax ∧
p_B15_0083.ExactMax))))))) :=
⟨⟨⟨⟨⟨⟨ok_B15_0000.exactMax 128 (by decide +kernel),
ok_B15_0001.exactMax 128 (by decide +kernel)⟩,
⟨ok_B15_0002.exactMax 64 (by decide +kernel),
⟨ok_B15_0003.exactMax 64 (by decide +kernel),
ok_B15_0004.exactMax 128 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0005.exactMax 64 (by decide +kernel),
ok_B15_0006.exactMax 128 (by decide +kernel)⟩,
⟨ok_B15_0007.exactMax 128 (by decide +kernel),
⟨ok_B15_0008.exactMax 64 (by decide +kernel),
ok_B15_0009.exactMax 128 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B15_0010.exactMax 128 (by decide +kernel),
ok_B15_0011.exactMax 64 (by decide +kernel)⟩,
⟨ok_B15_0012.exactMax 64 (by decide +kernel),
⟨ok_B15_0013.exactMax 128 (by decide +kernel),
ok_B15_0014.exactMax 128 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0015.exactMax 128 (by decide +kernel),
⟨ok_B15_0016.exactMax 64 (by decide +kernel),
ok_B15_0017.exactMax 128 (by decide +kernel)⟩⟩,
⟨ok_B15_0018.exactMax 64 (by decide +kernel),
⟨ok_B15_0019.exactMax 128 (by decide +kernel),
ok_B15_0020.exactMax 64 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B15_0021.exactMax 64 (by decide +kernel),
ok_B15_0022.exactMax 64 (by decide +kernel)⟩,
⟨ok_B15_0023.exactMax 64 (by decide +kernel),
⟨ok_B15_0024.exactMax 64 (by decide +kernel),
ok_B15_0025.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0026.exactMax 64 (by decide +kernel),
ok_B15_0027.exactMax 64 (by decide +kernel)⟩,
⟨ok_B15_0028.exactMax 64 (by decide +kernel),
⟨ok_B15_0029.exactMax 64 (by decide +kernel),
ok_B15_0030.exactMax 64 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B15_0031.exactMax 64 (by decide +kernel),
ok_B15_0032.exactMax 64 (by decide +kernel)⟩,
⟨ok_B15_0033.exactMax 64 (by decide +kernel),
⟨ok_B15_0034.exactMax 64 (by decide +kernel),
ok_B15_0035.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0036.exactMax 64 (by decide +kernel),
⟨ok_B15_0037.exactMax 64 (by decide +kernel),
ok_B15_0038.exactMax 64 (by decide +kernel)⟩⟩,
⟨ok_B15_0039.exactMax 64 (by decide +kernel),
⟨ok_B15_0040.exactMax 64 (by decide +kernel),
ok_B15_0041.exactMax 64 (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B15_0042.exactMax 64 (by decide +kernel),
ok_B15_0043.exactMax 64 (by decide +kernel)⟩,
⟨ok_B15_0044.exactMax 64 (by decide +kernel),
⟨ok_B15_0045.exactMax 64 (by decide +kernel),
ok_B15_0046.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0047.exactMax 64 (by decide +kernel),
ok_B15_0048.exactMax 64 (by decide +kernel)⟩,
⟨ok_B15_0049.exactMax 64 (by decide +kernel),
⟨ok_B15_0050.exactMax 64 (by decide +kernel),
ok_B15_0051.exactMax 64 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B15_0052.exactMax 64 (by decide +kernel),
ok_B15_0053.exactMax 64 (by decide +kernel)⟩,
⟨ok_B15_0054.exactMax 64 (by decide +kernel),
⟨ok_B15_0055.exactMax 64 (by decide +kernel),
ok_B15_0056.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0057.exactMax 64 (by decide +kernel),
⟨ok_B15_0058.exactMax 64 (by decide +kernel),
ok_B15_0059.exactMax 64 (by decide +kernel)⟩⟩,
⟨ok_B15_0060.exactMax 64 (by decide +kernel),
⟨ok_B15_0061.exactMax 64 (by decide +kernel),
ok_B15_0062.exactMax 64 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B15_0063.exactMax 64 (by decide +kernel),
ok_B15_0064.exactMax 64 (by decide +kernel)⟩,
⟨ok_B15_0065.exactMax 64 (by decide +kernel),
⟨ok_B15_0066.exactMax 64 (by decide +kernel),
ok_B15_0067.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0068.exactMax 64 (by decide +kernel),
ok_B15_0069.exactMax 41 (by decide +kernel)⟩,
⟨ok_B15_0070.exactMax 64 (by decide +kernel),
⟨ok_B15_0071.exactMax 64 (by decide +kernel),
ok_B15_0072.exactMax 64 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B15_0073.exactMax 64 (by decide +kernel),
ok_B15_0074.exactMax 64 (by decide +kernel)⟩,
⟨ok_B15_0075.exactMax 64 (by decide +kernel),
⟨ok_B15_0076.exactMax 64 (by decide +kernel),
ok_B15_0077.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0078.exactMax 41 (by decide +kernel),
⟨ok_B15_0079.exactMax 64 (by decide +kernel),
ok_B15_0080.exactMax 41 (by decide +kernel)⟩⟩,
⟨ok_B15_0081.exactMax 41 (by decide +kernel),
⟨ok_B15_0082.exactMax 41 (by decide +kernel),
ok_B15_0083.exactMax 41 (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
