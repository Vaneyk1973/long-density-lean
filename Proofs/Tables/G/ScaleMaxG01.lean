import ScaleMax
import ScaleLeafG01_0000
import ScaleLeafG01_0013
import ScaleLeafG01_0026
import ScaleLeafG01_0039
import ScaleLeafG01_0052
import ScaleLeafG01_0065
import ScaleLeafG01_0078
import ScaleLeafG01_0091
import ScaleLeafG01_0104
import ScaleLeafG01_0117
import ScaleLeafG01_0130
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_G01 :
(((((((p_G01_0000.ExactMax ∧
p_G01_0001.ExactMax) ∧
(p_G01_0002.ExactMax ∧
p_G01_0003.ExactMax)) ∧
((p_G01_0004.ExactMax ∧
p_G01_0005.ExactMax) ∧
(p_G01_0006.ExactMax ∧
p_G01_0007.ExactMax))) ∧
(((p_G01_0008.ExactMax ∧
p_G01_0009.ExactMax) ∧
(p_G01_0010.ExactMax ∧
p_G01_0011.ExactMax)) ∧
((p_G01_0012.ExactMax ∧
p_G01_0013.ExactMax) ∧
(p_G01_0014.ExactMax ∧
(p_G01_0015.ExactMax ∧
p_G01_0016.ExactMax))))) ∧
((((p_G01_0017.ExactMax ∧
p_G01_0018.ExactMax) ∧
(p_G01_0019.ExactMax ∧
p_G01_0020.ExactMax)) ∧
((p_G01_0021.ExactMax ∧
p_G01_0022.ExactMax) ∧
(p_G01_0023.ExactMax ∧
p_G01_0024.ExactMax))) ∧
(((p_G01_0025.ExactMax ∧
p_G01_0026.ExactMax) ∧
(p_G01_0027.ExactMax ∧
p_G01_0028.ExactMax)) ∧
((p_G01_0029.ExactMax ∧
p_G01_0030.ExactMax) ∧
(p_G01_0031.ExactMax ∧
(p_G01_0032.ExactMax ∧
p_G01_0033.ExactMax)))))) ∧
(((((p_G01_0034.ExactMax ∧
p_G01_0035.ExactMax) ∧
(p_G01_0036.ExactMax ∧
p_G01_0037.ExactMax)) ∧
((p_G01_0038.ExactMax ∧
p_G01_0039.ExactMax) ∧
(p_G01_0040.ExactMax ∧
p_G01_0041.ExactMax))) ∧
(((p_G01_0042.ExactMax ∧
p_G01_0043.ExactMax) ∧
(p_G01_0044.ExactMax ∧
p_G01_0045.ExactMax)) ∧
((p_G01_0046.ExactMax ∧
p_G01_0047.ExactMax) ∧
(p_G01_0048.ExactMax ∧
(p_G01_0049.ExactMax ∧
p_G01_0050.ExactMax))))) ∧
((((p_G01_0051.ExactMax ∧
p_G01_0052.ExactMax) ∧
(p_G01_0053.ExactMax ∧
p_G01_0054.ExactMax)) ∧
((p_G01_0055.ExactMax ∧
p_G01_0056.ExactMax) ∧
(p_G01_0057.ExactMax ∧
p_G01_0058.ExactMax))) ∧
(((p_G01_0059.ExactMax ∧
p_G01_0060.ExactMax) ∧
(p_G01_0061.ExactMax ∧
p_G01_0062.ExactMax)) ∧
((p_G01_0063.ExactMax ∧
p_G01_0064.ExactMax) ∧
(p_G01_0065.ExactMax ∧
(p_G01_0066.ExactMax ∧
p_G01_0067.ExactMax))))))) ∧
((((((p_G01_0068.ExactMax ∧
p_G01_0069.ExactMax) ∧
(p_G01_0070.ExactMax ∧
p_G01_0071.ExactMax)) ∧
((p_G01_0072.ExactMax ∧
p_G01_0073.ExactMax) ∧
(p_G01_0074.ExactMax ∧
p_G01_0075.ExactMax))) ∧
(((p_G01_0076.ExactMax ∧
p_G01_0077.ExactMax) ∧
(p_G01_0078.ExactMax ∧
p_G01_0079.ExactMax)) ∧
((p_G01_0080.ExactMax ∧
p_G01_0081.ExactMax) ∧
(p_G01_0082.ExactMax ∧
(p_G01_0083.ExactMax ∧
p_G01_0084.ExactMax))))) ∧
((((p_G01_0085.ExactMax ∧
p_G01_0086.ExactMax) ∧
(p_G01_0087.ExactMax ∧
p_G01_0088.ExactMax)) ∧
((p_G01_0089.ExactMax ∧
p_G01_0090.ExactMax) ∧
(p_G01_0091.ExactMax ∧
p_G01_0092.ExactMax))) ∧
(((p_G01_0093.ExactMax ∧
p_G01_0094.ExactMax) ∧
(p_G01_0095.ExactMax ∧
p_G01_0096.ExactMax)) ∧
((p_G01_0097.ExactMax ∧
p_G01_0098.ExactMax) ∧
(p_G01_0099.ExactMax ∧
(p_G01_0100.ExactMax ∧
p_G01_0101.ExactMax)))))) ∧
(((((p_G01_0102.ExactMax ∧
p_G01_0103.ExactMax) ∧
(p_G01_0104.ExactMax ∧
p_G01_0105.ExactMax)) ∧
((p_G01_0106.ExactMax ∧
p_G01_0107.ExactMax) ∧
(p_G01_0108.ExactMax ∧
p_G01_0109.ExactMax))) ∧
(((p_G01_0110.ExactMax ∧
p_G01_0111.ExactMax) ∧
(p_G01_0112.ExactMax ∧
p_G01_0113.ExactMax)) ∧
((p_G01_0114.ExactMax ∧
p_G01_0115.ExactMax) ∧
(p_G01_0116.ExactMax ∧
(p_G01_0117.ExactMax ∧
p_G01_0118.ExactMax))))) ∧
((((p_G01_0119.ExactMax ∧
p_G01_0120.ExactMax) ∧
(p_G01_0121.ExactMax ∧
p_G01_0122.ExactMax)) ∧
((p_G01_0123.ExactMax ∧
p_G01_0124.ExactMax) ∧
(p_G01_0125.ExactMax ∧
(p_G01_0126.ExactMax ∧
p_G01_0127.ExactMax)))) ∧
(((p_G01_0128.ExactMax ∧
p_G01_0129.ExactMax) ∧
(p_G01_0130.ExactMax ∧
p_G01_0131.ExactMax)) ∧
((p_G01_0132.ExactMax ∧
p_G01_0133.ExactMax) ∧
(p_G01_0134.ExactMax ∧
(p_G01_0135.ExactMax ∧
p_G01_0136.ExactMax)))))))) :=
⟨⟨⟨⟨⟨⟨⟨ok_G01_0000.exactMax 33 (by decide +kernel),
ok_G01_0001.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0002.exactMax 33 (by decide +kernel),
ok_G01_0003.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0004.exactMax 33 (by decide +kernel),
ok_G01_0005.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0006.exactMax 33 (by decide +kernel),
ok_G01_0007.exactMax 33 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_G01_0008.exactMax 33 (by decide +kernel),
ok_G01_0009.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0010.exactMax 33 (by decide +kernel),
ok_G01_0011.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0012.exactMax 33 (by decide +kernel),
ok_G01_0013.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0014.exactMax 33 (by decide +kernel),
⟨ok_G01_0015.exactMax 33 (by decide +kernel),
ok_G01_0016.exactMax 33 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_G01_0017.exactMax 33 (by decide +kernel),
ok_G01_0018.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0019.exactMax 33 (by decide +kernel),
ok_G01_0020.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0021.exactMax 33 (by decide +kernel),
ok_G01_0022.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0023.exactMax 33 (by decide +kernel),
ok_G01_0024.exactMax 33 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_G01_0025.exactMax 33 (by decide +kernel),
ok_G01_0026.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0027.exactMax 33 (by decide +kernel),
ok_G01_0028.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0029.exactMax 33 (by decide +kernel),
ok_G01_0030.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0031.exactMax 33 (by decide +kernel),
⟨ok_G01_0032.exactMax 33 (by decide +kernel),
ok_G01_0033.exactMax 33 (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_G01_0034.exactMax 33 (by decide +kernel),
ok_G01_0035.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0036.exactMax 33 (by decide +kernel),
ok_G01_0037.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0038.exactMax 33 (by decide +kernel),
ok_G01_0039.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0040.exactMax 33 (by decide +kernel),
ok_G01_0041.exactMax 33 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_G01_0042.exactMax 33 (by decide +kernel),
ok_G01_0043.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0044.exactMax 33 (by decide +kernel),
ok_G01_0045.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0046.exactMax 33 (by decide +kernel),
ok_G01_0047.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0048.exactMax 33 (by decide +kernel),
⟨ok_G01_0049.exactMax 33 (by decide +kernel),
ok_G01_0050.exactMax 33 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_G01_0051.exactMax 33 (by decide +kernel),
ok_G01_0052.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0053.exactMax 33 (by decide +kernel),
ok_G01_0054.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0055.exactMax 33 (by decide +kernel),
ok_G01_0056.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0057.exactMax 33 (by decide +kernel),
ok_G01_0058.exactMax 33 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_G01_0059.exactMax 33 (by decide +kernel),
ok_G01_0060.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0061.exactMax 33 (by decide +kernel),
ok_G01_0062.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0063.exactMax 33 (by decide +kernel),
ok_G01_0064.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0065.exactMax 33 (by decide +kernel),
⟨ok_G01_0066.exactMax 33 (by decide +kernel),
ok_G01_0067.exactMax 33 (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨ok_G01_0068.exactMax 33 (by decide +kernel),
ok_G01_0069.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0070.exactMax 33 (by decide +kernel),
ok_G01_0071.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0072.exactMax 33 (by decide +kernel),
ok_G01_0073.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0074.exactMax 33 (by decide +kernel),
ok_G01_0075.exactMax 33 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_G01_0076.exactMax 33 (by decide +kernel),
ok_G01_0077.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0078.exactMax 33 (by decide +kernel),
ok_G01_0079.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0080.exactMax 33 (by decide +kernel),
ok_G01_0081.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0082.exactMax 33 (by decide +kernel),
⟨ok_G01_0083.exactMax 33 (by decide +kernel),
ok_G01_0084.exactMax 33 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_G01_0085.exactMax 33 (by decide +kernel),
ok_G01_0086.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0087.exactMax 33 (by decide +kernel),
ok_G01_0088.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0089.exactMax 33 (by decide +kernel),
ok_G01_0090.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0091.exactMax 33 (by decide +kernel),
ok_G01_0092.exactMax 33 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_G01_0093.exactMax 33 (by decide +kernel),
ok_G01_0094.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0095.exactMax 33 (by decide +kernel),
ok_G01_0096.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0097.exactMax 33 (by decide +kernel),
ok_G01_0098.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0099.exactMax 33 (by decide +kernel),
⟨ok_G01_0100.exactMax 33 (by decide +kernel),
ok_G01_0101.exactMax 33 (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_G01_0102.exactMax 33 (by decide +kernel),
ok_G01_0103.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0104.exactMax 33 (by decide +kernel),
ok_G01_0105.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0106.exactMax 33 (by decide +kernel),
ok_G01_0107.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0108.exactMax 33 (by decide +kernel),
ok_G01_0109.exactMax 33 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_G01_0110.exactMax 33 (by decide +kernel),
ok_G01_0111.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0112.exactMax 33 (by decide +kernel),
ok_G01_0113.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0114.exactMax 33 (by decide +kernel),
ok_G01_0115.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0116.exactMax 33 (by decide +kernel),
⟨ok_G01_0117.exactMax 33 (by decide +kernel),
ok_G01_0118.exactMax 33 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_G01_0119.exactMax 33 (by decide +kernel),
ok_G01_0120.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0121.exactMax 33 (by decide +kernel),
ok_G01_0122.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0123.exactMax 33 (by decide +kernel),
ok_G01_0124.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0125.exactMax 33 (by decide +kernel),
⟨ok_G01_0126.exactMax 33 (by decide +kernel),
ok_G01_0127.exactMax 33 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_G01_0128.exactMax 33 (by decide +kernel),
ok_G01_0129.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0130.exactMax 33 (by decide +kernel),
ok_G01_0131.exactMax 33 (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0132.exactMax 33 (by decide +kernel),
ok_G01_0133.exactMax 33 (by decide +kernel)⟩,
⟨ok_G01_0134.exactMax 33 (by decide +kernel),
⟨ok_G01_0135.exactMax 33 (by decide +kernel),
ok_G01_0136.exactMax 33 (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩
end LongReplay
