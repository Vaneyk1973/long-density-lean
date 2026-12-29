import ScaleWeights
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
theorem original_G01_0039 :
((((((p_G01_0039.Original ∧
(p_G01_0040.Original ∧
p_G01_0041.Original)) ∧
(p_G01_0042.Original ∧
(p_G01_0043.Original ∧
p_G01_0044.Original))) ∧
((p_G01_0045.Original ∧
(p_G01_0046.Original ∧
p_G01_0047.Original)) ∧
(p_G01_0048.Original ∧
(p_G01_0049.Original ∧
p_G01_0050.Original)))) ∧
(((p_G01_0051.Original ∧
(p_G01_0052.Original ∧
p_G01_0053.Original)) ∧
(p_G01_0054.Original ∧
(p_G01_0055.Original ∧
p_G01_0056.Original))) ∧
((p_G01_0057.Original ∧
(p_G01_0058.Original ∧
p_G01_0059.Original)) ∧
(p_G01_0060.Original ∧
(p_G01_0061.Original ∧
p_G01_0062.Original))))) ∧
((((p_G01_0063.Original ∧
(p_G01_0064.Original ∧
p_G01_0065.Original)) ∧
(p_G01_0066.Original ∧
(p_G01_0067.Original ∧
p_G01_0068.Original))) ∧
((p_G01_0069.Original ∧
(p_G01_0070.Original ∧
p_G01_0071.Original)) ∧
(p_G01_0072.Original ∧
(p_G01_0073.Original ∧
p_G01_0074.Original)))) ∧
(((p_G01_0075.Original ∧
(p_G01_0076.Original ∧
p_G01_0077.Original)) ∧
(p_G01_0078.Original ∧
(p_G01_0079.Original ∧
p_G01_0080.Original))) ∧
((p_G01_0081.Original ∧
(p_G01_0082.Original ∧
p_G01_0083.Original)) ∧
((p_G01_0084.Original ∧
p_G01_0085.Original) ∧
(p_G01_0086.Original ∧
p_G01_0087.Original)))))) ∧
(((((p_G01_0088.Original ∧
(p_G01_0089.Original ∧
p_G01_0090.Original)) ∧
(p_G01_0091.Original ∧
(p_G01_0092.Original ∧
p_G01_0093.Original))) ∧
((p_G01_0094.Original ∧
(p_G01_0095.Original ∧
p_G01_0096.Original)) ∧
(p_G01_0097.Original ∧
(p_G01_0098.Original ∧
p_G01_0099.Original)))) ∧
(((p_G01_0100.Original ∧
(p_G01_0101.Original ∧
p_G01_0102.Original)) ∧
(p_G01_0103.Original ∧
(p_G01_0104.Original ∧
p_G01_0105.Original))) ∧
((p_G01_0106.Original ∧
(p_G01_0107.Original ∧
p_G01_0108.Original)) ∧
(p_G01_0109.Original ∧
(p_G01_0110.Original ∧
p_G01_0111.Original))))) ∧
((((p_G01_0112.Original ∧
(p_G01_0113.Original ∧
p_G01_0114.Original)) ∧
(p_G01_0115.Original ∧
(p_G01_0116.Original ∧
p_G01_0117.Original))) ∧
((p_G01_0118.Original ∧
(p_G01_0119.Original ∧
p_G01_0120.Original)) ∧
(p_G01_0121.Original ∧
(p_G01_0122.Original ∧
p_G01_0123.Original)))) ∧
(((p_G01_0124.Original ∧
(p_G01_0125.Original ∧
p_G01_0126.Original)) ∧
(p_G01_0127.Original ∧
(p_G01_0128.Original ∧
p_G01_0129.Original))) ∧
((p_G01_0130.Original ∧
(p_G01_0131.Original ∧
p_G01_0132.Original)) ∧
((p_G01_0133.Original ∧
p_G01_0134.Original) ∧
(p_G01_0135.Original ∧
p_G01_0136.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_G01_0039.original (by decide +kernel),
⟨ok_G01_0040.original (by decide +kernel),
ok_G01_0041.original (by decide +kernel)⟩⟩,
⟨ok_G01_0042.original (by decide +kernel),
⟨ok_G01_0043.original (by decide +kernel),
ok_G01_0044.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_G01_0045.original (by decide +kernel),
⟨ok_G01_0046.original (by decide +kernel),
ok_G01_0047.original (by decide +kernel)⟩⟩,
⟨ok_G01_0048.original (by decide +kernel),
⟨ok_G01_0049.original (by decide +kernel),
ok_G01_0050.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_G01_0051.original (by decide +kernel),
⟨ok_G01_0052.original (by decide +kernel),
ok_G01_0053.original (by decide +kernel)⟩⟩,
⟨ok_G01_0054.original (by decide +kernel),
⟨ok_G01_0055.original (by decide +kernel),
ok_G01_0056.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_G01_0057.original (by decide +kernel),
⟨ok_G01_0058.original (by decide +kernel),
ok_G01_0059.original (by decide +kernel)⟩⟩,
⟨ok_G01_0060.original (by decide +kernel),
⟨ok_G01_0061.original (by decide +kernel),
ok_G01_0062.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_G01_0063.original (by decide +kernel),
⟨ok_G01_0064.original (by decide +kernel),
ok_G01_0065.original (by decide +kernel)⟩⟩,
⟨ok_G01_0066.original (by decide +kernel),
⟨ok_G01_0067.original (by decide +kernel),
ok_G01_0068.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_G01_0069.original (by decide +kernel),
⟨ok_G01_0070.original (by decide +kernel),
ok_G01_0071.original (by decide +kernel)⟩⟩,
⟨ok_G01_0072.original (by decide +kernel),
⟨ok_G01_0073.original (by decide +kernel),
ok_G01_0074.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_G01_0075.original (by decide +kernel),
⟨ok_G01_0076.original (by decide +kernel),
ok_G01_0077.original (by decide +kernel)⟩⟩,
⟨ok_G01_0078.original (by decide +kernel),
⟨ok_G01_0079.original (by decide +kernel),
ok_G01_0080.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_G01_0081.original (by decide +kernel),
⟨ok_G01_0082.original (by decide +kernel),
ok_G01_0083.original (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0084.original (by decide +kernel),
ok_G01_0085.original (by decide +kernel)⟩,
⟨ok_G01_0086.original (by decide +kernel),
ok_G01_0087.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_G01_0088.original (by decide +kernel),
⟨ok_G01_0089.original (by decide +kernel),
ok_G01_0090.original (by decide +kernel)⟩⟩,
⟨ok_G01_0091.original (by decide +kernel),
⟨ok_G01_0092.original (by decide +kernel),
ok_G01_0093.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_G01_0094.original (by decide +kernel),
⟨ok_G01_0095.original (by decide +kernel),
ok_G01_0096.original (by decide +kernel)⟩⟩,
⟨ok_G01_0097.original (by decide +kernel),
⟨ok_G01_0098.original (by decide +kernel),
ok_G01_0099.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_G01_0100.original (by decide +kernel),
⟨ok_G01_0101.original (by decide +kernel),
ok_G01_0102.original (by decide +kernel)⟩⟩,
⟨ok_G01_0103.original (by decide +kernel),
⟨ok_G01_0104.original (by decide +kernel),
ok_G01_0105.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_G01_0106.original (by decide +kernel),
⟨ok_G01_0107.original (by decide +kernel),
ok_G01_0108.original (by decide +kernel)⟩⟩,
⟨ok_G01_0109.original (by decide +kernel),
⟨ok_G01_0110.original (by decide +kernel),
ok_G01_0111.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_G01_0112.original (by decide +kernel),
⟨ok_G01_0113.original (by decide +kernel),
ok_G01_0114.original (by decide +kernel)⟩⟩,
⟨ok_G01_0115.original (by decide +kernel),
⟨ok_G01_0116.original (by decide +kernel),
ok_G01_0117.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_G01_0118.original (by decide +kernel),
⟨ok_G01_0119.original (by decide +kernel),
ok_G01_0120.original (by decide +kernel)⟩⟩,
⟨ok_G01_0121.original (by decide +kernel),
⟨ok_G01_0122.original (by decide +kernel),
ok_G01_0123.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_G01_0124.original (by decide +kernel),
⟨ok_G01_0125.original (by decide +kernel),
ok_G01_0126.original (by decide +kernel)⟩⟩,
⟨ok_G01_0127.original (by decide +kernel),
⟨ok_G01_0128.original (by decide +kernel),
ok_G01_0129.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_G01_0130.original (by decide +kernel),
⟨ok_G01_0131.original (by decide +kernel),
ok_G01_0132.original (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0133.original (by decide +kernel),
ok_G01_0134.original (by decide +kernel)⟩,
⟨ok_G01_0135.original (by decide +kernel),
ok_G01_0136.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
