import ScaleWeights
import ScaleLeafB13_0056
import ScaleLeafB13_0060
import ScaleLeafB13_0064
import ScaleLeafB13_0068
import ScaleLeafB13_0072
import ScaleLeafB13_0076
import ScaleLeafB13_0080
import ScaleLeafB13_0084
import ScaleLeafB13_0088
import ScaleLeafB13_0092
import ScaleLeafB13_0096
import ScaleLeafB13_0100
import ScaleLeafB13_0104
import ScaleLeafB13_0108
import ScaleLeafB13_0112
import ScaleLeafB13_0116
import ScaleLeafB13_0120
import ScaleLeafB13_0124
import ScaleLeafB13_0128
import ScaleLeafB13_0132
import ScaleLeafB13_0136
import ScaleLeafB13_0140
import ScaleLeafB13_0144
import ScaleLeafB13_0148
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B13_0056 :
((((((p_B13_0056.Original ∧
(p_B13_0057.Original ∧
p_B13_0058.Original)) ∧
(p_B13_0059.Original ∧
(p_B13_0060.Original ∧
p_B13_0061.Original))) ∧
((p_B13_0062.Original ∧
(p_B13_0063.Original ∧
p_B13_0064.Original)) ∧
(p_B13_0065.Original ∧
(p_B13_0066.Original ∧
p_B13_0067.Original)))) ∧
(((p_B13_0068.Original ∧
(p_B13_0069.Original ∧
p_B13_0070.Original)) ∧
(p_B13_0071.Original ∧
(p_B13_0072.Original ∧
p_B13_0073.Original))) ∧
((p_B13_0074.Original ∧
(p_B13_0075.Original ∧
p_B13_0076.Original)) ∧
(p_B13_0077.Original ∧
(p_B13_0078.Original ∧
p_B13_0079.Original))))) ∧
((((p_B13_0080.Original ∧
(p_B13_0081.Original ∧
p_B13_0082.Original)) ∧
(p_B13_0083.Original ∧
(p_B13_0084.Original ∧
p_B13_0085.Original))) ∧
((p_B13_0086.Original ∧
(p_B13_0087.Original ∧
p_B13_0088.Original)) ∧
(p_B13_0089.Original ∧
(p_B13_0090.Original ∧
p_B13_0091.Original)))) ∧
(((p_B13_0092.Original ∧
(p_B13_0093.Original ∧
p_B13_0094.Original)) ∧
(p_B13_0095.Original ∧
(p_B13_0096.Original ∧
p_B13_0097.Original))) ∧
((p_B13_0098.Original ∧
(p_B13_0099.Original ∧
p_B13_0100.Original)) ∧
(p_B13_0101.Original ∧
(p_B13_0102.Original ∧
p_B13_0103.Original)))))) ∧
(((((p_B13_0104.Original ∧
(p_B13_0105.Original ∧
p_B13_0106.Original)) ∧
(p_B13_0107.Original ∧
(p_B13_0108.Original ∧
p_B13_0109.Original))) ∧
((p_B13_0110.Original ∧
(p_B13_0111.Original ∧
p_B13_0112.Original)) ∧
(p_B13_0113.Original ∧
(p_B13_0114.Original ∧
p_B13_0115.Original)))) ∧
(((p_B13_0116.Original ∧
(p_B13_0117.Original ∧
p_B13_0118.Original)) ∧
(p_B13_0119.Original ∧
(p_B13_0120.Original ∧
p_B13_0121.Original))) ∧
((p_B13_0122.Original ∧
(p_B13_0123.Original ∧
p_B13_0124.Original)) ∧
(p_B13_0125.Original ∧
(p_B13_0126.Original ∧
p_B13_0127.Original))))) ∧
((((p_B13_0128.Original ∧
(p_B13_0129.Original ∧
p_B13_0130.Original)) ∧
(p_B13_0131.Original ∧
(p_B13_0132.Original ∧
p_B13_0133.Original))) ∧
((p_B13_0134.Original ∧
(p_B13_0135.Original ∧
p_B13_0136.Original)) ∧
(p_B13_0137.Original ∧
(p_B13_0138.Original ∧
p_B13_0139.Original)))) ∧
(((p_B13_0140.Original ∧
(p_B13_0141.Original ∧
p_B13_0142.Original)) ∧
(p_B13_0143.Original ∧
(p_B13_0144.Original ∧
p_B13_0145.Original))) ∧
((p_B13_0146.Original ∧
(p_B13_0147.Original ∧
p_B13_0148.Original)) ∧
(p_B13_0149.Original ∧
(p_B13_0150.Original ∧
p_B13_0151.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B13_0056.original (by decide +kernel),
⟨ok_B13_0057.original (by decide +kernel),
ok_B13_0058.original (by decide +kernel)⟩⟩,
⟨ok_B13_0059.original (by decide +kernel),
⟨ok_B13_0060.original (by decide +kernel),
ok_B13_0061.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0062.original (by decide +kernel),
⟨ok_B13_0063.original (by decide +kernel),
ok_B13_0064.original (by decide +kernel)⟩⟩,
⟨ok_B13_0065.original (by decide +kernel),
⟨ok_B13_0066.original (by decide +kernel),
ok_B13_0067.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0068.original (by decide +kernel),
⟨ok_B13_0069.original (by decide +kernel),
ok_B13_0070.original (by decide +kernel)⟩⟩,
⟨ok_B13_0071.original (by decide +kernel),
⟨ok_B13_0072.original (by decide +kernel),
ok_B13_0073.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0074.original (by decide +kernel),
⟨ok_B13_0075.original (by decide +kernel),
ok_B13_0076.original (by decide +kernel)⟩⟩,
⟨ok_B13_0077.original (by decide +kernel),
⟨ok_B13_0078.original (by decide +kernel),
ok_B13_0079.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B13_0080.original (by decide +kernel),
⟨ok_B13_0081.original (by decide +kernel),
ok_B13_0082.original (by decide +kernel)⟩⟩,
⟨ok_B13_0083.original (by decide +kernel),
⟨ok_B13_0084.original (by decide +kernel),
ok_B13_0085.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0086.original (by decide +kernel),
⟨ok_B13_0087.original (by decide +kernel),
ok_B13_0088.original (by decide +kernel)⟩⟩,
⟨ok_B13_0089.original (by decide +kernel),
⟨ok_B13_0090.original (by decide +kernel),
ok_B13_0091.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0092.original (by decide +kernel),
⟨ok_B13_0093.original (by decide +kernel),
ok_B13_0094.original (by decide +kernel)⟩⟩,
⟨ok_B13_0095.original (by decide +kernel),
⟨ok_B13_0096.original (by decide +kernel),
ok_B13_0097.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0098.original (by decide +kernel),
⟨ok_B13_0099.original (by decide +kernel),
ok_B13_0100.original (by decide +kernel)⟩⟩,
⟨ok_B13_0101.original (by decide +kernel),
⟨ok_B13_0102.original (by decide +kernel),
ok_B13_0103.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B13_0104.original (by decide +kernel),
⟨ok_B13_0105.original (by decide +kernel),
ok_B13_0106.original (by decide +kernel)⟩⟩,
⟨ok_B13_0107.original (by decide +kernel),
⟨ok_B13_0108.original (by decide +kernel),
ok_B13_0109.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0110.original (by decide +kernel),
⟨ok_B13_0111.original (by decide +kernel),
ok_B13_0112.original (by decide +kernel)⟩⟩,
⟨ok_B13_0113.original (by decide +kernel),
⟨ok_B13_0114.original (by decide +kernel),
ok_B13_0115.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0116.original (by decide +kernel),
⟨ok_B13_0117.original (by decide +kernel),
ok_B13_0118.original (by decide +kernel)⟩⟩,
⟨ok_B13_0119.original (by decide +kernel),
⟨ok_B13_0120.original (by decide +kernel),
ok_B13_0121.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0122.original (by decide +kernel),
⟨ok_B13_0123.original (by decide +kernel),
ok_B13_0124.original (by decide +kernel)⟩⟩,
⟨ok_B13_0125.original (by decide +kernel),
⟨ok_B13_0126.original (by decide +kernel),
ok_B13_0127.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B13_0128.original (by decide +kernel),
⟨ok_B13_0129.original (by decide +kernel),
ok_B13_0130.original (by decide +kernel)⟩⟩,
⟨ok_B13_0131.original (by decide +kernel),
⟨ok_B13_0132.original (by decide +kernel),
ok_B13_0133.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0134.original (by decide +kernel),
⟨ok_B13_0135.original (by decide +kernel),
ok_B13_0136.original (by decide +kernel)⟩⟩,
⟨ok_B13_0137.original (by decide +kernel),
⟨ok_B13_0138.original (by decide +kernel),
ok_B13_0139.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0140.original (by decide +kernel),
⟨ok_B13_0141.original (by decide +kernel),
ok_B13_0142.original (by decide +kernel)⟩⟩,
⟨ok_B13_0143.original (by decide +kernel),
⟨ok_B13_0144.original (by decide +kernel),
ok_B13_0145.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0146.original (by decide +kernel),
⟨ok_B13_0147.original (by decide +kernel),
ok_B13_0148.original (by decide +kernel)⟩⟩,
⟨ok_B13_0149.original (by decide +kernel),
⟨ok_B13_0150.original (by decide +kernel),
ok_B13_0151.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
