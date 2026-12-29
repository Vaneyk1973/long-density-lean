import ScaleWeights
import ScaleLeafB14_0075
import ScaleLeafB14_0078
import ScaleLeafB14_0081
import ScaleLeafB14_0084
import ScaleLeafB14_0087
import ScaleLeafB14_0090
import ScaleLeafB14_0093
import ScaleLeafB14_0096
import ScaleLeafB14_0099
import ScaleLeafB14_0102
import ScaleLeafB14_0105
import ScaleLeafB14_0108
import ScaleLeafB14_0111
import ScaleLeafB14_0114
import ScaleLeafB14_0117
import ScaleLeafB14_0120
import ScaleLeafB14_0123
import ScaleLeafB14_0126
import ScaleLeafB14_0129
import ScaleLeafB14_0132
import ScaleLeafB14_0135
import ScaleLeafB14_0138
import ScaleLeafB14_0141
import ScaleLeafB14_0144
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B14_0075 :
((((((p_B14_0075.Original ∧
p_B14_0076.Original) ∧
(p_B14_0077.Original ∧
p_B14_0078.Original)) ∧
((p_B14_0079.Original ∧
p_B14_0080.Original) ∧
(p_B14_0081.Original ∧
(p_B14_0082.Original ∧
p_B14_0083.Original)))) ∧
(((p_B14_0084.Original ∧
p_B14_0085.Original) ∧
(p_B14_0086.Original ∧
p_B14_0087.Original)) ∧
((p_B14_0088.Original ∧
p_B14_0089.Original) ∧
(p_B14_0090.Original ∧
(p_B14_0091.Original ∧
p_B14_0092.Original))))) ∧
((((p_B14_0093.Original ∧
p_B14_0094.Original) ∧
(p_B14_0095.Original ∧
p_B14_0096.Original)) ∧
((p_B14_0097.Original ∧
p_B14_0098.Original) ∧
(p_B14_0099.Original ∧
(p_B14_0100.Original ∧
p_B14_0101.Original)))) ∧
(((p_B14_0102.Original ∧
p_B14_0103.Original) ∧
(p_B14_0104.Original ∧
p_B14_0105.Original)) ∧
((p_B14_0106.Original ∧
p_B14_0107.Original) ∧
(p_B14_0108.Original ∧
(p_B14_0109.Original ∧
p_B14_0110.Original)))))) ∧
(((((p_B14_0111.Original ∧
p_B14_0112.Original) ∧
(p_B14_0113.Original ∧
p_B14_0114.Original)) ∧
((p_B14_0115.Original ∧
p_B14_0116.Original) ∧
(p_B14_0117.Original ∧
(p_B14_0118.Original ∧
p_B14_0119.Original)))) ∧
(((p_B14_0120.Original ∧
p_B14_0121.Original) ∧
(p_B14_0122.Original ∧
p_B14_0123.Original)) ∧
((p_B14_0124.Original ∧
p_B14_0125.Original) ∧
(p_B14_0126.Original ∧
(p_B14_0127.Original ∧
p_B14_0128.Original))))) ∧
((((p_B14_0129.Original ∧
p_B14_0130.Original) ∧
(p_B14_0131.Original ∧
p_B14_0132.Original)) ∧
((p_B14_0133.Original ∧
p_B14_0134.Original) ∧
(p_B14_0135.Original ∧
(p_B14_0136.Original ∧
p_B14_0137.Original)))) ∧
(((p_B14_0138.Original ∧
p_B14_0139.Original) ∧
(p_B14_0140.Original ∧
p_B14_0141.Original)) ∧
((p_B14_0142.Original ∧
p_B14_0143.Original) ∧
(p_B14_0144.Original ∧
(p_B14_0145.Original ∧
p_B14_0146.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B14_0075.original (by decide +kernel),
ok_B14_0076.original (by decide +kernel)⟩,
⟨ok_B14_0077.original (by decide +kernel),
ok_B14_0078.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0079.original (by decide +kernel),
ok_B14_0080.original (by decide +kernel)⟩,
⟨ok_B14_0081.original (by decide +kernel),
⟨ok_B14_0082.original (by decide +kernel),
ok_B14_0083.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0084.original (by decide +kernel),
ok_B14_0085.original (by decide +kernel)⟩,
⟨ok_B14_0086.original (by decide +kernel),
ok_B14_0087.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0088.original (by decide +kernel),
ok_B14_0089.original (by decide +kernel)⟩,
⟨ok_B14_0090.original (by decide +kernel),
⟨ok_B14_0091.original (by decide +kernel),
ok_B14_0092.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0093.original (by decide +kernel),
ok_B14_0094.original (by decide +kernel)⟩,
⟨ok_B14_0095.original (by decide +kernel),
ok_B14_0096.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0097.original (by decide +kernel),
ok_B14_0098.original (by decide +kernel)⟩,
⟨ok_B14_0099.original (by decide +kernel),
⟨ok_B14_0100.original (by decide +kernel),
ok_B14_0101.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0102.original (by decide +kernel),
ok_B14_0103.original (by decide +kernel)⟩,
⟨ok_B14_0104.original (by decide +kernel),
ok_B14_0105.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0106.original (by decide +kernel),
ok_B14_0107.original (by decide +kernel)⟩,
⟨ok_B14_0108.original (by decide +kernel),
⟨ok_B14_0109.original (by decide +kernel),
ok_B14_0110.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B14_0111.original (by decide +kernel),
ok_B14_0112.original (by decide +kernel)⟩,
⟨ok_B14_0113.original (by decide +kernel),
ok_B14_0114.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0115.original (by decide +kernel),
ok_B14_0116.original (by decide +kernel)⟩,
⟨ok_B14_0117.original (by decide +kernel),
⟨ok_B14_0118.original (by decide +kernel),
ok_B14_0119.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0120.original (by decide +kernel),
ok_B14_0121.original (by decide +kernel)⟩,
⟨ok_B14_0122.original (by decide +kernel),
ok_B14_0123.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0124.original (by decide +kernel),
ok_B14_0125.original (by decide +kernel)⟩,
⟨ok_B14_0126.original (by decide +kernel),
⟨ok_B14_0127.original (by decide +kernel),
ok_B14_0128.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0129.original (by decide +kernel),
ok_B14_0130.original (by decide +kernel)⟩,
⟨ok_B14_0131.original (by decide +kernel),
ok_B14_0132.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0133.original (by decide +kernel),
ok_B14_0134.original (by decide +kernel)⟩,
⟨ok_B14_0135.original (by decide +kernel),
⟨ok_B14_0136.original (by decide +kernel),
ok_B14_0137.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0138.original (by decide +kernel),
ok_B14_0139.original (by decide +kernel)⟩,
⟨ok_B14_0140.original (by decide +kernel),
ok_B14_0141.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0142.original (by decide +kernel),
ok_B14_0143.original (by decide +kernel)⟩,
⟨ok_B14_0144.original (by decide +kernel),
⟨ok_B14_0145.original (by decide +kernel),
ok_B14_0146.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
