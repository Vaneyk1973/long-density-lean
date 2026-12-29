import ScaleWeights
import ScaleLeafB14_0219
import ScaleLeafB14_0222
import ScaleLeafB14_0225
import ScaleLeafB14_0228
import ScaleLeafB14_0231
import ScaleLeafB14_0234
import ScaleLeafB14_0237
import ScaleLeafB14_0240
import ScaleLeafB14_0243
import ScaleLeafB14_0246
import ScaleLeafB14_0249
import ScaleLeafB14_0252
import ScaleLeafB14_0255
import ScaleLeafB14_0258
import ScaleLeafB14_0261
import ScaleLeafB14_0264
import ScaleLeafB14_0267
import ScaleLeafB14_0270
import ScaleLeafB14_0273
import ScaleLeafB14_0276
import ScaleLeafB14_0279
import ScaleLeafB14_0282
import ScaleLeafB14_0285
import ScaleLeafB14_0288
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B14_0219 :
((((((p_B14_0219.Original ∧
p_B14_0220.Original) ∧
(p_B14_0221.Original ∧
p_B14_0222.Original)) ∧
((p_B14_0223.Original ∧
p_B14_0224.Original) ∧
(p_B14_0225.Original ∧
(p_B14_0226.Original ∧
p_B14_0227.Original)))) ∧
(((p_B14_0228.Original ∧
p_B14_0229.Original) ∧
(p_B14_0230.Original ∧
p_B14_0231.Original)) ∧
((p_B14_0232.Original ∧
p_B14_0233.Original) ∧
(p_B14_0234.Original ∧
(p_B14_0235.Original ∧
p_B14_0236.Original))))) ∧
((((p_B14_0237.Original ∧
p_B14_0238.Original) ∧
(p_B14_0239.Original ∧
p_B14_0240.Original)) ∧
((p_B14_0241.Original ∧
p_B14_0242.Original) ∧
(p_B14_0243.Original ∧
(p_B14_0244.Original ∧
p_B14_0245.Original)))) ∧
(((p_B14_0246.Original ∧
p_B14_0247.Original) ∧
(p_B14_0248.Original ∧
p_B14_0249.Original)) ∧
((p_B14_0250.Original ∧
p_B14_0251.Original) ∧
(p_B14_0252.Original ∧
(p_B14_0253.Original ∧
p_B14_0254.Original)))))) ∧
(((((p_B14_0255.Original ∧
p_B14_0256.Original) ∧
(p_B14_0257.Original ∧
p_B14_0258.Original)) ∧
((p_B14_0259.Original ∧
p_B14_0260.Original) ∧
(p_B14_0261.Original ∧
(p_B14_0262.Original ∧
p_B14_0263.Original)))) ∧
(((p_B14_0264.Original ∧
p_B14_0265.Original) ∧
(p_B14_0266.Original ∧
p_B14_0267.Original)) ∧
((p_B14_0268.Original ∧
p_B14_0269.Original) ∧
(p_B14_0270.Original ∧
(p_B14_0271.Original ∧
p_B14_0272.Original))))) ∧
((((p_B14_0273.Original ∧
p_B14_0274.Original) ∧
(p_B14_0275.Original ∧
p_B14_0276.Original)) ∧
((p_B14_0277.Original ∧
p_B14_0278.Original) ∧
(p_B14_0279.Original ∧
(p_B14_0280.Original ∧
p_B14_0281.Original)))) ∧
(((p_B14_0282.Original ∧
p_B14_0283.Original) ∧
(p_B14_0284.Original ∧
p_B14_0285.Original)) ∧
((p_B14_0286.Original ∧
p_B14_0287.Original) ∧
(p_B14_0288.Original ∧
(p_B14_0289.Original ∧
p_B14_0290.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B14_0219.original (by decide +kernel),
ok_B14_0220.original (by decide +kernel)⟩,
⟨ok_B14_0221.original (by decide +kernel),
ok_B14_0222.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0223.original (by decide +kernel),
ok_B14_0224.original (by decide +kernel)⟩,
⟨ok_B14_0225.original (by decide +kernel),
⟨ok_B14_0226.original (by decide +kernel),
ok_B14_0227.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0228.original (by decide +kernel),
ok_B14_0229.original (by decide +kernel)⟩,
⟨ok_B14_0230.original (by decide +kernel),
ok_B14_0231.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0232.original (by decide +kernel),
ok_B14_0233.original (by decide +kernel)⟩,
⟨ok_B14_0234.original (by decide +kernel),
⟨ok_B14_0235.original (by decide +kernel),
ok_B14_0236.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0237.original (by decide +kernel),
ok_B14_0238.original (by decide +kernel)⟩,
⟨ok_B14_0239.original (by decide +kernel),
ok_B14_0240.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0241.original (by decide +kernel),
ok_B14_0242.original (by decide +kernel)⟩,
⟨ok_B14_0243.original (by decide +kernel),
⟨ok_B14_0244.original (by decide +kernel),
ok_B14_0245.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0246.original (by decide +kernel),
ok_B14_0247.original (by decide +kernel)⟩,
⟨ok_B14_0248.original (by decide +kernel),
ok_B14_0249.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0250.original (by decide +kernel),
ok_B14_0251.original (by decide +kernel)⟩,
⟨ok_B14_0252.original (by decide +kernel),
⟨ok_B14_0253.original (by decide +kernel),
ok_B14_0254.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B14_0255.original (by decide +kernel),
ok_B14_0256.original (by decide +kernel)⟩,
⟨ok_B14_0257.original (by decide +kernel),
ok_B14_0258.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0259.original (by decide +kernel),
ok_B14_0260.original (by decide +kernel)⟩,
⟨ok_B14_0261.original (by decide +kernel),
⟨ok_B14_0262.original (by decide +kernel),
ok_B14_0263.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0264.original (by decide +kernel),
ok_B14_0265.original (by decide +kernel)⟩,
⟨ok_B14_0266.original (by decide +kernel),
ok_B14_0267.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0268.original (by decide +kernel),
ok_B14_0269.original (by decide +kernel)⟩,
⟨ok_B14_0270.original (by decide +kernel),
⟨ok_B14_0271.original (by decide +kernel),
ok_B14_0272.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0273.original (by decide +kernel),
ok_B14_0274.original (by decide +kernel)⟩,
⟨ok_B14_0275.original (by decide +kernel),
ok_B14_0276.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0277.original (by decide +kernel),
ok_B14_0278.original (by decide +kernel)⟩,
⟨ok_B14_0279.original (by decide +kernel),
⟨ok_B14_0280.original (by decide +kernel),
ok_B14_0281.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0282.original (by decide +kernel),
ok_B14_0283.original (by decide +kernel)⟩,
⟨ok_B14_0284.original (by decide +kernel),
ok_B14_0285.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0286.original (by decide +kernel),
ok_B14_0287.original (by decide +kernel)⟩,
⟨ok_B14_0288.original (by decide +kernel),
⟨ok_B14_0289.original (by decide +kernel),
ok_B14_0290.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
