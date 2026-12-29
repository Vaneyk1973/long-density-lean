import ScaleWeights
import ScaleLeafB13_0248
import ScaleLeafB13_0252
import ScaleLeafB13_0256
import ScaleLeafB13_0260
import ScaleLeafB13_0264
import ScaleLeafB13_0268
import ScaleLeafB13_0272
import ScaleLeafB13_0276
import ScaleLeafB13_0280
import ScaleLeafB13_0284
import ScaleLeafB13_0288
import ScaleLeafB13_0292
import ScaleLeafB13_0296
import ScaleLeafB13_0300
import ScaleLeafB13_0304
import ScaleLeafB13_0308
import ScaleLeafB13_0312
import ScaleLeafB13_0316
import ScaleLeafB13_0320
import ScaleLeafB13_0324
import ScaleLeafB13_0328
import ScaleLeafB13_0332
import ScaleLeafB13_0336
import ScaleLeafB13_0340
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B13_0248 :
((((((p_B13_0248.Original ∧
(p_B13_0249.Original ∧
p_B13_0250.Original)) ∧
(p_B13_0251.Original ∧
(p_B13_0252.Original ∧
p_B13_0253.Original))) ∧
((p_B13_0254.Original ∧
(p_B13_0255.Original ∧
p_B13_0256.Original)) ∧
(p_B13_0257.Original ∧
(p_B13_0258.Original ∧
p_B13_0259.Original)))) ∧
(((p_B13_0260.Original ∧
(p_B13_0261.Original ∧
p_B13_0262.Original)) ∧
(p_B13_0263.Original ∧
(p_B13_0264.Original ∧
p_B13_0265.Original))) ∧
((p_B13_0266.Original ∧
(p_B13_0267.Original ∧
p_B13_0268.Original)) ∧
(p_B13_0269.Original ∧
(p_B13_0270.Original ∧
p_B13_0271.Original))))) ∧
((((p_B13_0272.Original ∧
(p_B13_0273.Original ∧
p_B13_0274.Original)) ∧
(p_B13_0275.Original ∧
(p_B13_0276.Original ∧
p_B13_0277.Original))) ∧
((p_B13_0278.Original ∧
(p_B13_0279.Original ∧
p_B13_0280.Original)) ∧
(p_B13_0281.Original ∧
(p_B13_0282.Original ∧
p_B13_0283.Original)))) ∧
(((p_B13_0284.Original ∧
(p_B13_0285.Original ∧
p_B13_0286.Original)) ∧
(p_B13_0287.Original ∧
(p_B13_0288.Original ∧
p_B13_0289.Original))) ∧
((p_B13_0290.Original ∧
(p_B13_0291.Original ∧
p_B13_0292.Original)) ∧
(p_B13_0293.Original ∧
(p_B13_0294.Original ∧
p_B13_0295.Original)))))) ∧
(((((p_B13_0296.Original ∧
(p_B13_0297.Original ∧
p_B13_0298.Original)) ∧
(p_B13_0299.Original ∧
(p_B13_0300.Original ∧
p_B13_0301.Original))) ∧
((p_B13_0302.Original ∧
(p_B13_0303.Original ∧
p_B13_0304.Original)) ∧
(p_B13_0305.Original ∧
(p_B13_0306.Original ∧
p_B13_0307.Original)))) ∧
(((p_B13_0308.Original ∧
(p_B13_0309.Original ∧
p_B13_0310.Original)) ∧
(p_B13_0311.Original ∧
(p_B13_0312.Original ∧
p_B13_0313.Original))) ∧
((p_B13_0314.Original ∧
(p_B13_0315.Original ∧
p_B13_0316.Original)) ∧
(p_B13_0317.Original ∧
(p_B13_0318.Original ∧
p_B13_0319.Original))))) ∧
((((p_B13_0320.Original ∧
(p_B13_0321.Original ∧
p_B13_0322.Original)) ∧
(p_B13_0323.Original ∧
(p_B13_0324.Original ∧
p_B13_0325.Original))) ∧
((p_B13_0326.Original ∧
(p_B13_0327.Original ∧
p_B13_0328.Original)) ∧
(p_B13_0329.Original ∧
(p_B13_0330.Original ∧
p_B13_0331.Original)))) ∧
(((p_B13_0332.Original ∧
(p_B13_0333.Original ∧
p_B13_0334.Original)) ∧
(p_B13_0335.Original ∧
(p_B13_0336.Original ∧
p_B13_0337.Original))) ∧
((p_B13_0338.Original ∧
(p_B13_0339.Original ∧
p_B13_0340.Original)) ∧
(p_B13_0341.Original ∧
(p_B13_0342.Original ∧
p_B13_0343.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B13_0248.original (by decide +kernel),
⟨ok_B13_0249.original (by decide +kernel),
ok_B13_0250.original (by decide +kernel)⟩⟩,
⟨ok_B13_0251.original (by decide +kernel),
⟨ok_B13_0252.original (by decide +kernel),
ok_B13_0253.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0254.original (by decide +kernel),
⟨ok_B13_0255.original (by decide +kernel),
ok_B13_0256.original (by decide +kernel)⟩⟩,
⟨ok_B13_0257.original (by decide +kernel),
⟨ok_B13_0258.original (by decide +kernel),
ok_B13_0259.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0260.original (by decide +kernel),
⟨ok_B13_0261.original (by decide +kernel),
ok_B13_0262.original (by decide +kernel)⟩⟩,
⟨ok_B13_0263.original (by decide +kernel),
⟨ok_B13_0264.original (by decide +kernel),
ok_B13_0265.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0266.original (by decide +kernel),
⟨ok_B13_0267.original (by decide +kernel),
ok_B13_0268.original (by decide +kernel)⟩⟩,
⟨ok_B13_0269.original (by decide +kernel),
⟨ok_B13_0270.original (by decide +kernel),
ok_B13_0271.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B13_0272.original (by decide +kernel),
⟨ok_B13_0273.original (by decide +kernel),
ok_B13_0274.original (by decide +kernel)⟩⟩,
⟨ok_B13_0275.original (by decide +kernel),
⟨ok_B13_0276.original (by decide +kernel),
ok_B13_0277.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0278.original (by decide +kernel),
⟨ok_B13_0279.original (by decide +kernel),
ok_B13_0280.original (by decide +kernel)⟩⟩,
⟨ok_B13_0281.original (by decide +kernel),
⟨ok_B13_0282.original (by decide +kernel),
ok_B13_0283.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0284.original (by decide +kernel),
⟨ok_B13_0285.original (by decide +kernel),
ok_B13_0286.original (by decide +kernel)⟩⟩,
⟨ok_B13_0287.original (by decide +kernel),
⟨ok_B13_0288.original (by decide +kernel),
ok_B13_0289.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0290.original (by decide +kernel),
⟨ok_B13_0291.original (by decide +kernel),
ok_B13_0292.original (by decide +kernel)⟩⟩,
⟨ok_B13_0293.original (by decide +kernel),
⟨ok_B13_0294.original (by decide +kernel),
ok_B13_0295.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B13_0296.original (by decide +kernel),
⟨ok_B13_0297.original (by decide +kernel),
ok_B13_0298.original (by decide +kernel)⟩⟩,
⟨ok_B13_0299.original (by decide +kernel),
⟨ok_B13_0300.original (by decide +kernel),
ok_B13_0301.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0302.original (by decide +kernel),
⟨ok_B13_0303.original (by decide +kernel),
ok_B13_0304.original (by decide +kernel)⟩⟩,
⟨ok_B13_0305.original (by decide +kernel),
⟨ok_B13_0306.original (by decide +kernel),
ok_B13_0307.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0308.original (by decide +kernel),
⟨ok_B13_0309.original (by decide +kernel),
ok_B13_0310.original (by decide +kernel)⟩⟩,
⟨ok_B13_0311.original (by decide +kernel),
⟨ok_B13_0312.original (by decide +kernel),
ok_B13_0313.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0314.original (by decide +kernel),
⟨ok_B13_0315.original (by decide +kernel),
ok_B13_0316.original (by decide +kernel)⟩⟩,
⟨ok_B13_0317.original (by decide +kernel),
⟨ok_B13_0318.original (by decide +kernel),
ok_B13_0319.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B13_0320.original (by decide +kernel),
⟨ok_B13_0321.original (by decide +kernel),
ok_B13_0322.original (by decide +kernel)⟩⟩,
⟨ok_B13_0323.original (by decide +kernel),
⟨ok_B13_0324.original (by decide +kernel),
ok_B13_0325.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0326.original (by decide +kernel),
⟨ok_B13_0327.original (by decide +kernel),
ok_B13_0328.original (by decide +kernel)⟩⟩,
⟨ok_B13_0329.original (by decide +kernel),
⟨ok_B13_0330.original (by decide +kernel),
ok_B13_0331.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0332.original (by decide +kernel),
⟨ok_B13_0333.original (by decide +kernel),
ok_B13_0334.original (by decide +kernel)⟩⟩,
⟨ok_B13_0335.original (by decide +kernel),
⟨ok_B13_0336.original (by decide +kernel),
ok_B13_0337.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0338.original (by decide +kernel),
⟨ok_B13_0339.original (by decide +kernel),
ok_B13_0340.original (by decide +kernel)⟩⟩,
⟨ok_B13_0341.original (by decide +kernel),
⟨ok_B13_0342.original (by decide +kernel),
ok_B13_0343.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
