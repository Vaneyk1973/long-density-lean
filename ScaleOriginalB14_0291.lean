import ScaleWeights
import ScaleLeafB14_0291
import ScaleLeafB14_0294
import ScaleLeafB14_0297
import ScaleLeafB14_0300
import ScaleLeafB14_0303
import ScaleLeafB14_0306
import ScaleLeafB14_0309
import ScaleLeafB14_0312
import ScaleLeafB14_0315
import ScaleLeafB14_0318
import ScaleLeafB14_0321
import ScaleLeafB14_0324
import ScaleLeafB14_0327
import ScaleLeafB14_0330
import ScaleLeafB14_0333
import ScaleLeafB14_0336
import ScaleLeafB14_0339
import ScaleLeafB14_0342
import ScaleLeafB14_0345
import ScaleLeafB14_0348
import ScaleLeafB14_0351
import ScaleLeafB14_0354
import ScaleLeafB14_0357
import ScaleLeafB14_0360
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B14_0291 :
((((((p_B14_0291.Original ∧
p_B14_0292.Original) ∧
(p_B14_0293.Original ∧
p_B14_0294.Original)) ∧
((p_B14_0295.Original ∧
p_B14_0296.Original) ∧
(p_B14_0297.Original ∧
(p_B14_0298.Original ∧
p_B14_0299.Original)))) ∧
(((p_B14_0300.Original ∧
p_B14_0301.Original) ∧
(p_B14_0302.Original ∧
p_B14_0303.Original)) ∧
((p_B14_0304.Original ∧
p_B14_0305.Original) ∧
(p_B14_0306.Original ∧
(p_B14_0307.Original ∧
p_B14_0308.Original))))) ∧
((((p_B14_0309.Original ∧
p_B14_0310.Original) ∧
(p_B14_0311.Original ∧
p_B14_0312.Original)) ∧
((p_B14_0313.Original ∧
p_B14_0314.Original) ∧
(p_B14_0315.Original ∧
(p_B14_0316.Original ∧
p_B14_0317.Original)))) ∧
(((p_B14_0318.Original ∧
p_B14_0319.Original) ∧
(p_B14_0320.Original ∧
p_B14_0321.Original)) ∧
((p_B14_0322.Original ∧
p_B14_0323.Original) ∧
(p_B14_0324.Original ∧
(p_B14_0325.Original ∧
p_B14_0326.Original)))))) ∧
(((((p_B14_0327.Original ∧
p_B14_0328.Original) ∧
(p_B14_0329.Original ∧
p_B14_0330.Original)) ∧
((p_B14_0331.Original ∧
p_B14_0332.Original) ∧
(p_B14_0333.Original ∧
(p_B14_0334.Original ∧
p_B14_0335.Original)))) ∧
(((p_B14_0336.Original ∧
p_B14_0337.Original) ∧
(p_B14_0338.Original ∧
p_B14_0339.Original)) ∧
((p_B14_0340.Original ∧
p_B14_0341.Original) ∧
(p_B14_0342.Original ∧
(p_B14_0343.Original ∧
p_B14_0344.Original))))) ∧
((((p_B14_0345.Original ∧
p_B14_0346.Original) ∧
(p_B14_0347.Original ∧
p_B14_0348.Original)) ∧
((p_B14_0349.Original ∧
p_B14_0350.Original) ∧
(p_B14_0351.Original ∧
(p_B14_0352.Original ∧
p_B14_0353.Original)))) ∧
(((p_B14_0354.Original ∧
p_B14_0355.Original) ∧
(p_B14_0356.Original ∧
p_B14_0357.Original)) ∧
((p_B14_0358.Original ∧
p_B14_0359.Original) ∧
(p_B14_0360.Original ∧
(p_B14_0361.Original ∧
p_B14_0362.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B14_0291.original (by decide +kernel),
ok_B14_0292.original (by decide +kernel)⟩,
⟨ok_B14_0293.original (by decide +kernel),
ok_B14_0294.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0295.original (by decide +kernel),
ok_B14_0296.original (by decide +kernel)⟩,
⟨ok_B14_0297.original (by decide +kernel),
⟨ok_B14_0298.original (by decide +kernel),
ok_B14_0299.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0300.original (by decide +kernel),
ok_B14_0301.original (by decide +kernel)⟩,
⟨ok_B14_0302.original (by decide +kernel),
ok_B14_0303.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0304.original (by decide +kernel),
ok_B14_0305.original (by decide +kernel)⟩,
⟨ok_B14_0306.original (by decide +kernel),
⟨ok_B14_0307.original (by decide +kernel),
ok_B14_0308.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0309.original (by decide +kernel),
ok_B14_0310.original (by decide +kernel)⟩,
⟨ok_B14_0311.original (by decide +kernel),
ok_B14_0312.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0313.original (by decide +kernel),
ok_B14_0314.original (by decide +kernel)⟩,
⟨ok_B14_0315.original (by decide +kernel),
⟨ok_B14_0316.original (by decide +kernel),
ok_B14_0317.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0318.original (by decide +kernel),
ok_B14_0319.original (by decide +kernel)⟩,
⟨ok_B14_0320.original (by decide +kernel),
ok_B14_0321.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0322.original (by decide +kernel),
ok_B14_0323.original (by decide +kernel)⟩,
⟨ok_B14_0324.original (by decide +kernel),
⟨ok_B14_0325.original (by decide +kernel),
ok_B14_0326.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B14_0327.original (by decide +kernel),
ok_B14_0328.original (by decide +kernel)⟩,
⟨ok_B14_0329.original (by decide +kernel),
ok_B14_0330.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0331.original (by decide +kernel),
ok_B14_0332.original (by decide +kernel)⟩,
⟨ok_B14_0333.original (by decide +kernel),
⟨ok_B14_0334.original (by decide +kernel),
ok_B14_0335.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0336.original (by decide +kernel),
ok_B14_0337.original (by decide +kernel)⟩,
⟨ok_B14_0338.original (by decide +kernel),
ok_B14_0339.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0340.original (by decide +kernel),
ok_B14_0341.original (by decide +kernel)⟩,
⟨ok_B14_0342.original (by decide +kernel),
⟨ok_B14_0343.original (by decide +kernel),
ok_B14_0344.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0345.original (by decide +kernel),
ok_B14_0346.original (by decide +kernel)⟩,
⟨ok_B14_0347.original (by decide +kernel),
ok_B14_0348.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0349.original (by decide +kernel),
ok_B14_0350.original (by decide +kernel)⟩,
⟨ok_B14_0351.original (by decide +kernel),
⟨ok_B14_0352.original (by decide +kernel),
ok_B14_0353.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0354.original (by decide +kernel),
ok_B14_0355.original (by decide +kernel)⟩,
⟨ok_B14_0356.original (by decide +kernel),
ok_B14_0357.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0358.original (by decide +kernel),
ok_B14_0359.original (by decide +kernel)⟩,
⟨ok_B14_0360.original (by decide +kernel),
⟨ok_B14_0361.original (by decide +kernel),
ok_B14_0362.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
