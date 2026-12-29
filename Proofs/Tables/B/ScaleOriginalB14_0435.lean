import ScaleWeights
import ScaleLeafB14_0435
import ScaleLeafB14_0438
import ScaleLeafB14_0441
import ScaleLeafB14_0444
import ScaleLeafB14_0447
import ScaleLeafB14_0450
import ScaleLeafB14_0453
import ScaleLeafB14_0456
import ScaleLeafB14_0459
import ScaleLeafB14_0462
import ScaleLeafB14_0465
import ScaleLeafB14_0468
import ScaleLeafB14_0471
import ScaleLeafB14_0474
import ScaleLeafB14_0477
import ScaleLeafB14_0480
import ScaleLeafB14_0483
import ScaleLeafB14_0486
import ScaleLeafB14_0489
import ScaleLeafB14_0492
import ScaleLeafB14_0495
import ScaleLeafB14_0498
import ScaleLeafB14_0501
import ScaleLeafB14_0504
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B14_0435 :
((((((p_B14_0435.Original ∧
p_B14_0436.Original) ∧
(p_B14_0437.Original ∧
p_B14_0438.Original)) ∧
((p_B14_0439.Original ∧
p_B14_0440.Original) ∧
(p_B14_0441.Original ∧
(p_B14_0442.Original ∧
p_B14_0443.Original)))) ∧
(((p_B14_0444.Original ∧
p_B14_0445.Original) ∧
(p_B14_0446.Original ∧
p_B14_0447.Original)) ∧
((p_B14_0448.Original ∧
p_B14_0449.Original) ∧
(p_B14_0450.Original ∧
(p_B14_0451.Original ∧
p_B14_0452.Original))))) ∧
((((p_B14_0453.Original ∧
p_B14_0454.Original) ∧
(p_B14_0455.Original ∧
p_B14_0456.Original)) ∧
((p_B14_0457.Original ∧
p_B14_0458.Original) ∧
(p_B14_0459.Original ∧
(p_B14_0460.Original ∧
p_B14_0461.Original)))) ∧
(((p_B14_0462.Original ∧
p_B14_0463.Original) ∧
(p_B14_0464.Original ∧
p_B14_0465.Original)) ∧
((p_B14_0466.Original ∧
p_B14_0467.Original) ∧
(p_B14_0468.Original ∧
(p_B14_0469.Original ∧
p_B14_0470.Original)))))) ∧
(((((p_B14_0471.Original ∧
p_B14_0472.Original) ∧
(p_B14_0473.Original ∧
p_B14_0474.Original)) ∧
((p_B14_0475.Original ∧
p_B14_0476.Original) ∧
(p_B14_0477.Original ∧
(p_B14_0478.Original ∧
p_B14_0479.Original)))) ∧
(((p_B14_0480.Original ∧
p_B14_0481.Original) ∧
(p_B14_0482.Original ∧
p_B14_0483.Original)) ∧
((p_B14_0484.Original ∧
p_B14_0485.Original) ∧
(p_B14_0486.Original ∧
(p_B14_0487.Original ∧
p_B14_0488.Original))))) ∧
((((p_B14_0489.Original ∧
p_B14_0490.Original) ∧
(p_B14_0491.Original ∧
p_B14_0492.Original)) ∧
((p_B14_0493.Original ∧
p_B14_0494.Original) ∧
(p_B14_0495.Original ∧
(p_B14_0496.Original ∧
p_B14_0497.Original)))) ∧
(((p_B14_0498.Original ∧
p_B14_0499.Original) ∧
(p_B14_0500.Original ∧
p_B14_0501.Original)) ∧
((p_B14_0502.Original ∧
p_B14_0503.Original) ∧
(p_B14_0504.Original ∧
(p_B14_0505.Original ∧
p_B14_0506.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B14_0435.original (by decide +kernel),
ok_B14_0436.original (by decide +kernel)⟩,
⟨ok_B14_0437.original (by decide +kernel),
ok_B14_0438.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0439.original (by decide +kernel),
ok_B14_0440.original (by decide +kernel)⟩,
⟨ok_B14_0441.original (by decide +kernel),
⟨ok_B14_0442.original (by decide +kernel),
ok_B14_0443.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0444.original (by decide +kernel),
ok_B14_0445.original (by decide +kernel)⟩,
⟨ok_B14_0446.original (by decide +kernel),
ok_B14_0447.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0448.original (by decide +kernel),
ok_B14_0449.original (by decide +kernel)⟩,
⟨ok_B14_0450.original (by decide +kernel),
⟨ok_B14_0451.original (by decide +kernel),
ok_B14_0452.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0453.original (by decide +kernel),
ok_B14_0454.original (by decide +kernel)⟩,
⟨ok_B14_0455.original (by decide +kernel),
ok_B14_0456.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0457.original (by decide +kernel),
ok_B14_0458.original (by decide +kernel)⟩,
⟨ok_B14_0459.original (by decide +kernel),
⟨ok_B14_0460.original (by decide +kernel),
ok_B14_0461.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0462.original (by decide +kernel),
ok_B14_0463.original (by decide +kernel)⟩,
⟨ok_B14_0464.original (by decide +kernel),
ok_B14_0465.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0466.original (by decide +kernel),
ok_B14_0467.original (by decide +kernel)⟩,
⟨ok_B14_0468.original (by decide +kernel),
⟨ok_B14_0469.original (by decide +kernel),
ok_B14_0470.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B14_0471.original (by decide +kernel),
ok_B14_0472.original (by decide +kernel)⟩,
⟨ok_B14_0473.original (by decide +kernel),
ok_B14_0474.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0475.original (by decide +kernel),
ok_B14_0476.original (by decide +kernel)⟩,
⟨ok_B14_0477.original (by decide +kernel),
⟨ok_B14_0478.original (by decide +kernel),
ok_B14_0479.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0480.original (by decide +kernel),
ok_B14_0481.original (by decide +kernel)⟩,
⟨ok_B14_0482.original (by decide +kernel),
ok_B14_0483.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0484.original (by decide +kernel),
ok_B14_0485.original (by decide +kernel)⟩,
⟨ok_B14_0486.original (by decide +kernel),
⟨ok_B14_0487.original (by decide +kernel),
ok_B14_0488.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0489.original (by decide +kernel),
ok_B14_0490.original (by decide +kernel)⟩,
⟨ok_B14_0491.original (by decide +kernel),
ok_B14_0492.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0493.original (by decide +kernel),
ok_B14_0494.original (by decide +kernel)⟩,
⟨ok_B14_0495.original (by decide +kernel),
⟨ok_B14_0496.original (by decide +kernel),
ok_B14_0497.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0498.original (by decide +kernel),
ok_B14_0499.original (by decide +kernel)⟩,
⟨ok_B14_0500.original (by decide +kernel),
ok_B14_0501.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0502.original (by decide +kernel),
ok_B14_0503.original (by decide +kernel)⟩,
⟨ok_B14_0504.original (by decide +kernel),
⟨ok_B14_0505.original (by decide +kernel),
ok_B14_0506.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
