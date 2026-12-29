import ScaleWeights
import ScaleLeafB14_0579
import ScaleLeafB14_0582
import ScaleLeafB14_0585
import ScaleLeafB14_0588
import ScaleLeafB14_0591
import ScaleLeafB14_0594
import ScaleLeafB14_0597
import ScaleLeafB14_0600
import ScaleLeafB14_0603
import ScaleLeafB14_0606
import ScaleLeafB14_0609
import ScaleLeafB14_0612
import ScaleLeafB14_0615
import ScaleLeafB14_0618
import ScaleLeafB14_0621
import ScaleLeafB14_0624
import ScaleLeafB14_0627
import ScaleLeafB14_0630
import ScaleLeafB14_0633
import ScaleLeafB14_0636
import ScaleLeafB14_0639
import ScaleLeafB14_0642
import ScaleLeafB14_0645
import ScaleLeafB14_0648
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B14_0579 :
((((((p_B14_0579.Original ∧
p_B14_0580.Original) ∧
(p_B14_0581.Original ∧
p_B14_0582.Original)) ∧
((p_B14_0583.Original ∧
p_B14_0584.Original) ∧
(p_B14_0585.Original ∧
(p_B14_0586.Original ∧
p_B14_0587.Original)))) ∧
(((p_B14_0588.Original ∧
p_B14_0589.Original) ∧
(p_B14_0590.Original ∧
p_B14_0591.Original)) ∧
((p_B14_0592.Original ∧
p_B14_0593.Original) ∧
(p_B14_0594.Original ∧
(p_B14_0595.Original ∧
p_B14_0596.Original))))) ∧
((((p_B14_0597.Original ∧
p_B14_0598.Original) ∧
(p_B14_0599.Original ∧
p_B14_0600.Original)) ∧
((p_B14_0601.Original ∧
p_B14_0602.Original) ∧
(p_B14_0603.Original ∧
(p_B14_0604.Original ∧
p_B14_0605.Original)))) ∧
(((p_B14_0606.Original ∧
p_B14_0607.Original) ∧
(p_B14_0608.Original ∧
p_B14_0609.Original)) ∧
((p_B14_0610.Original ∧
p_B14_0611.Original) ∧
(p_B14_0612.Original ∧
(p_B14_0613.Original ∧
p_B14_0614.Original)))))) ∧
(((((p_B14_0615.Original ∧
p_B14_0616.Original) ∧
(p_B14_0617.Original ∧
p_B14_0618.Original)) ∧
((p_B14_0619.Original ∧
p_B14_0620.Original) ∧
(p_B14_0621.Original ∧
(p_B14_0622.Original ∧
p_B14_0623.Original)))) ∧
(((p_B14_0624.Original ∧
p_B14_0625.Original) ∧
(p_B14_0626.Original ∧
p_B14_0627.Original)) ∧
((p_B14_0628.Original ∧
p_B14_0629.Original) ∧
(p_B14_0630.Original ∧
(p_B14_0631.Original ∧
p_B14_0632.Original))))) ∧
((((p_B14_0633.Original ∧
p_B14_0634.Original) ∧
(p_B14_0635.Original ∧
p_B14_0636.Original)) ∧
((p_B14_0637.Original ∧
p_B14_0638.Original) ∧
(p_B14_0639.Original ∧
(p_B14_0640.Original ∧
p_B14_0641.Original)))) ∧
(((p_B14_0642.Original ∧
p_B14_0643.Original) ∧
(p_B14_0644.Original ∧
p_B14_0645.Original)) ∧
((p_B14_0646.Original ∧
p_B14_0647.Original) ∧
(p_B14_0648.Original ∧
(p_B14_0649.Original ∧
p_B14_0650.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B14_0579.original (by decide +kernel),
ok_B14_0580.original (by decide +kernel)⟩,
⟨ok_B14_0581.original (by decide +kernel),
ok_B14_0582.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0583.original (by decide +kernel),
ok_B14_0584.original (by decide +kernel)⟩,
⟨ok_B14_0585.original (by decide +kernel),
⟨ok_B14_0586.original (by decide +kernel),
ok_B14_0587.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0588.original (by decide +kernel),
ok_B14_0589.original (by decide +kernel)⟩,
⟨ok_B14_0590.original (by decide +kernel),
ok_B14_0591.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0592.original (by decide +kernel),
ok_B14_0593.original (by decide +kernel)⟩,
⟨ok_B14_0594.original (by decide +kernel),
⟨ok_B14_0595.original (by decide +kernel),
ok_B14_0596.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0597.original (by decide +kernel),
ok_B14_0598.original (by decide +kernel)⟩,
⟨ok_B14_0599.original (by decide +kernel),
ok_B14_0600.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0601.original (by decide +kernel),
ok_B14_0602.original (by decide +kernel)⟩,
⟨ok_B14_0603.original (by decide +kernel),
⟨ok_B14_0604.original (by decide +kernel),
ok_B14_0605.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0606.original (by decide +kernel),
ok_B14_0607.original (by decide +kernel)⟩,
⟨ok_B14_0608.original (by decide +kernel),
ok_B14_0609.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0610.original (by decide +kernel),
ok_B14_0611.original (by decide +kernel)⟩,
⟨ok_B14_0612.original (by decide +kernel),
⟨ok_B14_0613.original (by decide +kernel),
ok_B14_0614.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B14_0615.original (by decide +kernel),
ok_B14_0616.original (by decide +kernel)⟩,
⟨ok_B14_0617.original (by decide +kernel),
ok_B14_0618.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0619.original (by decide +kernel),
ok_B14_0620.original (by decide +kernel)⟩,
⟨ok_B14_0621.original (by decide +kernel),
⟨ok_B14_0622.original (by decide +kernel),
ok_B14_0623.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0624.original (by decide +kernel),
ok_B14_0625.original (by decide +kernel)⟩,
⟨ok_B14_0626.original (by decide +kernel),
ok_B14_0627.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0628.original (by decide +kernel),
ok_B14_0629.original (by decide +kernel)⟩,
⟨ok_B14_0630.original (by decide +kernel),
⟨ok_B14_0631.original (by decide +kernel),
ok_B14_0632.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0633.original (by decide +kernel),
ok_B14_0634.original (by decide +kernel)⟩,
⟨ok_B14_0635.original (by decide +kernel),
ok_B14_0636.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0637.original (by decide +kernel),
ok_B14_0638.original (by decide +kernel)⟩,
⟨ok_B14_0639.original (by decide +kernel),
⟨ok_B14_0640.original (by decide +kernel),
ok_B14_0641.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0642.original (by decide +kernel),
ok_B14_0643.original (by decide +kernel)⟩,
⟨ok_B14_0644.original (by decide +kernel),
ok_B14_0645.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0646.original (by decide +kernel),
ok_B14_0647.original (by decide +kernel)⟩,
⟨ok_B14_0648.original (by decide +kernel),
⟨ok_B14_0649.original (by decide +kernel),
ok_B14_0650.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
