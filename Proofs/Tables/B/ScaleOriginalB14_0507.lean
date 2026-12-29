import ScaleWeights
import ScaleLeafB14_0507
import ScaleLeafB14_0510
import ScaleLeafB14_0513
import ScaleLeafB14_0516
import ScaleLeafB14_0519
import ScaleLeafB14_0522
import ScaleLeafB14_0525
import ScaleLeafB14_0528
import ScaleLeafB14_0531
import ScaleLeafB14_0534
import ScaleLeafB14_0537
import ScaleLeafB14_0540
import ScaleLeafB14_0543
import ScaleLeafB14_0546
import ScaleLeafB14_0549
import ScaleLeafB14_0552
import ScaleLeafB14_0555
import ScaleLeafB14_0558
import ScaleLeafB14_0561
import ScaleLeafB14_0564
import ScaleLeafB14_0567
import ScaleLeafB14_0570
import ScaleLeafB14_0573
import ScaleLeafB14_0576
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B14_0507 :
((((((p_B14_0507.Original ∧
p_B14_0508.Original) ∧
(p_B14_0509.Original ∧
p_B14_0510.Original)) ∧
((p_B14_0511.Original ∧
p_B14_0512.Original) ∧
(p_B14_0513.Original ∧
(p_B14_0514.Original ∧
p_B14_0515.Original)))) ∧
(((p_B14_0516.Original ∧
p_B14_0517.Original) ∧
(p_B14_0518.Original ∧
p_B14_0519.Original)) ∧
((p_B14_0520.Original ∧
p_B14_0521.Original) ∧
(p_B14_0522.Original ∧
(p_B14_0523.Original ∧
p_B14_0524.Original))))) ∧
((((p_B14_0525.Original ∧
p_B14_0526.Original) ∧
(p_B14_0527.Original ∧
p_B14_0528.Original)) ∧
((p_B14_0529.Original ∧
p_B14_0530.Original) ∧
(p_B14_0531.Original ∧
(p_B14_0532.Original ∧
p_B14_0533.Original)))) ∧
(((p_B14_0534.Original ∧
p_B14_0535.Original) ∧
(p_B14_0536.Original ∧
p_B14_0537.Original)) ∧
((p_B14_0538.Original ∧
p_B14_0539.Original) ∧
(p_B14_0540.Original ∧
(p_B14_0541.Original ∧
p_B14_0542.Original)))))) ∧
(((((p_B14_0543.Original ∧
p_B14_0544.Original) ∧
(p_B14_0545.Original ∧
p_B14_0546.Original)) ∧
((p_B14_0547.Original ∧
p_B14_0548.Original) ∧
(p_B14_0549.Original ∧
(p_B14_0550.Original ∧
p_B14_0551.Original)))) ∧
(((p_B14_0552.Original ∧
p_B14_0553.Original) ∧
(p_B14_0554.Original ∧
p_B14_0555.Original)) ∧
((p_B14_0556.Original ∧
p_B14_0557.Original) ∧
(p_B14_0558.Original ∧
(p_B14_0559.Original ∧
p_B14_0560.Original))))) ∧
((((p_B14_0561.Original ∧
p_B14_0562.Original) ∧
(p_B14_0563.Original ∧
p_B14_0564.Original)) ∧
((p_B14_0565.Original ∧
p_B14_0566.Original) ∧
(p_B14_0567.Original ∧
(p_B14_0568.Original ∧
p_B14_0569.Original)))) ∧
(((p_B14_0570.Original ∧
p_B14_0571.Original) ∧
(p_B14_0572.Original ∧
p_B14_0573.Original)) ∧
((p_B14_0574.Original ∧
p_B14_0575.Original) ∧
(p_B14_0576.Original ∧
(p_B14_0577.Original ∧
p_B14_0578.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B14_0507.original (by decide +kernel),
ok_B14_0508.original (by decide +kernel)⟩,
⟨ok_B14_0509.original (by decide +kernel),
ok_B14_0510.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0511.original (by decide +kernel),
ok_B14_0512.original (by decide +kernel)⟩,
⟨ok_B14_0513.original (by decide +kernel),
⟨ok_B14_0514.original (by decide +kernel),
ok_B14_0515.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0516.original (by decide +kernel),
ok_B14_0517.original (by decide +kernel)⟩,
⟨ok_B14_0518.original (by decide +kernel),
ok_B14_0519.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0520.original (by decide +kernel),
ok_B14_0521.original (by decide +kernel)⟩,
⟨ok_B14_0522.original (by decide +kernel),
⟨ok_B14_0523.original (by decide +kernel),
ok_B14_0524.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0525.original (by decide +kernel),
ok_B14_0526.original (by decide +kernel)⟩,
⟨ok_B14_0527.original (by decide +kernel),
ok_B14_0528.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0529.original (by decide +kernel),
ok_B14_0530.original (by decide +kernel)⟩,
⟨ok_B14_0531.original (by decide +kernel),
⟨ok_B14_0532.original (by decide +kernel),
ok_B14_0533.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0534.original (by decide +kernel),
ok_B14_0535.original (by decide +kernel)⟩,
⟨ok_B14_0536.original (by decide +kernel),
ok_B14_0537.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0538.original (by decide +kernel),
ok_B14_0539.original (by decide +kernel)⟩,
⟨ok_B14_0540.original (by decide +kernel),
⟨ok_B14_0541.original (by decide +kernel),
ok_B14_0542.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B14_0543.original (by decide +kernel),
ok_B14_0544.original (by decide +kernel)⟩,
⟨ok_B14_0545.original (by decide +kernel),
ok_B14_0546.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0547.original (by decide +kernel),
ok_B14_0548.original (by decide +kernel)⟩,
⟨ok_B14_0549.original (by decide +kernel),
⟨ok_B14_0550.original (by decide +kernel),
ok_B14_0551.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0552.original (by decide +kernel),
ok_B14_0553.original (by decide +kernel)⟩,
⟨ok_B14_0554.original (by decide +kernel),
ok_B14_0555.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0556.original (by decide +kernel),
ok_B14_0557.original (by decide +kernel)⟩,
⟨ok_B14_0558.original (by decide +kernel),
⟨ok_B14_0559.original (by decide +kernel),
ok_B14_0560.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0561.original (by decide +kernel),
ok_B14_0562.original (by decide +kernel)⟩,
⟨ok_B14_0563.original (by decide +kernel),
ok_B14_0564.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0565.original (by decide +kernel),
ok_B14_0566.original (by decide +kernel)⟩,
⟨ok_B14_0567.original (by decide +kernel),
⟨ok_B14_0568.original (by decide +kernel),
ok_B14_0569.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0570.original (by decide +kernel),
ok_B14_0571.original (by decide +kernel)⟩,
⟨ok_B14_0572.original (by decide +kernel),
ok_B14_0573.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0574.original (by decide +kernel),
ok_B14_0575.original (by decide +kernel)⟩,
⟨ok_B14_0576.original (by decide +kernel),
⟨ok_B14_0577.original (by decide +kernel),
ok_B14_0578.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
