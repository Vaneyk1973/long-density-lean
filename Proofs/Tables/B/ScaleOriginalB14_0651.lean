import ScaleWeights
import ScaleLeafB14_0651
import ScaleLeafB14_0654
import ScaleLeafB14_0657
import ScaleLeafB14_0660
import ScaleLeafB14_0663
import ScaleLeafB14_0666
import ScaleLeafB14_0669
import ScaleLeafB14_0672
import ScaleLeafB14_0675
import ScaleLeafB14_0678
import ScaleLeafB14_0681
import ScaleLeafB14_0684
import ScaleLeafB14_0687
import ScaleLeafB14_0690
import ScaleLeafB14_0693
import ScaleLeafB14_0696
import ScaleLeafB14_0699
import ScaleLeafB14_0702
import ScaleLeafB14_0705
import ScaleLeafB14_0708
import ScaleLeafB14_0711
import ScaleLeafB15_0000
import ScaleLeafB15_0005
import ScaleLeafB15_0010
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B14_0651 :
((((((p_B14_0651.Original ∧
p_B14_0652.Original) ∧
(p_B14_0653.Original ∧
p_B14_0654.Original)) ∧
((p_B14_0655.Original ∧
p_B14_0656.Original) ∧
(p_B14_0657.Original ∧
(p_B14_0658.Original ∧
p_B14_0659.Original)))) ∧
(((p_B14_0660.Original ∧
p_B14_0661.Original) ∧
(p_B14_0662.Original ∧
(p_B14_0663.Original ∧
p_B14_0664.Original))) ∧
((p_B14_0665.Original ∧
p_B14_0666.Original) ∧
(p_B14_0667.Original ∧
(p_B14_0668.Original ∧
p_B14_0669.Original))))) ∧
((((p_B14_0670.Original ∧
p_B14_0671.Original) ∧
(p_B14_0672.Original ∧
p_B14_0673.Original)) ∧
((p_B14_0674.Original ∧
p_B14_0675.Original) ∧
(p_B14_0676.Original ∧
(p_B14_0677.Original ∧
p_B14_0678.Original)))) ∧
(((p_B14_0679.Original ∧
p_B14_0680.Original) ∧
(p_B14_0681.Original ∧
(p_B14_0682.Original ∧
p_B14_0683.Original))) ∧
((p_B14_0684.Original ∧
p_B14_0685.Original) ∧
(p_B14_0686.Original ∧
(p_B14_0687.Original ∧
p_B14_0688.Original)))))) ∧
(((((p_B14_0689.Original ∧
p_B14_0690.Original) ∧
(p_B14_0691.Original ∧
p_B14_0692.Original)) ∧
((p_B14_0693.Original ∧
p_B14_0694.Original) ∧
(p_B14_0695.Original ∧
(p_B14_0696.Original ∧
p_B14_0697.Original)))) ∧
(((p_B14_0698.Original ∧
p_B14_0699.Original) ∧
(p_B14_0700.Original ∧
(p_B14_0701.Original ∧
p_B14_0702.Original))) ∧
((p_B14_0703.Original ∧
p_B14_0704.Original) ∧
(p_B14_0705.Original ∧
(p_B14_0706.Original ∧
p_B14_0707.Original))))) ∧
((((p_B14_0708.Original ∧
p_B14_0709.Original) ∧
(p_B14_0710.Original ∧
p_B14_0711.Original)) ∧
((p_B15_0000.Original ∧
p_B15_0001.Original) ∧
(p_B15_0002.Original ∧
(p_B15_0003.Original ∧
p_B15_0004.Original)))) ∧
(((p_B15_0005.Original ∧
p_B15_0006.Original) ∧
(p_B15_0007.Original ∧
(p_B15_0008.Original ∧
p_B15_0009.Original))) ∧
((p_B15_0010.Original ∧
p_B15_0011.Original) ∧
(p_B15_0012.Original ∧
(p_B15_0013.Original ∧
p_B15_0014.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B14_0651.original (by decide +kernel),
ok_B14_0652.original (by decide +kernel)⟩,
⟨ok_B14_0653.original (by decide +kernel),
ok_B14_0654.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0655.original (by decide +kernel),
ok_B14_0656.original (by decide +kernel)⟩,
⟨ok_B14_0657.original (by decide +kernel),
⟨ok_B14_0658.original (by decide +kernel),
ok_B14_0659.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0660.original (by decide +kernel),
ok_B14_0661.original (by decide +kernel)⟩,
⟨ok_B14_0662.original (by decide +kernel),
⟨ok_B14_0663.original (by decide +kernel),
ok_B14_0664.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B14_0665.original (by decide +kernel),
ok_B14_0666.original (by decide +kernel)⟩,
⟨ok_B14_0667.original (by decide +kernel),
⟨ok_B14_0668.original (by decide +kernel),
ok_B14_0669.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0670.original (by decide +kernel),
ok_B14_0671.original (by decide +kernel)⟩,
⟨ok_B14_0672.original (by decide +kernel),
ok_B14_0673.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0674.original (by decide +kernel),
ok_B14_0675.original (by decide +kernel)⟩,
⟨ok_B14_0676.original (by decide +kernel),
⟨ok_B14_0677.original (by decide +kernel),
ok_B14_0678.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0679.original (by decide +kernel),
ok_B14_0680.original (by decide +kernel)⟩,
⟨ok_B14_0681.original (by decide +kernel),
⟨ok_B14_0682.original (by decide +kernel),
ok_B14_0683.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B14_0684.original (by decide +kernel),
ok_B14_0685.original (by decide +kernel)⟩,
⟨ok_B14_0686.original (by decide +kernel),
⟨ok_B14_0687.original (by decide +kernel),
ok_B14_0688.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B14_0689.original (by decide +kernel),
ok_B14_0690.original (by decide +kernel)⟩,
⟨ok_B14_0691.original (by decide +kernel),
ok_B14_0692.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0693.original (by decide +kernel),
ok_B14_0694.original (by decide +kernel)⟩,
⟨ok_B14_0695.original (by decide +kernel),
⟨ok_B14_0696.original (by decide +kernel),
ok_B14_0697.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0698.original (by decide +kernel),
ok_B14_0699.original (by decide +kernel)⟩,
⟨ok_B14_0700.original (by decide +kernel),
⟨ok_B14_0701.original (by decide +kernel),
ok_B14_0702.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B14_0703.original (by decide +kernel),
ok_B14_0704.original (by decide +kernel)⟩,
⟨ok_B14_0705.original (by decide +kernel),
⟨ok_B14_0706.original (by decide +kernel),
ok_B14_0707.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0708.original (by decide +kernel),
ok_B14_0709.original (by decide +kernel)⟩,
⟨ok_B14_0710.original (by decide +kernel),
ok_B14_0711.original (by decide +kernel)⟩⟩,
⟨⟨ok_B15_0000.original (by decide +kernel),
ok_B15_0001.original (by decide +kernel)⟩,
⟨ok_B15_0002.original (by decide +kernel),
⟨ok_B15_0003.original (by decide +kernel),
ok_B15_0004.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B15_0005.original (by decide +kernel),
ok_B15_0006.original (by decide +kernel)⟩,
⟨ok_B15_0007.original (by decide +kernel),
⟨ok_B15_0008.original (by decide +kernel),
ok_B15_0009.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0010.original (by decide +kernel),
ok_B15_0011.original (by decide +kernel)⟩,
⟨ok_B15_0012.original (by decide +kernel),
⟨ok_B15_0013.original (by decide +kernel),
ok_B15_0014.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
