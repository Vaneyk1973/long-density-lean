import ScaleWeights
import ScaleLeafB14_0003
import ScaleLeafB14_0006
import ScaleLeafB14_0009
import ScaleLeafB14_0012
import ScaleLeafB14_0015
import ScaleLeafB14_0018
import ScaleLeafB14_0021
import ScaleLeafB14_0024
import ScaleLeafB14_0027
import ScaleLeafB14_0030
import ScaleLeafB14_0033
import ScaleLeafB14_0036
import ScaleLeafB14_0039
import ScaleLeafB14_0042
import ScaleLeafB14_0045
import ScaleLeafB14_0048
import ScaleLeafB14_0051
import ScaleLeafB14_0054
import ScaleLeafB14_0057
import ScaleLeafB14_0060
import ScaleLeafB14_0063
import ScaleLeafB14_0066
import ScaleLeafB14_0069
import ScaleLeafB14_0072
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B14_0003 :
((((((p_B14_0003.Original ∧
p_B14_0004.Original) ∧
(p_B14_0005.Original ∧
p_B14_0006.Original)) ∧
((p_B14_0007.Original ∧
p_B14_0008.Original) ∧
(p_B14_0009.Original ∧
(p_B14_0010.Original ∧
p_B14_0011.Original)))) ∧
(((p_B14_0012.Original ∧
p_B14_0013.Original) ∧
(p_B14_0014.Original ∧
p_B14_0015.Original)) ∧
((p_B14_0016.Original ∧
p_B14_0017.Original) ∧
(p_B14_0018.Original ∧
(p_B14_0019.Original ∧
p_B14_0020.Original))))) ∧
((((p_B14_0021.Original ∧
p_B14_0022.Original) ∧
(p_B14_0023.Original ∧
p_B14_0024.Original)) ∧
((p_B14_0025.Original ∧
p_B14_0026.Original) ∧
(p_B14_0027.Original ∧
(p_B14_0028.Original ∧
p_B14_0029.Original)))) ∧
(((p_B14_0030.Original ∧
p_B14_0031.Original) ∧
(p_B14_0032.Original ∧
p_B14_0033.Original)) ∧
((p_B14_0034.Original ∧
p_B14_0035.Original) ∧
(p_B14_0036.Original ∧
(p_B14_0037.Original ∧
p_B14_0038.Original)))))) ∧
(((((p_B14_0039.Original ∧
p_B14_0040.Original) ∧
(p_B14_0041.Original ∧
p_B14_0042.Original)) ∧
((p_B14_0043.Original ∧
p_B14_0044.Original) ∧
(p_B14_0045.Original ∧
(p_B14_0046.Original ∧
p_B14_0047.Original)))) ∧
(((p_B14_0048.Original ∧
p_B14_0049.Original) ∧
(p_B14_0050.Original ∧
p_B14_0051.Original)) ∧
((p_B14_0052.Original ∧
p_B14_0053.Original) ∧
(p_B14_0054.Original ∧
(p_B14_0055.Original ∧
p_B14_0056.Original))))) ∧
((((p_B14_0057.Original ∧
p_B14_0058.Original) ∧
(p_B14_0059.Original ∧
p_B14_0060.Original)) ∧
((p_B14_0061.Original ∧
p_B14_0062.Original) ∧
(p_B14_0063.Original ∧
(p_B14_0064.Original ∧
p_B14_0065.Original)))) ∧
(((p_B14_0066.Original ∧
p_B14_0067.Original) ∧
(p_B14_0068.Original ∧
p_B14_0069.Original)) ∧
((p_B14_0070.Original ∧
p_B14_0071.Original) ∧
(p_B14_0072.Original ∧
(p_B14_0073.Original ∧
p_B14_0074.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B14_0003.original (by decide +kernel),
ok_B14_0004.original (by decide +kernel)⟩,
⟨ok_B14_0005.original (by decide +kernel),
ok_B14_0006.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0007.original (by decide +kernel),
ok_B14_0008.original (by decide +kernel)⟩,
⟨ok_B14_0009.original (by decide +kernel),
⟨ok_B14_0010.original (by decide +kernel),
ok_B14_0011.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0012.original (by decide +kernel),
ok_B14_0013.original (by decide +kernel)⟩,
⟨ok_B14_0014.original (by decide +kernel),
ok_B14_0015.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0016.original (by decide +kernel),
ok_B14_0017.original (by decide +kernel)⟩,
⟨ok_B14_0018.original (by decide +kernel),
⟨ok_B14_0019.original (by decide +kernel),
ok_B14_0020.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0021.original (by decide +kernel),
ok_B14_0022.original (by decide +kernel)⟩,
⟨ok_B14_0023.original (by decide +kernel),
ok_B14_0024.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0025.original (by decide +kernel),
ok_B14_0026.original (by decide +kernel)⟩,
⟨ok_B14_0027.original (by decide +kernel),
⟨ok_B14_0028.original (by decide +kernel),
ok_B14_0029.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0030.original (by decide +kernel),
ok_B14_0031.original (by decide +kernel)⟩,
⟨ok_B14_0032.original (by decide +kernel),
ok_B14_0033.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0034.original (by decide +kernel),
ok_B14_0035.original (by decide +kernel)⟩,
⟨ok_B14_0036.original (by decide +kernel),
⟨ok_B14_0037.original (by decide +kernel),
ok_B14_0038.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B14_0039.original (by decide +kernel),
ok_B14_0040.original (by decide +kernel)⟩,
⟨ok_B14_0041.original (by decide +kernel),
ok_B14_0042.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0043.original (by decide +kernel),
ok_B14_0044.original (by decide +kernel)⟩,
⟨ok_B14_0045.original (by decide +kernel),
⟨ok_B14_0046.original (by decide +kernel),
ok_B14_0047.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0048.original (by decide +kernel),
ok_B14_0049.original (by decide +kernel)⟩,
⟨ok_B14_0050.original (by decide +kernel),
ok_B14_0051.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0052.original (by decide +kernel),
ok_B14_0053.original (by decide +kernel)⟩,
⟨ok_B14_0054.original (by decide +kernel),
⟨ok_B14_0055.original (by decide +kernel),
ok_B14_0056.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0057.original (by decide +kernel),
ok_B14_0058.original (by decide +kernel)⟩,
⟨ok_B14_0059.original (by decide +kernel),
ok_B14_0060.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0061.original (by decide +kernel),
ok_B14_0062.original (by decide +kernel)⟩,
⟨ok_B14_0063.original (by decide +kernel),
⟨ok_B14_0064.original (by decide +kernel),
ok_B14_0065.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0066.original (by decide +kernel),
ok_B14_0067.original (by decide +kernel)⟩,
⟨ok_B14_0068.original (by decide +kernel),
ok_B14_0069.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0070.original (by decide +kernel),
ok_B14_0071.original (by decide +kernel)⟩,
⟨ok_B14_0072.original (by decide +kernel),
⟨ok_B14_0073.original (by decide +kernel),
ok_B14_0074.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
