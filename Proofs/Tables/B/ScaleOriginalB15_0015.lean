import ScaleWeights
import ScaleLeafB15_0015
import ScaleLeafB15_0020
import ScaleLeafB15_0025
import ScaleLeafB15_0030
import ScaleLeafB15_0035
import ScaleLeafB15_0040
import ScaleLeafB15_0045
import ScaleLeafB15_0050
import ScaleLeafB15_0055
import ScaleLeafB15_0060
import ScaleLeafB15_0065
import ScaleLeafB15_0070
import ScaleLeafB15_0075
import ScaleLeafB15_0080
import ScaleLeafB16_0000
import ScaleLeafB16_0018
import ScaleLeafB16_0036
import ScaleLeafB16_0054
import ScaleLeafB17_0000
import ScaleLeafB18_0000
import ScaleLeafB19_0000
import ScaleLeafC01_0000
import ScaleLeafC02_0000
import ScaleLeafC03_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B15_0015 :
(((((((p_B15_0015.Original ∧
p_B15_0016.Original) ∧
(p_B15_0017.Original ∧
(p_B15_0018.Original ∧
p_B15_0019.Original))) ∧
((p_B15_0020.Original ∧
p_B15_0021.Original) ∧
(p_B15_0022.Original ∧
(p_B15_0023.Original ∧
p_B15_0024.Original)))) ∧
(((p_B15_0025.Original ∧
p_B15_0026.Original) ∧
(p_B15_0027.Original ∧
(p_B15_0028.Original ∧
p_B15_0029.Original))) ∧
((p_B15_0030.Original ∧
p_B15_0031.Original) ∧
(p_B15_0032.Original ∧
(p_B15_0033.Original ∧
p_B15_0034.Original))))) ∧
((((p_B15_0035.Original ∧
p_B15_0036.Original) ∧
(p_B15_0037.Original ∧
(p_B15_0038.Original ∧
p_B15_0039.Original))) ∧
((p_B15_0040.Original ∧
p_B15_0041.Original) ∧
(p_B15_0042.Original ∧
(p_B15_0043.Original ∧
p_B15_0044.Original)))) ∧
(((p_B15_0045.Original ∧
p_B15_0046.Original) ∧
(p_B15_0047.Original ∧
(p_B15_0048.Original ∧
p_B15_0049.Original))) ∧
((p_B15_0050.Original ∧
(p_B15_0051.Original ∧
p_B15_0052.Original)) ∧
(p_B15_0053.Original ∧
(p_B15_0054.Original ∧
p_B15_0055.Original)))))) ∧
(((((p_B15_0056.Original ∧
p_B15_0057.Original) ∧
(p_B15_0058.Original ∧
(p_B15_0059.Original ∧
p_B15_0060.Original))) ∧
((p_B15_0061.Original ∧
p_B15_0062.Original) ∧
(p_B15_0063.Original ∧
(p_B15_0064.Original ∧
p_B15_0065.Original)))) ∧
(((p_B15_0066.Original ∧
p_B15_0067.Original) ∧
(p_B15_0068.Original ∧
(p_B15_0069.Original ∧
p_B15_0070.Original))) ∧
((p_B15_0071.Original ∧
p_B15_0072.Original) ∧
(p_B15_0073.Original ∧
(p_B15_0074.Original ∧
p_B15_0075.Original))))) ∧
((((p_B15_0076.Original ∧
p_B15_0077.Original) ∧
(p_B15_0078.Original ∧
(p_B15_0079.Original ∧
p_B15_0080.Original))) ∧
((p_B15_0081.Original ∧
p_B15_0082.Original) ∧
(p_B15_0083.Original ∧
(p_B16_0000.Original ∧
p_B16_0001.Original)))) ∧
(((p_B16_0002.Original ∧
p_B16_0003.Original) ∧
(p_B16_0004.Original ∧
(p_B16_0005.Original ∧
p_B16_0006.Original))) ∧
((p_B16_0007.Original ∧
(p_B16_0008.Original ∧
p_B16_0009.Original)) ∧
(p_B16_0010.Original ∧
(p_B16_0011.Original ∧
p_B16_0012.Original))))))) ∧
((((((p_B16_0013.Original ∧
p_B16_0014.Original) ∧
(p_B16_0015.Original ∧
(p_B16_0016.Original ∧
p_B16_0017.Original))) ∧
((p_B16_0018.Original ∧
p_B16_0019.Original) ∧
(p_B16_0020.Original ∧
(p_B16_0021.Original ∧
p_B16_0022.Original)))) ∧
(((p_B16_0023.Original ∧
p_B16_0024.Original) ∧
(p_B16_0025.Original ∧
(p_B16_0026.Original ∧
p_B16_0027.Original))) ∧
((p_B16_0028.Original ∧
p_B16_0029.Original) ∧
(p_B16_0030.Original ∧
(p_B16_0031.Original ∧
p_B16_0032.Original))))) ∧
((((p_B16_0033.Original ∧
p_B16_0034.Original) ∧
(p_B16_0035.Original ∧
(p_B16_0036.Original ∧
p_B16_0037.Original))) ∧
((p_B16_0038.Original ∧
p_B16_0039.Original) ∧
(p_B16_0040.Original ∧
(p_B16_0041.Original ∧
p_B16_0042.Original)))) ∧
(((p_B16_0043.Original ∧
p_B16_0044.Original) ∧
(p_B16_0045.Original ∧
(p_B16_0046.Original ∧
p_B16_0047.Original))) ∧
((p_B16_0048.Original ∧
(p_B16_0049.Original ∧
p_B16_0050.Original)) ∧
(p_B16_0051.Original ∧
(p_B16_0052.Original ∧
p_B16_0053.Original)))))) ∧
(((((p_B16_0054.Original ∧
p_B16_0055.Original) ∧
(p_B16_0056.Original ∧
(p_B16_0057.Original ∧
p_B16_0058.Original))) ∧
((p_B16_0059.Original ∧
p_B16_0060.Original) ∧
(p_B16_0061.Original ∧
(p_B16_0062.Original ∧
p_B16_0063.Original)))) ∧
(((p_B16_0064.Original ∧
p_B17_0000.Original) ∧
(p_B17_0001.Original ∧
(p_B17_0002.Original ∧
p_B17_0003.Original))) ∧
((p_B17_0004.Original ∧
p_B17_0005.Original) ∧
(p_B17_0006.Original ∧
(p_B17_0007.Original ∧
p_B17_0008.Original))))) ∧
((((p_B17_0009.Original ∧
p_B17_0010.Original) ∧
(p_B17_0011.Original ∧
(p_B17_0012.Original ∧
p_B17_0013.Original))) ∧
((p_B17_0014.Original ∧
p_B18_0000.Original) ∧
(p_B18_0001.Original ∧
(p_B18_0002.Original ∧
p_B18_0003.Original)))) ∧
(((p_B18_0004.Original ∧
p_B18_0005.Original) ∧
(p_B19_0000.Original ∧
(p_B19_0001.Original ∧
p_B19_0002.Original))) ∧
((p_B19_0003.Original ∧
(p_B19_0004.Original ∧
p_B19_0005.Original)) ∧
(p_C01_0000.Original ∧
(p_C02_0000.Original ∧
p_C03_0000.Original)))))))) :=
⟨⟨⟨⟨⟨⟨⟨ok_B15_0015.original (by decide +kernel),
ok_B15_0016.original (by decide +kernel)⟩,
⟨ok_B15_0017.original (by decide +kernel),
⟨ok_B15_0018.original (by decide +kernel),
ok_B15_0019.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0020.original (by decide +kernel),
ok_B15_0021.original (by decide +kernel)⟩,
⟨ok_B15_0022.original (by decide +kernel),
⟨ok_B15_0023.original (by decide +kernel),
ok_B15_0024.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B15_0025.original (by decide +kernel),
ok_B15_0026.original (by decide +kernel)⟩,
⟨ok_B15_0027.original (by decide +kernel),
⟨ok_B15_0028.original (by decide +kernel),
ok_B15_0029.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0030.original (by decide +kernel),
ok_B15_0031.original (by decide +kernel)⟩,
⟨ok_B15_0032.original (by decide +kernel),
⟨ok_B15_0033.original (by decide +kernel),
ok_B15_0034.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B15_0035.original (by decide +kernel),
ok_B15_0036.original (by decide +kernel)⟩,
⟨ok_B15_0037.original (by decide +kernel),
⟨ok_B15_0038.original (by decide +kernel),
ok_B15_0039.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0040.original (by decide +kernel),
ok_B15_0041.original (by decide +kernel)⟩,
⟨ok_B15_0042.original (by decide +kernel),
⟨ok_B15_0043.original (by decide +kernel),
ok_B15_0044.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B15_0045.original (by decide +kernel),
ok_B15_0046.original (by decide +kernel)⟩,
⟨ok_B15_0047.original (by decide +kernel),
⟨ok_B15_0048.original (by decide +kernel),
ok_B15_0049.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0050.original (by decide +kernel),
⟨ok_B15_0051.original (by decide +kernel),
ok_B15_0052.original (by decide +kernel)⟩⟩,
⟨ok_B15_0053.original (by decide +kernel),
⟨ok_B15_0054.original (by decide +kernel),
ok_B15_0055.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B15_0056.original (by decide +kernel),
ok_B15_0057.original (by decide +kernel)⟩,
⟨ok_B15_0058.original (by decide +kernel),
⟨ok_B15_0059.original (by decide +kernel),
ok_B15_0060.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0061.original (by decide +kernel),
ok_B15_0062.original (by decide +kernel)⟩,
⟨ok_B15_0063.original (by decide +kernel),
⟨ok_B15_0064.original (by decide +kernel),
ok_B15_0065.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B15_0066.original (by decide +kernel),
ok_B15_0067.original (by decide +kernel)⟩,
⟨ok_B15_0068.original (by decide +kernel),
⟨ok_B15_0069.original (by decide +kernel),
ok_B15_0070.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0071.original (by decide +kernel),
ok_B15_0072.original (by decide +kernel)⟩,
⟨ok_B15_0073.original (by decide +kernel),
⟨ok_B15_0074.original (by decide +kernel),
ok_B15_0075.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B15_0076.original (by decide +kernel),
ok_B15_0077.original (by decide +kernel)⟩,
⟨ok_B15_0078.original (by decide +kernel),
⟨ok_B15_0079.original (by decide +kernel),
ok_B15_0080.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B15_0081.original (by decide +kernel),
ok_B15_0082.original (by decide +kernel)⟩,
⟨ok_B15_0083.original (by decide +kernel),
⟨ok_B16_0000.original (by decide +kernel),
ok_B16_0001.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B16_0002.original (by decide +kernel),
ok_B16_0003.original (by decide +kernel)⟩,
⟨ok_B16_0004.original (by decide +kernel),
⟨ok_B16_0005.original (by decide +kernel),
ok_B16_0006.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B16_0007.original (by decide +kernel),
⟨ok_B16_0008.original (by decide +kernel),
ok_B16_0009.original (by decide +kernel)⟩⟩,
⟨ok_B16_0010.original (by decide +kernel),
⟨ok_B16_0011.original (by decide +kernel),
ok_B16_0012.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨ok_B16_0013.original (by decide +kernel),
ok_B16_0014.original (by decide +kernel)⟩,
⟨ok_B16_0015.original (by decide +kernel),
⟨ok_B16_0016.original (by decide +kernel),
ok_B16_0017.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B16_0018.original (by decide +kernel),
ok_B16_0019.original (by decide +kernel)⟩,
⟨ok_B16_0020.original (by decide +kernel),
⟨ok_B16_0021.original (by decide +kernel),
ok_B16_0022.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B16_0023.original (by decide +kernel),
ok_B16_0024.original (by decide +kernel)⟩,
⟨ok_B16_0025.original (by decide +kernel),
⟨ok_B16_0026.original (by decide +kernel),
ok_B16_0027.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B16_0028.original (by decide +kernel),
ok_B16_0029.original (by decide +kernel)⟩,
⟨ok_B16_0030.original (by decide +kernel),
⟨ok_B16_0031.original (by decide +kernel),
ok_B16_0032.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B16_0033.original (by decide +kernel),
ok_B16_0034.original (by decide +kernel)⟩,
⟨ok_B16_0035.original (by decide +kernel),
⟨ok_B16_0036.original (by decide +kernel),
ok_B16_0037.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B16_0038.original (by decide +kernel),
ok_B16_0039.original (by decide +kernel)⟩,
⟨ok_B16_0040.original (by decide +kernel),
⟨ok_B16_0041.original (by decide +kernel),
ok_B16_0042.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B16_0043.original (by decide +kernel),
ok_B16_0044.original (by decide +kernel)⟩,
⟨ok_B16_0045.original (by decide +kernel),
⟨ok_B16_0046.original (by decide +kernel),
ok_B16_0047.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B16_0048.original (by decide +kernel),
⟨ok_B16_0049.original (by decide +kernel),
ok_B16_0050.original (by decide +kernel)⟩⟩,
⟨ok_B16_0051.original (by decide +kernel),
⟨ok_B16_0052.original (by decide +kernel),
ok_B16_0053.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B16_0054.original (by decide +kernel),
ok_B16_0055.original (by decide +kernel)⟩,
⟨ok_B16_0056.original (by decide +kernel),
⟨ok_B16_0057.original (by decide +kernel),
ok_B16_0058.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B16_0059.original (by decide +kernel),
ok_B16_0060.original (by decide +kernel)⟩,
⟨ok_B16_0061.original (by decide +kernel),
⟨ok_B16_0062.original (by decide +kernel),
ok_B16_0063.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B16_0064.original (by decide +kernel),
ok_B17_0000.original (by decide +kernel)⟩,
⟨ok_B17_0001.original (by decide +kernel),
⟨ok_B17_0002.original (by decide +kernel),
ok_B17_0003.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B17_0004.original (by decide +kernel),
ok_B17_0005.original (by decide +kernel)⟩,
⟨ok_B17_0006.original (by decide +kernel),
⟨ok_B17_0007.original (by decide +kernel),
ok_B17_0008.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B17_0009.original (by decide +kernel),
ok_B17_0010.original (by decide +kernel)⟩,
⟨ok_B17_0011.original (by decide +kernel),
⟨ok_B17_0012.original (by decide +kernel),
ok_B17_0013.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B17_0014.original (by decide +kernel),
ok_B18_0000.original (by decide +kernel)⟩,
⟨ok_B18_0001.original (by decide +kernel),
⟨ok_B18_0002.original (by decide +kernel),
ok_B18_0003.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B18_0004.original (by decide +kernel),
ok_B18_0005.original (by decide +kernel)⟩,
⟨ok_B19_0000.original (by decide +kernel),
⟨ok_B19_0001.original (by decide +kernel),
ok_B19_0002.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B19_0003.original (by decide +kernel),
⟨ok_B19_0004.original (by decide +kernel),
ok_B19_0005.original (by decide +kernel)⟩⟩,
⟨ok_C01_0000.original (by decide +kernel),
⟨ok_C02_0000.original (by decide +kernel),
ok_C03_0000.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩
end LongReplay
