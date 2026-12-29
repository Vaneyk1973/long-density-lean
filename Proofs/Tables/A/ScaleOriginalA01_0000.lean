import ScaleWeights
import ScaleLeafA01_0000
import ScaleLeafA02_0000
import ScaleLeafA03_0000
import ScaleLeafA04_0000
import ScaleLeafA05_0000
import ScaleLeafA05_0020
import ScaleLeafA05_0040
import ScaleLeafA05_0060
import ScaleLeafA06_0000
import ScaleLeafA06_0006
import ScaleLeafA06_0012
import ScaleLeafA06_0018
import ScaleLeafA06_0024
import ScaleLeafA06_0030
import ScaleLeafA06_0036
import ScaleLeafA06_0042
import ScaleLeafA06_0048
import ScaleLeafA06_0054
import ScaleLeafA06_0060
import ScaleLeafA06_0066
import ScaleLeafA06_0072
import ScaleLeafA06_0078
import ScaleLeafA06_0084
import ScaleLeafA07_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_A01_0000 :
(((((((p_A01_0000.Original ∧
(p_A02_0000.Original ∧
p_A02_0001.Original)) ∧
(p_A02_0002.Original ∧
(p_A02_0003.Original ∧
p_A02_0004.Original))) ∧
((p_A03_0000.Original ∧
(p_A03_0001.Original ∧
p_A03_0002.Original)) ∧
(p_A03_0003.Original ∧
(p_A03_0004.Original ∧
p_A04_0000.Original)))) ∧
(((p_A04_0001.Original ∧
(p_A04_0002.Original ∧
p_A04_0003.Original)) ∧
(p_A04_0004.Original ∧
(p_A04_0005.Original ∧
p_A04_0006.Original))) ∧
((p_A04_0007.Original ∧
(p_A04_0008.Original ∧
p_A04_0009.Original)) ∧
(p_A05_0000.Original ∧
(p_A05_0001.Original ∧
p_A05_0002.Original))))) ∧
((((p_A05_0003.Original ∧
(p_A05_0004.Original ∧
p_A05_0005.Original)) ∧
(p_A05_0006.Original ∧
(p_A05_0007.Original ∧
p_A05_0008.Original))) ∧
((p_A05_0009.Original ∧
(p_A05_0010.Original ∧
p_A05_0011.Original)) ∧
(p_A05_0012.Original ∧
(p_A05_0013.Original ∧
p_A05_0014.Original)))) ∧
(((p_A05_0015.Original ∧
(p_A05_0016.Original ∧
p_A05_0017.Original)) ∧
(p_A05_0018.Original ∧
(p_A05_0019.Original ∧
p_A05_0020.Original))) ∧
((p_A05_0021.Original ∧
(p_A05_0022.Original ∧
p_A05_0023.Original)) ∧
((p_A05_0024.Original ∧
p_A05_0025.Original) ∧
(p_A05_0026.Original ∧
p_A05_0027.Original)))))) ∧
(((((p_A05_0028.Original ∧
(p_A05_0029.Original ∧
p_A05_0030.Original)) ∧
(p_A05_0031.Original ∧
(p_A05_0032.Original ∧
p_A05_0033.Original))) ∧
((p_A05_0034.Original ∧
(p_A05_0035.Original ∧
p_A05_0036.Original)) ∧
(p_A05_0037.Original ∧
(p_A05_0038.Original ∧
p_A05_0039.Original)))) ∧
(((p_A05_0040.Original ∧
(p_A05_0041.Original ∧
p_A05_0042.Original)) ∧
(p_A05_0043.Original ∧
(p_A05_0044.Original ∧
p_A05_0045.Original))) ∧
((p_A05_0046.Original ∧
(p_A05_0047.Original ∧
p_A05_0048.Original)) ∧
((p_A05_0049.Original ∧
p_A05_0050.Original) ∧
(p_A05_0051.Original ∧
p_A05_0052.Original))))) ∧
((((p_A05_0053.Original ∧
(p_A05_0054.Original ∧
p_A05_0055.Original)) ∧
(p_A05_0056.Original ∧
(p_A05_0057.Original ∧
p_A05_0058.Original))) ∧
((p_A05_0059.Original ∧
(p_A05_0060.Original ∧
p_A05_0061.Original)) ∧
(p_A05_0062.Original ∧
(p_A05_0063.Original ∧
p_A05_0064.Original)))) ∧
(((p_A05_0065.Original ∧
(p_A05_0066.Original ∧
p_A05_0067.Original)) ∧
(p_A05_0068.Original ∧
(p_A05_0069.Original ∧
p_A05_0070.Original))) ∧
((p_A05_0071.Original ∧
(p_A06_0000.Original ∧
p_A06_0001.Original)) ∧
((p_A06_0002.Original ∧
p_A06_0003.Original) ∧
(p_A06_0004.Original ∧
p_A06_0005.Original))))))) ∧
((((((p_A06_0006.Original ∧
(p_A06_0007.Original ∧
p_A06_0008.Original)) ∧
(p_A06_0009.Original ∧
(p_A06_0010.Original ∧
p_A06_0011.Original))) ∧
((p_A06_0012.Original ∧
(p_A06_0013.Original ∧
p_A06_0014.Original)) ∧
(p_A06_0015.Original ∧
(p_A06_0016.Original ∧
p_A06_0017.Original)))) ∧
(((p_A06_0018.Original ∧
(p_A06_0019.Original ∧
p_A06_0020.Original)) ∧
(p_A06_0021.Original ∧
(p_A06_0022.Original ∧
p_A06_0023.Original))) ∧
((p_A06_0024.Original ∧
(p_A06_0025.Original ∧
p_A06_0026.Original)) ∧
((p_A06_0027.Original ∧
p_A06_0028.Original) ∧
(p_A06_0029.Original ∧
p_A06_0030.Original))))) ∧
((((p_A06_0031.Original ∧
(p_A06_0032.Original ∧
p_A06_0033.Original)) ∧
(p_A06_0034.Original ∧
(p_A06_0035.Original ∧
p_A06_0036.Original))) ∧
((p_A06_0037.Original ∧
(p_A06_0038.Original ∧
p_A06_0039.Original)) ∧
(p_A06_0040.Original ∧
(p_A06_0041.Original ∧
p_A06_0042.Original)))) ∧
(((p_A06_0043.Original ∧
(p_A06_0044.Original ∧
p_A06_0045.Original)) ∧
(p_A06_0046.Original ∧
(p_A06_0047.Original ∧
p_A06_0048.Original))) ∧
((p_A06_0049.Original ∧
(p_A06_0050.Original ∧
p_A06_0051.Original)) ∧
((p_A06_0052.Original ∧
p_A06_0053.Original) ∧
(p_A06_0054.Original ∧
p_A06_0055.Original)))))) ∧
(((((p_A06_0056.Original ∧
(p_A06_0057.Original ∧
p_A06_0058.Original)) ∧
(p_A06_0059.Original ∧
(p_A06_0060.Original ∧
p_A06_0061.Original))) ∧
((p_A06_0062.Original ∧
(p_A06_0063.Original ∧
p_A06_0064.Original)) ∧
(p_A06_0065.Original ∧
(p_A06_0066.Original ∧
p_A06_0067.Original)))) ∧
(((p_A06_0068.Original ∧
(p_A06_0069.Original ∧
p_A06_0070.Original)) ∧
(p_A06_0071.Original ∧
(p_A06_0072.Original ∧
p_A06_0073.Original))) ∧
((p_A06_0074.Original ∧
(p_A06_0075.Original ∧
p_A06_0076.Original)) ∧
((p_A06_0077.Original ∧
p_A06_0078.Original) ∧
(p_A06_0079.Original ∧
p_A06_0080.Original))))) ∧
((((p_A06_0081.Original ∧
(p_A06_0082.Original ∧
p_A06_0083.Original)) ∧
(p_A06_0084.Original ∧
(p_A06_0085.Original ∧
p_A06_0086.Original))) ∧
((p_A07_0000.Original ∧
(p_A07_0001.Original ∧
p_A07_0002.Original)) ∧
(p_A07_0003.Original ∧
(p_A07_0004.Original ∧
p_A07_0005.Original)))) ∧
(((p_A07_0006.Original ∧
(p_A07_0007.Original ∧
p_A07_0008.Original)) ∧
(p_A07_0009.Original ∧
(p_A07_0010.Original ∧
p_A07_0011.Original))) ∧
((p_A07_0012.Original ∧
(p_A07_0013.Original ∧
p_A07_0014.Original)) ∧
((p_A07_0015.Original ∧
p_A07_0016.Original) ∧
(p_A07_0017.Original ∧
p_A07_0018.Original)))))))) :=
⟨⟨⟨⟨⟨⟨⟨ok_A01_0000.original (by decide +kernel),
⟨ok_A02_0000.original (by decide +kernel),
ok_A02_0001.original (by decide +kernel)⟩⟩,
⟨ok_A02_0002.original (by decide +kernel),
⟨ok_A02_0003.original (by decide +kernel),
ok_A02_0004.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A03_0000.original (by decide +kernel),
⟨ok_A03_0001.original (by decide +kernel),
ok_A03_0002.original (by decide +kernel)⟩⟩,
⟨ok_A03_0003.original (by decide +kernel),
⟨ok_A03_0004.original (by decide +kernel),
ok_A04_0000.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A04_0001.original (by decide +kernel),
⟨ok_A04_0002.original (by decide +kernel),
ok_A04_0003.original (by decide +kernel)⟩⟩,
⟨ok_A04_0004.original (by decide +kernel),
⟨ok_A04_0005.original (by decide +kernel),
ok_A04_0006.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A04_0007.original (by decide +kernel),
⟨ok_A04_0008.original (by decide +kernel),
ok_A04_0009.original (by decide +kernel)⟩⟩,
⟨ok_A05_0000.original (by decide +kernel),
⟨ok_A05_0001.original (by decide +kernel),
ok_A05_0002.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A05_0003.original (by decide +kernel),
⟨ok_A05_0004.original (by decide +kernel),
ok_A05_0005.original (by decide +kernel)⟩⟩,
⟨ok_A05_0006.original (by decide +kernel),
⟨ok_A05_0007.original (by decide +kernel),
ok_A05_0008.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A05_0009.original (by decide +kernel),
⟨ok_A05_0010.original (by decide +kernel),
ok_A05_0011.original (by decide +kernel)⟩⟩,
⟨ok_A05_0012.original (by decide +kernel),
⟨ok_A05_0013.original (by decide +kernel),
ok_A05_0014.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A05_0015.original (by decide +kernel),
⟨ok_A05_0016.original (by decide +kernel),
ok_A05_0017.original (by decide +kernel)⟩⟩,
⟨ok_A05_0018.original (by decide +kernel),
⟨ok_A05_0019.original (by decide +kernel),
ok_A05_0020.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A05_0021.original (by decide +kernel),
⟨ok_A05_0022.original (by decide +kernel),
ok_A05_0023.original (by decide +kernel)⟩⟩,
⟨⟨ok_A05_0024.original (by decide +kernel),
ok_A05_0025.original (by decide +kernel)⟩,
⟨ok_A05_0026.original (by decide +kernel),
ok_A05_0027.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_A05_0028.original (by decide +kernel),
⟨ok_A05_0029.original (by decide +kernel),
ok_A05_0030.original (by decide +kernel)⟩⟩,
⟨ok_A05_0031.original (by decide +kernel),
⟨ok_A05_0032.original (by decide +kernel),
ok_A05_0033.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A05_0034.original (by decide +kernel),
⟨ok_A05_0035.original (by decide +kernel),
ok_A05_0036.original (by decide +kernel)⟩⟩,
⟨ok_A05_0037.original (by decide +kernel),
⟨ok_A05_0038.original (by decide +kernel),
ok_A05_0039.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A05_0040.original (by decide +kernel),
⟨ok_A05_0041.original (by decide +kernel),
ok_A05_0042.original (by decide +kernel)⟩⟩,
⟨ok_A05_0043.original (by decide +kernel),
⟨ok_A05_0044.original (by decide +kernel),
ok_A05_0045.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A05_0046.original (by decide +kernel),
⟨ok_A05_0047.original (by decide +kernel),
ok_A05_0048.original (by decide +kernel)⟩⟩,
⟨⟨ok_A05_0049.original (by decide +kernel),
ok_A05_0050.original (by decide +kernel)⟩,
⟨ok_A05_0051.original (by decide +kernel),
ok_A05_0052.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A05_0053.original (by decide +kernel),
⟨ok_A05_0054.original (by decide +kernel),
ok_A05_0055.original (by decide +kernel)⟩⟩,
⟨ok_A05_0056.original (by decide +kernel),
⟨ok_A05_0057.original (by decide +kernel),
ok_A05_0058.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A05_0059.original (by decide +kernel),
⟨ok_A05_0060.original (by decide +kernel),
ok_A05_0061.original (by decide +kernel)⟩⟩,
⟨ok_A05_0062.original (by decide +kernel),
⟨ok_A05_0063.original (by decide +kernel),
ok_A05_0064.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A05_0065.original (by decide +kernel),
⟨ok_A05_0066.original (by decide +kernel),
ok_A05_0067.original (by decide +kernel)⟩⟩,
⟨ok_A05_0068.original (by decide +kernel),
⟨ok_A05_0069.original (by decide +kernel),
ok_A05_0070.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A05_0071.original (by decide +kernel),
⟨ok_A06_0000.original (by decide +kernel),
ok_A06_0001.original (by decide +kernel)⟩⟩,
⟨⟨ok_A06_0002.original (by decide +kernel),
ok_A06_0003.original (by decide +kernel)⟩,
⟨ok_A06_0004.original (by decide +kernel),
ok_A06_0005.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨ok_A06_0006.original (by decide +kernel),
⟨ok_A06_0007.original (by decide +kernel),
ok_A06_0008.original (by decide +kernel)⟩⟩,
⟨ok_A06_0009.original (by decide +kernel),
⟨ok_A06_0010.original (by decide +kernel),
ok_A06_0011.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0012.original (by decide +kernel),
⟨ok_A06_0013.original (by decide +kernel),
ok_A06_0014.original (by decide +kernel)⟩⟩,
⟨ok_A06_0015.original (by decide +kernel),
⟨ok_A06_0016.original (by decide +kernel),
ok_A06_0017.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A06_0018.original (by decide +kernel),
⟨ok_A06_0019.original (by decide +kernel),
ok_A06_0020.original (by decide +kernel)⟩⟩,
⟨ok_A06_0021.original (by decide +kernel),
⟨ok_A06_0022.original (by decide +kernel),
ok_A06_0023.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0024.original (by decide +kernel),
⟨ok_A06_0025.original (by decide +kernel),
ok_A06_0026.original (by decide +kernel)⟩⟩,
⟨⟨ok_A06_0027.original (by decide +kernel),
ok_A06_0028.original (by decide +kernel)⟩,
⟨ok_A06_0029.original (by decide +kernel),
ok_A06_0030.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A06_0031.original (by decide +kernel),
⟨ok_A06_0032.original (by decide +kernel),
ok_A06_0033.original (by decide +kernel)⟩⟩,
⟨ok_A06_0034.original (by decide +kernel),
⟨ok_A06_0035.original (by decide +kernel),
ok_A06_0036.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0037.original (by decide +kernel),
⟨ok_A06_0038.original (by decide +kernel),
ok_A06_0039.original (by decide +kernel)⟩⟩,
⟨ok_A06_0040.original (by decide +kernel),
⟨ok_A06_0041.original (by decide +kernel),
ok_A06_0042.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A06_0043.original (by decide +kernel),
⟨ok_A06_0044.original (by decide +kernel),
ok_A06_0045.original (by decide +kernel)⟩⟩,
⟨ok_A06_0046.original (by decide +kernel),
⟨ok_A06_0047.original (by decide +kernel),
ok_A06_0048.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0049.original (by decide +kernel),
⟨ok_A06_0050.original (by decide +kernel),
ok_A06_0051.original (by decide +kernel)⟩⟩,
⟨⟨ok_A06_0052.original (by decide +kernel),
ok_A06_0053.original (by decide +kernel)⟩,
⟨ok_A06_0054.original (by decide +kernel),
ok_A06_0055.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_A06_0056.original (by decide +kernel),
⟨ok_A06_0057.original (by decide +kernel),
ok_A06_0058.original (by decide +kernel)⟩⟩,
⟨ok_A06_0059.original (by decide +kernel),
⟨ok_A06_0060.original (by decide +kernel),
ok_A06_0061.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0062.original (by decide +kernel),
⟨ok_A06_0063.original (by decide +kernel),
ok_A06_0064.original (by decide +kernel)⟩⟩,
⟨ok_A06_0065.original (by decide +kernel),
⟨ok_A06_0066.original (by decide +kernel),
ok_A06_0067.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A06_0068.original (by decide +kernel),
⟨ok_A06_0069.original (by decide +kernel),
ok_A06_0070.original (by decide +kernel)⟩⟩,
⟨ok_A06_0071.original (by decide +kernel),
⟨ok_A06_0072.original (by decide +kernel),
ok_A06_0073.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A06_0074.original (by decide +kernel),
⟨ok_A06_0075.original (by decide +kernel),
ok_A06_0076.original (by decide +kernel)⟩⟩,
⟨⟨ok_A06_0077.original (by decide +kernel),
ok_A06_0078.original (by decide +kernel)⟩,
⟨ok_A06_0079.original (by decide +kernel),
ok_A06_0080.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A06_0081.original (by decide +kernel),
⟨ok_A06_0082.original (by decide +kernel),
ok_A06_0083.original (by decide +kernel)⟩⟩,
⟨ok_A06_0084.original (by decide +kernel),
⟨ok_A06_0085.original (by decide +kernel),
ok_A06_0086.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A07_0000.original (by decide +kernel),
⟨ok_A07_0001.original (by decide +kernel),
ok_A07_0002.original (by decide +kernel)⟩⟩,
⟨ok_A07_0003.original (by decide +kernel),
⟨ok_A07_0004.original (by decide +kernel),
ok_A07_0005.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A07_0006.original (by decide +kernel),
⟨ok_A07_0007.original (by decide +kernel),
ok_A07_0008.original (by decide +kernel)⟩⟩,
⟨ok_A07_0009.original (by decide +kernel),
⟨ok_A07_0010.original (by decide +kernel),
ok_A07_0011.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A07_0012.original (by decide +kernel),
⟨ok_A07_0013.original (by decide +kernel),
ok_A07_0014.original (by decide +kernel)⟩⟩,
⟨⟨ok_A07_0015.original (by decide +kernel),
ok_A07_0016.original (by decide +kernel)⟩,
⟨ok_A07_0017.original (by decide +kernel),
ok_A07_0018.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩
end LongReplay
