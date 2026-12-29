import ScaleWeights
import ScaleLeafB12_0108
import ScaleLeafB12_0114
import ScaleLeafB12_0120
import ScaleLeafB12_0126
import ScaleLeafB12_0132
import ScaleLeafB12_0138
import ScaleLeafB12_0144
import ScaleLeafB12_0150
import ScaleLeafB12_0156
import ScaleLeafB12_0162
import ScaleLeafB13_0000
import ScaleLeafB13_0004
import ScaleLeafB13_0008
import ScaleLeafB13_0012
import ScaleLeafB13_0016
import ScaleLeafB13_0020
import ScaleLeafB13_0024
import ScaleLeafB13_0028
import ScaleLeafB13_0032
import ScaleLeafB13_0036
import ScaleLeafB13_0040
import ScaleLeafB13_0044
import ScaleLeafB13_0048
import ScaleLeafB13_0052
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B12_0108 :
((((((p_B12_0108.Original ∧
(p_B12_0109.Original ∧
p_B12_0110.Original)) ∧
((p_B12_0111.Original ∧
p_B12_0112.Original) ∧
(p_B12_0113.Original ∧
p_B12_0114.Original))) ∧
((p_B12_0115.Original ∧
(p_B12_0116.Original ∧
p_B12_0117.Original)) ∧
((p_B12_0118.Original ∧
p_B12_0119.Original) ∧
(p_B12_0120.Original ∧
p_B12_0121.Original)))) ∧
(((p_B12_0122.Original ∧
(p_B12_0123.Original ∧
p_B12_0124.Original)) ∧
((p_B12_0125.Original ∧
p_B12_0126.Original) ∧
(p_B12_0127.Original ∧
p_B12_0128.Original))) ∧
((p_B12_0129.Original ∧
(p_B12_0130.Original ∧
p_B12_0131.Original)) ∧
((p_B12_0132.Original ∧
p_B12_0133.Original) ∧
(p_B12_0134.Original ∧
p_B12_0135.Original))))) ∧
((((p_B12_0136.Original ∧
(p_B12_0137.Original ∧
p_B12_0138.Original)) ∧
((p_B12_0139.Original ∧
p_B12_0140.Original) ∧
(p_B12_0141.Original ∧
p_B12_0142.Original))) ∧
((p_B12_0143.Original ∧
(p_B12_0144.Original ∧
p_B12_0145.Original)) ∧
((p_B12_0146.Original ∧
p_B12_0147.Original) ∧
(p_B12_0148.Original ∧
p_B12_0149.Original)))) ∧
(((p_B12_0150.Original ∧
(p_B12_0151.Original ∧
p_B12_0152.Original)) ∧
((p_B12_0153.Original ∧
p_B12_0154.Original) ∧
(p_B12_0155.Original ∧
p_B12_0156.Original))) ∧
(((p_B12_0157.Original ∧
p_B12_0158.Original) ∧
(p_B12_0159.Original ∧
p_B12_0160.Original)) ∧
((p_B12_0161.Original ∧
p_B12_0162.Original) ∧
(p_B12_0163.Original ∧
p_B12_0164.Original)))))) ∧
(((((p_B12_0165.Original ∧
(p_B12_0166.Original ∧
p_B13_0000.Original)) ∧
((p_B13_0001.Original ∧
p_B13_0002.Original) ∧
(p_B13_0003.Original ∧
p_B13_0004.Original))) ∧
((p_B13_0005.Original ∧
(p_B13_0006.Original ∧
p_B13_0007.Original)) ∧
((p_B13_0008.Original ∧
p_B13_0009.Original) ∧
(p_B13_0010.Original ∧
p_B13_0011.Original)))) ∧
(((p_B13_0012.Original ∧
(p_B13_0013.Original ∧
p_B13_0014.Original)) ∧
((p_B13_0015.Original ∧
p_B13_0016.Original) ∧
(p_B13_0017.Original ∧
p_B13_0018.Original))) ∧
(((p_B13_0019.Original ∧
p_B13_0020.Original) ∧
(p_B13_0021.Original ∧
p_B13_0022.Original)) ∧
((p_B13_0023.Original ∧
p_B13_0024.Original) ∧
(p_B13_0025.Original ∧
p_B13_0026.Original))))) ∧
((((p_B13_0027.Original ∧
(p_B13_0028.Original ∧
p_B13_0029.Original)) ∧
((p_B13_0030.Original ∧
p_B13_0031.Original) ∧
(p_B13_0032.Original ∧
p_B13_0033.Original))) ∧
((p_B13_0034.Original ∧
(p_B13_0035.Original ∧
p_B13_0036.Original)) ∧
((p_B13_0037.Original ∧
p_B13_0038.Original) ∧
(p_B13_0039.Original ∧
p_B13_0040.Original)))) ∧
(((p_B13_0041.Original ∧
(p_B13_0042.Original ∧
p_B13_0043.Original)) ∧
((p_B13_0044.Original ∧
p_B13_0045.Original) ∧
(p_B13_0046.Original ∧
p_B13_0047.Original))) ∧
(((p_B13_0048.Original ∧
p_B13_0049.Original) ∧
(p_B13_0050.Original ∧
p_B13_0051.Original)) ∧
((p_B13_0052.Original ∧
p_B13_0053.Original) ∧
(p_B13_0054.Original ∧
p_B13_0055.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B12_0108.original (by decide +kernel),
⟨ok_B12_0109.original (by decide +kernel),
ok_B12_0110.original (by decide +kernel)⟩⟩,
⟨⟨ok_B12_0111.original (by decide +kernel),
ok_B12_0112.original (by decide +kernel)⟩,
⟨ok_B12_0113.original (by decide +kernel),
ok_B12_0114.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0115.original (by decide +kernel),
⟨ok_B12_0116.original (by decide +kernel),
ok_B12_0117.original (by decide +kernel)⟩⟩,
⟨⟨ok_B12_0118.original (by decide +kernel),
ok_B12_0119.original (by decide +kernel)⟩,
⟨ok_B12_0120.original (by decide +kernel),
ok_B12_0121.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B12_0122.original (by decide +kernel),
⟨ok_B12_0123.original (by decide +kernel),
ok_B12_0124.original (by decide +kernel)⟩⟩,
⟨⟨ok_B12_0125.original (by decide +kernel),
ok_B12_0126.original (by decide +kernel)⟩,
⟨ok_B12_0127.original (by decide +kernel),
ok_B12_0128.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0129.original (by decide +kernel),
⟨ok_B12_0130.original (by decide +kernel),
ok_B12_0131.original (by decide +kernel)⟩⟩,
⟨⟨ok_B12_0132.original (by decide +kernel),
ok_B12_0133.original (by decide +kernel)⟩,
⟨ok_B12_0134.original (by decide +kernel),
ok_B12_0135.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B12_0136.original (by decide +kernel),
⟨ok_B12_0137.original (by decide +kernel),
ok_B12_0138.original (by decide +kernel)⟩⟩,
⟨⟨ok_B12_0139.original (by decide +kernel),
ok_B12_0140.original (by decide +kernel)⟩,
⟨ok_B12_0141.original (by decide +kernel),
ok_B12_0142.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0143.original (by decide +kernel),
⟨ok_B12_0144.original (by decide +kernel),
ok_B12_0145.original (by decide +kernel)⟩⟩,
⟨⟨ok_B12_0146.original (by decide +kernel),
ok_B12_0147.original (by decide +kernel)⟩,
⟨ok_B12_0148.original (by decide +kernel),
ok_B12_0149.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B12_0150.original (by decide +kernel),
⟨ok_B12_0151.original (by decide +kernel),
ok_B12_0152.original (by decide +kernel)⟩⟩,
⟨⟨ok_B12_0153.original (by decide +kernel),
ok_B12_0154.original (by decide +kernel)⟩,
⟨ok_B12_0155.original (by decide +kernel),
ok_B12_0156.original (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_B12_0157.original (by decide +kernel),
ok_B12_0158.original (by decide +kernel)⟩,
⟨ok_B12_0159.original (by decide +kernel),
ok_B12_0160.original (by decide +kernel)⟩⟩,
⟨⟨ok_B12_0161.original (by decide +kernel),
ok_B12_0162.original (by decide +kernel)⟩,
⟨ok_B12_0163.original (by decide +kernel),
ok_B12_0164.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B12_0165.original (by decide +kernel),
⟨ok_B12_0166.original (by decide +kernel),
ok_B13_0000.original (by decide +kernel)⟩⟩,
⟨⟨ok_B13_0001.original (by decide +kernel),
ok_B13_0002.original (by decide +kernel)⟩,
⟨ok_B13_0003.original (by decide +kernel),
ok_B13_0004.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0005.original (by decide +kernel),
⟨ok_B13_0006.original (by decide +kernel),
ok_B13_0007.original (by decide +kernel)⟩⟩,
⟨⟨ok_B13_0008.original (by decide +kernel),
ok_B13_0009.original (by decide +kernel)⟩,
⟨ok_B13_0010.original (by decide +kernel),
ok_B13_0011.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0012.original (by decide +kernel),
⟨ok_B13_0013.original (by decide +kernel),
ok_B13_0014.original (by decide +kernel)⟩⟩,
⟨⟨ok_B13_0015.original (by decide +kernel),
ok_B13_0016.original (by decide +kernel)⟩,
⟨ok_B13_0017.original (by decide +kernel),
ok_B13_0018.original (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_B13_0019.original (by decide +kernel),
ok_B13_0020.original (by decide +kernel)⟩,
⟨ok_B13_0021.original (by decide +kernel),
ok_B13_0022.original (by decide +kernel)⟩⟩,
⟨⟨ok_B13_0023.original (by decide +kernel),
ok_B13_0024.original (by decide +kernel)⟩,
⟨ok_B13_0025.original (by decide +kernel),
ok_B13_0026.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B13_0027.original (by decide +kernel),
⟨ok_B13_0028.original (by decide +kernel),
ok_B13_0029.original (by decide +kernel)⟩⟩,
⟨⟨ok_B13_0030.original (by decide +kernel),
ok_B13_0031.original (by decide +kernel)⟩,
⟨ok_B13_0032.original (by decide +kernel),
ok_B13_0033.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0034.original (by decide +kernel),
⟨ok_B13_0035.original (by decide +kernel),
ok_B13_0036.original (by decide +kernel)⟩⟩,
⟨⟨ok_B13_0037.original (by decide +kernel),
ok_B13_0038.original (by decide +kernel)⟩,
⟨ok_B13_0039.original (by decide +kernel),
ok_B13_0040.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0041.original (by decide +kernel),
⟨ok_B13_0042.original (by decide +kernel),
ok_B13_0043.original (by decide +kernel)⟩⟩,
⟨⟨ok_B13_0044.original (by decide +kernel),
ok_B13_0045.original (by decide +kernel)⟩,
⟨ok_B13_0046.original (by decide +kernel),
ok_B13_0047.original (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_B13_0048.original (by decide +kernel),
ok_B13_0049.original (by decide +kernel)⟩,
⟨ok_B13_0050.original (by decide +kernel),
ok_B13_0051.original (by decide +kernel)⟩⟩,
⟨⟨ok_B13_0052.original (by decide +kernel),
ok_B13_0053.original (by decide +kernel)⟩,
⟨ok_B13_0054.original (by decide +kernel),
ok_B13_0055.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
