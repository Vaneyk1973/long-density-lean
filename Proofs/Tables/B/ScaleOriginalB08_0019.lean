import ScaleWeights
import ScaleLeafB08_0019
import ScaleLeafB09_0000
import ScaleLeafB10_0000
import ScaleLeafB10_0022
import ScaleLeafB11_0000
import ScaleLeafB11_0016
import ScaleLeafB12_0000
import ScaleLeafB12_0006
import ScaleLeafB12_0012
import ScaleLeafB12_0018
import ScaleLeafB12_0024
import ScaleLeafB12_0030
import ScaleLeafB12_0036
import ScaleLeafB12_0042
import ScaleLeafB12_0048
import ScaleLeafB12_0054
import ScaleLeafB12_0060
import ScaleLeafB12_0066
import ScaleLeafB12_0072
import ScaleLeafB12_0078
import ScaleLeafB12_0084
import ScaleLeafB12_0090
import ScaleLeafB12_0096
import ScaleLeafB12_0102
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B08_0019 :
(((((((p_B08_0019.Original ∧
p_B08_0020.Original) ∧
(p_B09_0000.Original ∧
(p_B09_0001.Original ∧
p_B09_0002.Original))) ∧
((p_B09_0003.Original ∧
(p_B09_0004.Original ∧
p_B09_0005.Original)) ∧
(p_B09_0006.Original ∧
(p_B09_0007.Original ∧
p_B09_0008.Original)))) ∧
(((p_B09_0009.Original ∧
p_B09_0010.Original) ∧
(p_B09_0011.Original ∧
(p_B09_0012.Original ∧
p_B09_0013.Original))) ∧
((p_B10_0000.Original ∧
(p_B10_0001.Original ∧
p_B10_0002.Original)) ∧
(p_B10_0003.Original ∧
(p_B10_0004.Original ∧
p_B10_0005.Original))))) ∧
((((p_B10_0006.Original ∧
p_B10_0007.Original) ∧
(p_B10_0008.Original ∧
(p_B10_0009.Original ∧
p_B10_0010.Original))) ∧
((p_B10_0011.Original ∧
(p_B10_0012.Original ∧
p_B10_0013.Original)) ∧
(p_B10_0014.Original ∧
(p_B10_0015.Original ∧
p_B10_0016.Original)))) ∧
(((p_B10_0017.Original ∧
p_B10_0018.Original) ∧
(p_B10_0019.Original ∧
(p_B10_0020.Original ∧
p_B10_0021.Original))) ∧
((p_B10_0022.Original ∧
(p_B10_0023.Original ∧
p_B10_0024.Original)) ∧
(p_B10_0025.Original ∧
(p_B10_0026.Original ∧
p_B11_0000.Original)))))) ∧
(((((p_B11_0001.Original ∧
p_B11_0002.Original) ∧
(p_B11_0003.Original ∧
(p_B11_0004.Original ∧
p_B11_0005.Original))) ∧
((p_B11_0006.Original ∧
(p_B11_0007.Original ∧
p_B11_0008.Original)) ∧
(p_B11_0009.Original ∧
(p_B11_0010.Original ∧
p_B11_0011.Original)))) ∧
(((p_B11_0012.Original ∧
p_B11_0013.Original) ∧
(p_B11_0014.Original ∧
(p_B11_0015.Original ∧
p_B11_0016.Original))) ∧
((p_B11_0017.Original ∧
(p_B11_0018.Original ∧
p_B11_0019.Original)) ∧
(p_B11_0020.Original ∧
(p_B11_0021.Original ∧
p_B11_0022.Original))))) ∧
((((p_B11_0023.Original ∧
p_B11_0024.Original) ∧
(p_B11_0025.Original ∧
(p_B11_0026.Original ∧
p_B12_0000.Original))) ∧
((p_B12_0001.Original ∧
(p_B12_0002.Original ∧
p_B12_0003.Original)) ∧
(p_B12_0004.Original ∧
(p_B12_0005.Original ∧
p_B12_0006.Original)))) ∧
(((p_B12_0007.Original ∧
(p_B12_0008.Original ∧
p_B12_0009.Original)) ∧
(p_B12_0010.Original ∧
(p_B12_0011.Original ∧
p_B12_0012.Original))) ∧
((p_B12_0013.Original ∧
(p_B12_0014.Original ∧
p_B12_0015.Original)) ∧
(p_B12_0016.Original ∧
(p_B12_0017.Original ∧
p_B12_0018.Original))))))) ∧
((((((p_B12_0019.Original ∧
p_B12_0020.Original) ∧
(p_B12_0021.Original ∧
(p_B12_0022.Original ∧
p_B12_0023.Original))) ∧
((p_B12_0024.Original ∧
(p_B12_0025.Original ∧
p_B12_0026.Original)) ∧
(p_B12_0027.Original ∧
(p_B12_0028.Original ∧
p_B12_0029.Original)))) ∧
(((p_B12_0030.Original ∧
p_B12_0031.Original) ∧
(p_B12_0032.Original ∧
(p_B12_0033.Original ∧
p_B12_0034.Original))) ∧
((p_B12_0035.Original ∧
(p_B12_0036.Original ∧
p_B12_0037.Original)) ∧
(p_B12_0038.Original ∧
(p_B12_0039.Original ∧
p_B12_0040.Original))))) ∧
((((p_B12_0041.Original ∧
p_B12_0042.Original) ∧
(p_B12_0043.Original ∧
(p_B12_0044.Original ∧
p_B12_0045.Original))) ∧
((p_B12_0046.Original ∧
(p_B12_0047.Original ∧
p_B12_0048.Original)) ∧
(p_B12_0049.Original ∧
(p_B12_0050.Original ∧
p_B12_0051.Original)))) ∧
(((p_B12_0052.Original ∧
p_B12_0053.Original) ∧
(p_B12_0054.Original ∧
(p_B12_0055.Original ∧
p_B12_0056.Original))) ∧
((p_B12_0057.Original ∧
(p_B12_0058.Original ∧
p_B12_0059.Original)) ∧
(p_B12_0060.Original ∧
(p_B12_0061.Original ∧
p_B12_0062.Original)))))) ∧
(((((p_B12_0063.Original ∧
p_B12_0064.Original) ∧
(p_B12_0065.Original ∧
(p_B12_0066.Original ∧
p_B12_0067.Original))) ∧
((p_B12_0068.Original ∧
(p_B12_0069.Original ∧
p_B12_0070.Original)) ∧
(p_B12_0071.Original ∧
(p_B12_0072.Original ∧
p_B12_0073.Original)))) ∧
(((p_B12_0074.Original ∧
p_B12_0075.Original) ∧
(p_B12_0076.Original ∧
(p_B12_0077.Original ∧
p_B12_0078.Original))) ∧
((p_B12_0079.Original ∧
(p_B12_0080.Original ∧
p_B12_0081.Original)) ∧
(p_B12_0082.Original ∧
(p_B12_0083.Original ∧
p_B12_0084.Original))))) ∧
((((p_B12_0085.Original ∧
p_B12_0086.Original) ∧
(p_B12_0087.Original ∧
(p_B12_0088.Original ∧
p_B12_0089.Original))) ∧
((p_B12_0090.Original ∧
(p_B12_0091.Original ∧
p_B12_0092.Original)) ∧
(p_B12_0093.Original ∧
(p_B12_0094.Original ∧
p_B12_0095.Original)))) ∧
(((p_B12_0096.Original ∧
(p_B12_0097.Original ∧
p_B12_0098.Original)) ∧
(p_B12_0099.Original ∧
(p_B12_0100.Original ∧
p_B12_0101.Original))) ∧
((p_B12_0102.Original ∧
(p_B12_0103.Original ∧
p_B12_0104.Original)) ∧
(p_B12_0105.Original ∧
(p_B12_0106.Original ∧
p_B12_0107.Original)))))))) :=
⟨⟨⟨⟨⟨⟨⟨ok_B08_0019.original (by decide +kernel),
ok_B08_0020.original (by decide +kernel)⟩,
⟨ok_B09_0000.original (by decide +kernel),
⟨ok_B09_0001.original (by decide +kernel),
ok_B09_0002.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B09_0003.original (by decide +kernel),
⟨ok_B09_0004.original (by decide +kernel),
ok_B09_0005.original (by decide +kernel)⟩⟩,
⟨ok_B09_0006.original (by decide +kernel),
⟨ok_B09_0007.original (by decide +kernel),
ok_B09_0008.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B09_0009.original (by decide +kernel),
ok_B09_0010.original (by decide +kernel)⟩,
⟨ok_B09_0011.original (by decide +kernel),
⟨ok_B09_0012.original (by decide +kernel),
ok_B09_0013.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B10_0000.original (by decide +kernel),
⟨ok_B10_0001.original (by decide +kernel),
ok_B10_0002.original (by decide +kernel)⟩⟩,
⟨ok_B10_0003.original (by decide +kernel),
⟨ok_B10_0004.original (by decide +kernel),
ok_B10_0005.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B10_0006.original (by decide +kernel),
ok_B10_0007.original (by decide +kernel)⟩,
⟨ok_B10_0008.original (by decide +kernel),
⟨ok_B10_0009.original (by decide +kernel),
ok_B10_0010.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B10_0011.original (by decide +kernel),
⟨ok_B10_0012.original (by decide +kernel),
ok_B10_0013.original (by decide +kernel)⟩⟩,
⟨ok_B10_0014.original (by decide +kernel),
⟨ok_B10_0015.original (by decide +kernel),
ok_B10_0016.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B10_0017.original (by decide +kernel),
ok_B10_0018.original (by decide +kernel)⟩,
⟨ok_B10_0019.original (by decide +kernel),
⟨ok_B10_0020.original (by decide +kernel),
ok_B10_0021.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B10_0022.original (by decide +kernel),
⟨ok_B10_0023.original (by decide +kernel),
ok_B10_0024.original (by decide +kernel)⟩⟩,
⟨ok_B10_0025.original (by decide +kernel),
⟨ok_B10_0026.original (by decide +kernel),
ok_B11_0000.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B11_0001.original (by decide +kernel),
ok_B11_0002.original (by decide +kernel)⟩,
⟨ok_B11_0003.original (by decide +kernel),
⟨ok_B11_0004.original (by decide +kernel),
ok_B11_0005.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B11_0006.original (by decide +kernel),
⟨ok_B11_0007.original (by decide +kernel),
ok_B11_0008.original (by decide +kernel)⟩⟩,
⟨ok_B11_0009.original (by decide +kernel),
⟨ok_B11_0010.original (by decide +kernel),
ok_B11_0011.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B11_0012.original (by decide +kernel),
ok_B11_0013.original (by decide +kernel)⟩,
⟨ok_B11_0014.original (by decide +kernel),
⟨ok_B11_0015.original (by decide +kernel),
ok_B11_0016.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B11_0017.original (by decide +kernel),
⟨ok_B11_0018.original (by decide +kernel),
ok_B11_0019.original (by decide +kernel)⟩⟩,
⟨ok_B11_0020.original (by decide +kernel),
⟨ok_B11_0021.original (by decide +kernel),
ok_B11_0022.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B11_0023.original (by decide +kernel),
ok_B11_0024.original (by decide +kernel)⟩,
⟨ok_B11_0025.original (by decide +kernel),
⟨ok_B11_0026.original (by decide +kernel),
ok_B12_0000.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0001.original (by decide +kernel),
⟨ok_B12_0002.original (by decide +kernel),
ok_B12_0003.original (by decide +kernel)⟩⟩,
⟨ok_B12_0004.original (by decide +kernel),
⟨ok_B12_0005.original (by decide +kernel),
ok_B12_0006.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B12_0007.original (by decide +kernel),
⟨ok_B12_0008.original (by decide +kernel),
ok_B12_0009.original (by decide +kernel)⟩⟩,
⟨ok_B12_0010.original (by decide +kernel),
⟨ok_B12_0011.original (by decide +kernel),
ok_B12_0012.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0013.original (by decide +kernel),
⟨ok_B12_0014.original (by decide +kernel),
ok_B12_0015.original (by decide +kernel)⟩⟩,
⟨ok_B12_0016.original (by decide +kernel),
⟨ok_B12_0017.original (by decide +kernel),
ok_B12_0018.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨ok_B12_0019.original (by decide +kernel),
ok_B12_0020.original (by decide +kernel)⟩,
⟨ok_B12_0021.original (by decide +kernel),
⟨ok_B12_0022.original (by decide +kernel),
ok_B12_0023.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0024.original (by decide +kernel),
⟨ok_B12_0025.original (by decide +kernel),
ok_B12_0026.original (by decide +kernel)⟩⟩,
⟨ok_B12_0027.original (by decide +kernel),
⟨ok_B12_0028.original (by decide +kernel),
ok_B12_0029.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B12_0030.original (by decide +kernel),
ok_B12_0031.original (by decide +kernel)⟩,
⟨ok_B12_0032.original (by decide +kernel),
⟨ok_B12_0033.original (by decide +kernel),
ok_B12_0034.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0035.original (by decide +kernel),
⟨ok_B12_0036.original (by decide +kernel),
ok_B12_0037.original (by decide +kernel)⟩⟩,
⟨ok_B12_0038.original (by decide +kernel),
⟨ok_B12_0039.original (by decide +kernel),
ok_B12_0040.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B12_0041.original (by decide +kernel),
ok_B12_0042.original (by decide +kernel)⟩,
⟨ok_B12_0043.original (by decide +kernel),
⟨ok_B12_0044.original (by decide +kernel),
ok_B12_0045.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0046.original (by decide +kernel),
⟨ok_B12_0047.original (by decide +kernel),
ok_B12_0048.original (by decide +kernel)⟩⟩,
⟨ok_B12_0049.original (by decide +kernel),
⟨ok_B12_0050.original (by decide +kernel),
ok_B12_0051.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B12_0052.original (by decide +kernel),
ok_B12_0053.original (by decide +kernel)⟩,
⟨ok_B12_0054.original (by decide +kernel),
⟨ok_B12_0055.original (by decide +kernel),
ok_B12_0056.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0057.original (by decide +kernel),
⟨ok_B12_0058.original (by decide +kernel),
ok_B12_0059.original (by decide +kernel)⟩⟩,
⟨ok_B12_0060.original (by decide +kernel),
⟨ok_B12_0061.original (by decide +kernel),
ok_B12_0062.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B12_0063.original (by decide +kernel),
ok_B12_0064.original (by decide +kernel)⟩,
⟨ok_B12_0065.original (by decide +kernel),
⟨ok_B12_0066.original (by decide +kernel),
ok_B12_0067.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0068.original (by decide +kernel),
⟨ok_B12_0069.original (by decide +kernel),
ok_B12_0070.original (by decide +kernel)⟩⟩,
⟨ok_B12_0071.original (by decide +kernel),
⟨ok_B12_0072.original (by decide +kernel),
ok_B12_0073.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B12_0074.original (by decide +kernel),
ok_B12_0075.original (by decide +kernel)⟩,
⟨ok_B12_0076.original (by decide +kernel),
⟨ok_B12_0077.original (by decide +kernel),
ok_B12_0078.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0079.original (by decide +kernel),
⟨ok_B12_0080.original (by decide +kernel),
ok_B12_0081.original (by decide +kernel)⟩⟩,
⟨ok_B12_0082.original (by decide +kernel),
⟨ok_B12_0083.original (by decide +kernel),
ok_B12_0084.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B12_0085.original (by decide +kernel),
ok_B12_0086.original (by decide +kernel)⟩,
⟨ok_B12_0087.original (by decide +kernel),
⟨ok_B12_0088.original (by decide +kernel),
ok_B12_0089.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0090.original (by decide +kernel),
⟨ok_B12_0091.original (by decide +kernel),
ok_B12_0092.original (by decide +kernel)⟩⟩,
⟨ok_B12_0093.original (by decide +kernel),
⟨ok_B12_0094.original (by decide +kernel),
ok_B12_0095.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B12_0096.original (by decide +kernel),
⟨ok_B12_0097.original (by decide +kernel),
ok_B12_0098.original (by decide +kernel)⟩⟩,
⟨ok_B12_0099.original (by decide +kernel),
⟨ok_B12_0100.original (by decide +kernel),
ok_B12_0101.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B12_0102.original (by decide +kernel),
⟨ok_B12_0103.original (by decide +kernel),
ok_B12_0104.original (by decide +kernel)⟩⟩,
⟨ok_B12_0105.original (by decide +kernel),
⟨ok_B12_0106.original (by decide +kernel),
ok_B12_0107.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩
end LongReplay
