import ScaleWeights
import ScaleLeafA07_0019
import ScaleLeafA07_0038
import ScaleLeafA07_0057
import ScaleLeafA08_0000
import ScaleLeafA08_0019
import ScaleLeafA08_0038
import ScaleLeafA08_0057
import ScaleLeafA09_0000
import ScaleLeafA09_0019
import ScaleLeafA09_0038
import ScaleLeafA09_0057
import ScaleLeafA10_0000
import ScaleLeafA10_0018
import ScaleLeafA10_0036
import ScaleLeafA11_0000
import ScaleLeafA11_0017
import ScaleLeafA11_0034
import ScaleLeafA11_0051
import ScaleLeafA11_0068
import ScaleLeafA12_0000
import ScaleLeafA12_0016
import ScaleLeafA13_0000
import ScaleLeafA13_0016
import ScaleLeafA13_0032
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_A07_0019 :
((((((((p_A07_0019.Original ∧
p_A07_0020.Original) ∧
(p_A07_0021.Original ∧
(p_A07_0022.Original ∧
p_A07_0023.Original))) ∧
((p_A07_0024.Original ∧
p_A07_0025.Original) ∧
(p_A07_0026.Original ∧
(p_A07_0027.Original ∧
p_A07_0028.Original)))) ∧
(((p_A07_0029.Original ∧
p_A07_0030.Original) ∧
(p_A07_0031.Original ∧
(p_A07_0032.Original ∧
p_A07_0033.Original))) ∧
((p_A07_0034.Original ∧
(p_A07_0035.Original ∧
p_A07_0036.Original)) ∧
(p_A07_0037.Original ∧
(p_A07_0038.Original ∧
p_A07_0039.Original))))) ∧
((((p_A07_0040.Original ∧
p_A07_0041.Original) ∧
(p_A07_0042.Original ∧
(p_A07_0043.Original ∧
p_A07_0044.Original))) ∧
((p_A07_0045.Original ∧
(p_A07_0046.Original ∧
p_A07_0047.Original)) ∧
(p_A07_0048.Original ∧
(p_A07_0049.Original ∧
p_A07_0050.Original)))) ∧
(((p_A07_0051.Original ∧
p_A07_0052.Original) ∧
(p_A07_0053.Original ∧
(p_A07_0054.Original ∧
p_A07_0055.Original))) ∧
((p_A07_0056.Original ∧
(p_A07_0057.Original ∧
p_A07_0058.Original)) ∧
(p_A07_0059.Original ∧
(p_A07_0060.Original ∧
p_A07_0061.Original)))))) ∧
(((((p_A07_0062.Original ∧
p_A07_0063.Original) ∧
(p_A07_0064.Original ∧
(p_A08_0000.Original ∧
p_A08_0001.Original))) ∧
((p_A08_0002.Original ∧
p_A08_0003.Original) ∧
(p_A08_0004.Original ∧
(p_A08_0005.Original ∧
p_A08_0006.Original)))) ∧
(((p_A08_0007.Original ∧
p_A08_0008.Original) ∧
(p_A08_0009.Original ∧
(p_A08_0010.Original ∧
p_A08_0011.Original))) ∧
((p_A08_0012.Original ∧
(p_A08_0013.Original ∧
p_A08_0014.Original)) ∧
(p_A08_0015.Original ∧
(p_A08_0016.Original ∧
p_A08_0017.Original))))) ∧
((((p_A08_0018.Original ∧
p_A08_0019.Original) ∧
(p_A08_0020.Original ∧
(p_A08_0021.Original ∧
p_A08_0022.Original))) ∧
((p_A08_0023.Original ∧
(p_A08_0024.Original ∧
p_A08_0025.Original)) ∧
(p_A08_0026.Original ∧
(p_A08_0027.Original ∧
p_A08_0028.Original)))) ∧
(((p_A08_0029.Original ∧
p_A08_0030.Original) ∧
(p_A08_0031.Original ∧
(p_A08_0032.Original ∧
p_A08_0033.Original))) ∧
((p_A08_0034.Original ∧
(p_A08_0035.Original ∧
p_A08_0036.Original)) ∧
(p_A08_0037.Original ∧
(p_A08_0038.Original ∧
p_A08_0039.Original))))))) ∧
((((((p_A08_0040.Original ∧
p_A08_0041.Original) ∧
(p_A08_0042.Original ∧
(p_A08_0043.Original ∧
p_A08_0044.Original))) ∧
((p_A08_0045.Original ∧
p_A08_0046.Original) ∧
(p_A08_0047.Original ∧
(p_A08_0048.Original ∧
p_A08_0049.Original)))) ∧
(((p_A08_0050.Original ∧
p_A08_0051.Original) ∧
(p_A08_0052.Original ∧
(p_A08_0053.Original ∧
p_A08_0054.Original))) ∧
((p_A08_0055.Original ∧
(p_A08_0056.Original ∧
p_A08_0057.Original)) ∧
(p_A08_0058.Original ∧
(p_A08_0059.Original ∧
p_A08_0060.Original))))) ∧
((((p_A08_0061.Original ∧
p_A08_0062.Original) ∧
(p_A08_0063.Original ∧
(p_A08_0064.Original ∧
p_A08_0065.Original))) ∧
((p_A09_0000.Original ∧
(p_A09_0001.Original ∧
p_A09_0002.Original)) ∧
(p_A09_0003.Original ∧
(p_A09_0004.Original ∧
p_A09_0005.Original)))) ∧
(((p_A09_0006.Original ∧
p_A09_0007.Original) ∧
(p_A09_0008.Original ∧
(p_A09_0009.Original ∧
p_A09_0010.Original))) ∧
((p_A09_0011.Original ∧
(p_A09_0012.Original ∧
p_A09_0013.Original)) ∧
(p_A09_0014.Original ∧
(p_A09_0015.Original ∧
p_A09_0016.Original)))))) ∧
(((((p_A09_0017.Original ∧
p_A09_0018.Original) ∧
(p_A09_0019.Original ∧
(p_A09_0020.Original ∧
p_A09_0021.Original))) ∧
((p_A09_0022.Original ∧
(p_A09_0023.Original ∧
p_A09_0024.Original)) ∧
(p_A09_0025.Original ∧
(p_A09_0026.Original ∧
p_A09_0027.Original)))) ∧
(((p_A09_0028.Original ∧
p_A09_0029.Original) ∧
(p_A09_0030.Original ∧
(p_A09_0031.Original ∧
p_A09_0032.Original))) ∧
((p_A09_0033.Original ∧
(p_A09_0034.Original ∧
p_A09_0035.Original)) ∧
(p_A09_0036.Original ∧
(p_A09_0037.Original ∧
p_A09_0038.Original))))) ∧
((((p_A09_0039.Original ∧
p_A09_0040.Original) ∧
(p_A09_0041.Original ∧
(p_A09_0042.Original ∧
p_A09_0043.Original))) ∧
((p_A09_0044.Original ∧
(p_A09_0045.Original ∧
p_A09_0046.Original)) ∧
(p_A09_0047.Original ∧
(p_A09_0048.Original ∧
p_A09_0049.Original)))) ∧
(((p_A09_0050.Original ∧
p_A09_0051.Original) ∧
(p_A09_0052.Original ∧
(p_A09_0053.Original ∧
p_A09_0054.Original))) ∧
((p_A09_0055.Original ∧
(p_A09_0056.Original ∧
p_A09_0057.Original)) ∧
(p_A09_0058.Original ∧
(p_A09_0059.Original ∧
p_A09_0060.Original)))))))) ∧
(((((((p_A09_0061.Original ∧
p_A09_0062.Original) ∧
(p_A09_0063.Original ∧
(p_A09_0064.Original ∧
p_A09_0065.Original))) ∧
((p_A09_0066.Original ∧
p_A09_0067.Original) ∧
(p_A10_0000.Original ∧
(p_A10_0001.Original ∧
p_A10_0002.Original)))) ∧
(((p_A10_0003.Original ∧
p_A10_0004.Original) ∧
(p_A10_0005.Original ∧
(p_A10_0006.Original ∧
p_A10_0007.Original))) ∧
((p_A10_0008.Original ∧
(p_A10_0009.Original ∧
p_A10_0010.Original)) ∧
(p_A10_0011.Original ∧
(p_A10_0012.Original ∧
p_A10_0013.Original))))) ∧
((((p_A10_0014.Original ∧
p_A10_0015.Original) ∧
(p_A10_0016.Original ∧
(p_A10_0017.Original ∧
p_A10_0018.Original))) ∧
((p_A10_0019.Original ∧
(p_A10_0020.Original ∧
p_A10_0021.Original)) ∧
(p_A10_0022.Original ∧
(p_A10_0023.Original ∧
p_A10_0024.Original)))) ∧
(((p_A10_0025.Original ∧
p_A10_0026.Original) ∧
(p_A10_0027.Original ∧
(p_A10_0028.Original ∧
p_A10_0029.Original))) ∧
((p_A10_0030.Original ∧
(p_A10_0031.Original ∧
p_A10_0032.Original)) ∧
(p_A10_0033.Original ∧
(p_A10_0034.Original ∧
p_A10_0035.Original)))))) ∧
(((((p_A10_0036.Original ∧
p_A10_0037.Original) ∧
(p_A10_0038.Original ∧
(p_A11_0000.Original ∧
p_A11_0001.Original))) ∧
((p_A11_0002.Original ∧
p_A11_0003.Original) ∧
(p_A11_0004.Original ∧
(p_A11_0005.Original ∧
p_A11_0006.Original)))) ∧
(((p_A11_0007.Original ∧
p_A11_0008.Original) ∧
(p_A11_0009.Original ∧
(p_A11_0010.Original ∧
p_A11_0011.Original))) ∧
((p_A11_0012.Original ∧
(p_A11_0013.Original ∧
p_A11_0014.Original)) ∧
(p_A11_0015.Original ∧
(p_A11_0016.Original ∧
p_A11_0017.Original))))) ∧
((((p_A11_0018.Original ∧
p_A11_0019.Original) ∧
(p_A11_0020.Original ∧
(p_A11_0021.Original ∧
p_A11_0022.Original))) ∧
((p_A11_0023.Original ∧
(p_A11_0024.Original ∧
p_A11_0025.Original)) ∧
(p_A11_0026.Original ∧
(p_A11_0027.Original ∧
p_A11_0028.Original)))) ∧
(((p_A11_0029.Original ∧
p_A11_0030.Original) ∧
(p_A11_0031.Original ∧
(p_A11_0032.Original ∧
p_A11_0033.Original))) ∧
((p_A11_0034.Original ∧
(p_A11_0035.Original ∧
p_A11_0036.Original)) ∧
(p_A11_0037.Original ∧
(p_A11_0038.Original ∧
p_A11_0039.Original))))))) ∧
((((((p_A11_0040.Original ∧
p_A11_0041.Original) ∧
(p_A11_0042.Original ∧
(p_A11_0043.Original ∧
p_A11_0044.Original))) ∧
((p_A11_0045.Original ∧
p_A11_0046.Original) ∧
(p_A11_0047.Original ∧
(p_A11_0048.Original ∧
p_A11_0049.Original)))) ∧
(((p_A11_0050.Original ∧
p_A11_0051.Original) ∧
(p_A11_0052.Original ∧
(p_A11_0053.Original ∧
p_A11_0054.Original))) ∧
((p_A11_0055.Original ∧
(p_A11_0056.Original ∧
p_A11_0057.Original)) ∧
(p_A11_0058.Original ∧
(p_A11_0059.Original ∧
p_A11_0060.Original))))) ∧
((((p_A11_0061.Original ∧
p_A11_0062.Original) ∧
(p_A11_0063.Original ∧
(p_A11_0064.Original ∧
p_A11_0065.Original))) ∧
((p_A11_0066.Original ∧
(p_A11_0067.Original ∧
p_A11_0068.Original)) ∧
(p_A11_0069.Original ∧
(p_A11_0070.Original ∧
p_A11_0071.Original)))) ∧
(((p_A12_0000.Original ∧
p_A12_0001.Original) ∧
(p_A12_0002.Original ∧
(p_A12_0003.Original ∧
p_A12_0004.Original))) ∧
((p_A12_0005.Original ∧
(p_A12_0006.Original ∧
p_A12_0007.Original)) ∧
(p_A12_0008.Original ∧
(p_A12_0009.Original ∧
p_A12_0010.Original)))))) ∧
(((((p_A12_0011.Original ∧
p_A12_0012.Original) ∧
(p_A12_0013.Original ∧
(p_A12_0014.Original ∧
p_A12_0015.Original))) ∧
((p_A12_0016.Original ∧
(p_A12_0017.Original ∧
p_A12_0018.Original)) ∧
(p_A12_0019.Original ∧
(p_A12_0020.Original ∧
p_A13_0000.Original)))) ∧
(((p_A13_0001.Original ∧
p_A13_0002.Original) ∧
(p_A13_0003.Original ∧
(p_A13_0004.Original ∧
p_A13_0005.Original))) ∧
((p_A13_0006.Original ∧
(p_A13_0007.Original ∧
p_A13_0008.Original)) ∧
(p_A13_0009.Original ∧
(p_A13_0010.Original ∧
p_A13_0011.Original))))) ∧
((((p_A13_0012.Original ∧
p_A13_0013.Original) ∧
(p_A13_0014.Original ∧
(p_A13_0015.Original ∧
p_A13_0016.Original))) ∧
((p_A13_0017.Original ∧
(p_A13_0018.Original ∧
p_A13_0019.Original)) ∧
(p_A13_0020.Original ∧
(p_A13_0021.Original ∧
p_A13_0022.Original)))) ∧
(((p_A13_0023.Original ∧
p_A13_0024.Original) ∧
(p_A13_0025.Original ∧
(p_A13_0026.Original ∧
p_A13_0027.Original))) ∧
((p_A13_0028.Original ∧
(p_A13_0029.Original ∧
p_A13_0030.Original)) ∧
(p_A13_0031.Original ∧
(p_A13_0032.Original ∧
p_A13_0033.Original))))))))) :=
⟨⟨⟨⟨⟨⟨⟨⟨ok_A07_0019.original (by decide +kernel),
ok_A07_0020.original (by decide +kernel)⟩,
⟨ok_A07_0021.original (by decide +kernel),
⟨ok_A07_0022.original (by decide +kernel),
ok_A07_0023.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A07_0024.original (by decide +kernel),
ok_A07_0025.original (by decide +kernel)⟩,
⟨ok_A07_0026.original (by decide +kernel),
⟨ok_A07_0027.original (by decide +kernel),
ok_A07_0028.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A07_0029.original (by decide +kernel),
ok_A07_0030.original (by decide +kernel)⟩,
⟨ok_A07_0031.original (by decide +kernel),
⟨ok_A07_0032.original (by decide +kernel),
ok_A07_0033.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A07_0034.original (by decide +kernel),
⟨ok_A07_0035.original (by decide +kernel),
ok_A07_0036.original (by decide +kernel)⟩⟩,
⟨ok_A07_0037.original (by decide +kernel),
⟨ok_A07_0038.original (by decide +kernel),
ok_A07_0039.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A07_0040.original (by decide +kernel),
ok_A07_0041.original (by decide +kernel)⟩,
⟨ok_A07_0042.original (by decide +kernel),
⟨ok_A07_0043.original (by decide +kernel),
ok_A07_0044.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A07_0045.original (by decide +kernel),
⟨ok_A07_0046.original (by decide +kernel),
ok_A07_0047.original (by decide +kernel)⟩⟩,
⟨ok_A07_0048.original (by decide +kernel),
⟨ok_A07_0049.original (by decide +kernel),
ok_A07_0050.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A07_0051.original (by decide +kernel),
ok_A07_0052.original (by decide +kernel)⟩,
⟨ok_A07_0053.original (by decide +kernel),
⟨ok_A07_0054.original (by decide +kernel),
ok_A07_0055.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A07_0056.original (by decide +kernel),
⟨ok_A07_0057.original (by decide +kernel),
ok_A07_0058.original (by decide +kernel)⟩⟩,
⟨ok_A07_0059.original (by decide +kernel),
⟨ok_A07_0060.original (by decide +kernel),
ok_A07_0061.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_A07_0062.original (by decide +kernel),
ok_A07_0063.original (by decide +kernel)⟩,
⟨ok_A07_0064.original (by decide +kernel),
⟨ok_A08_0000.original (by decide +kernel),
ok_A08_0001.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A08_0002.original (by decide +kernel),
ok_A08_0003.original (by decide +kernel)⟩,
⟨ok_A08_0004.original (by decide +kernel),
⟨ok_A08_0005.original (by decide +kernel),
ok_A08_0006.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A08_0007.original (by decide +kernel),
ok_A08_0008.original (by decide +kernel)⟩,
⟨ok_A08_0009.original (by decide +kernel),
⟨ok_A08_0010.original (by decide +kernel),
ok_A08_0011.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A08_0012.original (by decide +kernel),
⟨ok_A08_0013.original (by decide +kernel),
ok_A08_0014.original (by decide +kernel)⟩⟩,
⟨ok_A08_0015.original (by decide +kernel),
⟨ok_A08_0016.original (by decide +kernel),
ok_A08_0017.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A08_0018.original (by decide +kernel),
ok_A08_0019.original (by decide +kernel)⟩,
⟨ok_A08_0020.original (by decide +kernel),
⟨ok_A08_0021.original (by decide +kernel),
ok_A08_0022.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A08_0023.original (by decide +kernel),
⟨ok_A08_0024.original (by decide +kernel),
ok_A08_0025.original (by decide +kernel)⟩⟩,
⟨ok_A08_0026.original (by decide +kernel),
⟨ok_A08_0027.original (by decide +kernel),
ok_A08_0028.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A08_0029.original (by decide +kernel),
ok_A08_0030.original (by decide +kernel)⟩,
⟨ok_A08_0031.original (by decide +kernel),
⟨ok_A08_0032.original (by decide +kernel),
ok_A08_0033.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A08_0034.original (by decide +kernel),
⟨ok_A08_0035.original (by decide +kernel),
ok_A08_0036.original (by decide +kernel)⟩⟩,
⟨ok_A08_0037.original (by decide +kernel),
⟨ok_A08_0038.original (by decide +kernel),
ok_A08_0039.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨ok_A08_0040.original (by decide +kernel),
ok_A08_0041.original (by decide +kernel)⟩,
⟨ok_A08_0042.original (by decide +kernel),
⟨ok_A08_0043.original (by decide +kernel),
ok_A08_0044.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A08_0045.original (by decide +kernel),
ok_A08_0046.original (by decide +kernel)⟩,
⟨ok_A08_0047.original (by decide +kernel),
⟨ok_A08_0048.original (by decide +kernel),
ok_A08_0049.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A08_0050.original (by decide +kernel),
ok_A08_0051.original (by decide +kernel)⟩,
⟨ok_A08_0052.original (by decide +kernel),
⟨ok_A08_0053.original (by decide +kernel),
ok_A08_0054.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A08_0055.original (by decide +kernel),
⟨ok_A08_0056.original (by decide +kernel),
ok_A08_0057.original (by decide +kernel)⟩⟩,
⟨ok_A08_0058.original (by decide +kernel),
⟨ok_A08_0059.original (by decide +kernel),
ok_A08_0060.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A08_0061.original (by decide +kernel),
ok_A08_0062.original (by decide +kernel)⟩,
⟨ok_A08_0063.original (by decide +kernel),
⟨ok_A08_0064.original (by decide +kernel),
ok_A08_0065.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A09_0000.original (by decide +kernel),
⟨ok_A09_0001.original (by decide +kernel),
ok_A09_0002.original (by decide +kernel)⟩⟩,
⟨ok_A09_0003.original (by decide +kernel),
⟨ok_A09_0004.original (by decide +kernel),
ok_A09_0005.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A09_0006.original (by decide +kernel),
ok_A09_0007.original (by decide +kernel)⟩,
⟨ok_A09_0008.original (by decide +kernel),
⟨ok_A09_0009.original (by decide +kernel),
ok_A09_0010.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A09_0011.original (by decide +kernel),
⟨ok_A09_0012.original (by decide +kernel),
ok_A09_0013.original (by decide +kernel)⟩⟩,
⟨ok_A09_0014.original (by decide +kernel),
⟨ok_A09_0015.original (by decide +kernel),
ok_A09_0016.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_A09_0017.original (by decide +kernel),
ok_A09_0018.original (by decide +kernel)⟩,
⟨ok_A09_0019.original (by decide +kernel),
⟨ok_A09_0020.original (by decide +kernel),
ok_A09_0021.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A09_0022.original (by decide +kernel),
⟨ok_A09_0023.original (by decide +kernel),
ok_A09_0024.original (by decide +kernel)⟩⟩,
⟨ok_A09_0025.original (by decide +kernel),
⟨ok_A09_0026.original (by decide +kernel),
ok_A09_0027.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A09_0028.original (by decide +kernel),
ok_A09_0029.original (by decide +kernel)⟩,
⟨ok_A09_0030.original (by decide +kernel),
⟨ok_A09_0031.original (by decide +kernel),
ok_A09_0032.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A09_0033.original (by decide +kernel),
⟨ok_A09_0034.original (by decide +kernel),
ok_A09_0035.original (by decide +kernel)⟩⟩,
⟨ok_A09_0036.original (by decide +kernel),
⟨ok_A09_0037.original (by decide +kernel),
ok_A09_0038.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A09_0039.original (by decide +kernel),
ok_A09_0040.original (by decide +kernel)⟩,
⟨ok_A09_0041.original (by decide +kernel),
⟨ok_A09_0042.original (by decide +kernel),
ok_A09_0043.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A09_0044.original (by decide +kernel),
⟨ok_A09_0045.original (by decide +kernel),
ok_A09_0046.original (by decide +kernel)⟩⟩,
⟨ok_A09_0047.original (by decide +kernel),
⟨ok_A09_0048.original (by decide +kernel),
ok_A09_0049.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A09_0050.original (by decide +kernel),
ok_A09_0051.original (by decide +kernel)⟩,
⟨ok_A09_0052.original (by decide +kernel),
⟨ok_A09_0053.original (by decide +kernel),
ok_A09_0054.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A09_0055.original (by decide +kernel),
⟨ok_A09_0056.original (by decide +kernel),
ok_A09_0057.original (by decide +kernel)⟩⟩,
⟨ok_A09_0058.original (by decide +kernel),
⟨ok_A09_0059.original (by decide +kernel),
ok_A09_0060.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨⟨ok_A09_0061.original (by decide +kernel),
ok_A09_0062.original (by decide +kernel)⟩,
⟨ok_A09_0063.original (by decide +kernel),
⟨ok_A09_0064.original (by decide +kernel),
ok_A09_0065.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A09_0066.original (by decide +kernel),
ok_A09_0067.original (by decide +kernel)⟩,
⟨ok_A10_0000.original (by decide +kernel),
⟨ok_A10_0001.original (by decide +kernel),
ok_A10_0002.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A10_0003.original (by decide +kernel),
ok_A10_0004.original (by decide +kernel)⟩,
⟨ok_A10_0005.original (by decide +kernel),
⟨ok_A10_0006.original (by decide +kernel),
ok_A10_0007.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A10_0008.original (by decide +kernel),
⟨ok_A10_0009.original (by decide +kernel),
ok_A10_0010.original (by decide +kernel)⟩⟩,
⟨ok_A10_0011.original (by decide +kernel),
⟨ok_A10_0012.original (by decide +kernel),
ok_A10_0013.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A10_0014.original (by decide +kernel),
ok_A10_0015.original (by decide +kernel)⟩,
⟨ok_A10_0016.original (by decide +kernel),
⟨ok_A10_0017.original (by decide +kernel),
ok_A10_0018.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A10_0019.original (by decide +kernel),
⟨ok_A10_0020.original (by decide +kernel),
ok_A10_0021.original (by decide +kernel)⟩⟩,
⟨ok_A10_0022.original (by decide +kernel),
⟨ok_A10_0023.original (by decide +kernel),
ok_A10_0024.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A10_0025.original (by decide +kernel),
ok_A10_0026.original (by decide +kernel)⟩,
⟨ok_A10_0027.original (by decide +kernel),
⟨ok_A10_0028.original (by decide +kernel),
ok_A10_0029.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A10_0030.original (by decide +kernel),
⟨ok_A10_0031.original (by decide +kernel),
ok_A10_0032.original (by decide +kernel)⟩⟩,
⟨ok_A10_0033.original (by decide +kernel),
⟨ok_A10_0034.original (by decide +kernel),
ok_A10_0035.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_A10_0036.original (by decide +kernel),
ok_A10_0037.original (by decide +kernel)⟩,
⟨ok_A10_0038.original (by decide +kernel),
⟨ok_A11_0000.original (by decide +kernel),
ok_A11_0001.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A11_0002.original (by decide +kernel),
ok_A11_0003.original (by decide +kernel)⟩,
⟨ok_A11_0004.original (by decide +kernel),
⟨ok_A11_0005.original (by decide +kernel),
ok_A11_0006.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A11_0007.original (by decide +kernel),
ok_A11_0008.original (by decide +kernel)⟩,
⟨ok_A11_0009.original (by decide +kernel),
⟨ok_A11_0010.original (by decide +kernel),
ok_A11_0011.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A11_0012.original (by decide +kernel),
⟨ok_A11_0013.original (by decide +kernel),
ok_A11_0014.original (by decide +kernel)⟩⟩,
⟨ok_A11_0015.original (by decide +kernel),
⟨ok_A11_0016.original (by decide +kernel),
ok_A11_0017.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A11_0018.original (by decide +kernel),
ok_A11_0019.original (by decide +kernel)⟩,
⟨ok_A11_0020.original (by decide +kernel),
⟨ok_A11_0021.original (by decide +kernel),
ok_A11_0022.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A11_0023.original (by decide +kernel),
⟨ok_A11_0024.original (by decide +kernel),
ok_A11_0025.original (by decide +kernel)⟩⟩,
⟨ok_A11_0026.original (by decide +kernel),
⟨ok_A11_0027.original (by decide +kernel),
ok_A11_0028.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A11_0029.original (by decide +kernel),
ok_A11_0030.original (by decide +kernel)⟩,
⟨ok_A11_0031.original (by decide +kernel),
⟨ok_A11_0032.original (by decide +kernel),
ok_A11_0033.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A11_0034.original (by decide +kernel),
⟨ok_A11_0035.original (by decide +kernel),
ok_A11_0036.original (by decide +kernel)⟩⟩,
⟨ok_A11_0037.original (by decide +kernel),
⟨ok_A11_0038.original (by decide +kernel),
ok_A11_0039.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨ok_A11_0040.original (by decide +kernel),
ok_A11_0041.original (by decide +kernel)⟩,
⟨ok_A11_0042.original (by decide +kernel),
⟨ok_A11_0043.original (by decide +kernel),
ok_A11_0044.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A11_0045.original (by decide +kernel),
ok_A11_0046.original (by decide +kernel)⟩,
⟨ok_A11_0047.original (by decide +kernel),
⟨ok_A11_0048.original (by decide +kernel),
ok_A11_0049.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A11_0050.original (by decide +kernel),
ok_A11_0051.original (by decide +kernel)⟩,
⟨ok_A11_0052.original (by decide +kernel),
⟨ok_A11_0053.original (by decide +kernel),
ok_A11_0054.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A11_0055.original (by decide +kernel),
⟨ok_A11_0056.original (by decide +kernel),
ok_A11_0057.original (by decide +kernel)⟩⟩,
⟨ok_A11_0058.original (by decide +kernel),
⟨ok_A11_0059.original (by decide +kernel),
ok_A11_0060.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A11_0061.original (by decide +kernel),
ok_A11_0062.original (by decide +kernel)⟩,
⟨ok_A11_0063.original (by decide +kernel),
⟨ok_A11_0064.original (by decide +kernel),
ok_A11_0065.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A11_0066.original (by decide +kernel),
⟨ok_A11_0067.original (by decide +kernel),
ok_A11_0068.original (by decide +kernel)⟩⟩,
⟨ok_A11_0069.original (by decide +kernel),
⟨ok_A11_0070.original (by decide +kernel),
ok_A11_0071.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A12_0000.original (by decide +kernel),
ok_A12_0001.original (by decide +kernel)⟩,
⟨ok_A12_0002.original (by decide +kernel),
⟨ok_A12_0003.original (by decide +kernel),
ok_A12_0004.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A12_0005.original (by decide +kernel),
⟨ok_A12_0006.original (by decide +kernel),
ok_A12_0007.original (by decide +kernel)⟩⟩,
⟨ok_A12_0008.original (by decide +kernel),
⟨ok_A12_0009.original (by decide +kernel),
ok_A12_0010.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_A12_0011.original (by decide +kernel),
ok_A12_0012.original (by decide +kernel)⟩,
⟨ok_A12_0013.original (by decide +kernel),
⟨ok_A12_0014.original (by decide +kernel),
ok_A12_0015.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A12_0016.original (by decide +kernel),
⟨ok_A12_0017.original (by decide +kernel),
ok_A12_0018.original (by decide +kernel)⟩⟩,
⟨ok_A12_0019.original (by decide +kernel),
⟨ok_A12_0020.original (by decide +kernel),
ok_A13_0000.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A13_0001.original (by decide +kernel),
ok_A13_0002.original (by decide +kernel)⟩,
⟨ok_A13_0003.original (by decide +kernel),
⟨ok_A13_0004.original (by decide +kernel),
ok_A13_0005.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A13_0006.original (by decide +kernel),
⟨ok_A13_0007.original (by decide +kernel),
ok_A13_0008.original (by decide +kernel)⟩⟩,
⟨ok_A13_0009.original (by decide +kernel),
⟨ok_A13_0010.original (by decide +kernel),
ok_A13_0011.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A13_0012.original (by decide +kernel),
ok_A13_0013.original (by decide +kernel)⟩,
⟨ok_A13_0014.original (by decide +kernel),
⟨ok_A13_0015.original (by decide +kernel),
ok_A13_0016.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A13_0017.original (by decide +kernel),
⟨ok_A13_0018.original (by decide +kernel),
ok_A13_0019.original (by decide +kernel)⟩⟩,
⟨ok_A13_0020.original (by decide +kernel),
⟨ok_A13_0021.original (by decide +kernel),
ok_A13_0022.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A13_0023.original (by decide +kernel),
ok_A13_0024.original (by decide +kernel)⟩,
⟨ok_A13_0025.original (by decide +kernel),
⟨ok_A13_0026.original (by decide +kernel),
ok_A13_0027.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A13_0028.original (by decide +kernel),
⟨ok_A13_0029.original (by decide +kernel),
ok_A13_0030.original (by decide +kernel)⟩⟩,
⟨ok_A13_0031.original (by decide +kernel),
⟨ok_A13_0032.original (by decide +kernel),
ok_A13_0033.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩⟩
end LongReplay
