import ScaleWeights
import ScaleLeafA14_0000
import ScaleLeafA14_0015
import ScaleLeafA14_0030
import ScaleLeafA14_0045
import ScaleLeafA15_0000
import ScaleLeafA15_0015
import ScaleLeafA15_0030
import ScaleLeafA16_0000
import ScaleLeafA16_0004
import ScaleLeafA16_0008
import ScaleLeafA16_0012
import ScaleLeafA16_0016
import ScaleLeafA16_0020
import ScaleLeafA16_0024
import ScaleLeafA16_0028
import ScaleLeafA16_0032
import ScaleLeafB01_0000
import ScaleLeafB02_0000
import ScaleLeafB03_0000
import ScaleLeafB04_0000
import ScaleLeafB05_0000
import ScaleLeafB06_0000
import ScaleLeafB07_0000
import ScaleLeafB08_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_A14_0000 :
(((((((p_A14_0000.Original ∧
(p_A14_0001.Original ∧
p_A14_0002.Original)) ∧
(p_A14_0003.Original ∧
(p_A14_0004.Original ∧
p_A14_0005.Original))) ∧
((p_A14_0006.Original ∧
(p_A14_0007.Original ∧
p_A14_0008.Original)) ∧
((p_A14_0009.Original ∧
p_A14_0010.Original) ∧
(p_A14_0011.Original ∧
p_A14_0012.Original)))) ∧
(((p_A14_0013.Original ∧
(p_A14_0014.Original ∧
p_A14_0015.Original)) ∧
((p_A14_0016.Original ∧
p_A14_0017.Original) ∧
(p_A14_0018.Original ∧
p_A14_0019.Original))) ∧
((p_A14_0020.Original ∧
(p_A14_0021.Original ∧
p_A14_0022.Original)) ∧
((p_A14_0023.Original ∧
p_A14_0024.Original) ∧
(p_A14_0025.Original ∧
p_A14_0026.Original))))) ∧
((((p_A14_0027.Original ∧
(p_A14_0028.Original ∧
p_A14_0029.Original)) ∧
((p_A14_0030.Original ∧
p_A14_0031.Original) ∧
(p_A14_0032.Original ∧
p_A14_0033.Original))) ∧
((p_A14_0034.Original ∧
(p_A14_0035.Original ∧
p_A14_0036.Original)) ∧
((p_A14_0037.Original ∧
p_A14_0038.Original) ∧
(p_A14_0039.Original ∧
p_A14_0040.Original)))) ∧
(((p_A14_0041.Original ∧
(p_A14_0042.Original ∧
p_A14_0043.Original)) ∧
((p_A14_0044.Original ∧
p_A14_0045.Original) ∧
(p_A14_0046.Original ∧
p_A14_0047.Original))) ∧
((p_A14_0048.Original ∧
(p_A14_0049.Original ∧
p_A14_0050.Original)) ∧
((p_A14_0051.Original ∧
p_A14_0052.Original) ∧
(p_A14_0053.Original ∧
p_A14_0054.Original)))))) ∧
(((((p_A14_0055.Original ∧
(p_A14_0056.Original ∧
p_A15_0000.Original)) ∧
(p_A15_0001.Original ∧
(p_A15_0002.Original ∧
p_A15_0003.Original))) ∧
((p_A15_0004.Original ∧
(p_A15_0005.Original ∧
p_A15_0006.Original)) ∧
((p_A15_0007.Original ∧
p_A15_0008.Original) ∧
(p_A15_0009.Original ∧
p_A15_0010.Original)))) ∧
(((p_A15_0011.Original ∧
(p_A15_0012.Original ∧
p_A15_0013.Original)) ∧
((p_A15_0014.Original ∧
p_A15_0015.Original) ∧
(p_A15_0016.Original ∧
p_A15_0017.Original))) ∧
((p_A15_0018.Original ∧
(p_A15_0019.Original ∧
p_A15_0020.Original)) ∧
((p_A15_0021.Original ∧
p_A15_0022.Original) ∧
(p_A15_0023.Original ∧
p_A15_0024.Original))))) ∧
((((p_A15_0025.Original ∧
(p_A15_0026.Original ∧
p_A15_0027.Original)) ∧
((p_A15_0028.Original ∧
p_A15_0029.Original) ∧
(p_A15_0030.Original ∧
p_A15_0031.Original))) ∧
((p_A15_0032.Original ∧
(p_A16_0000.Original ∧
p_A16_0001.Original)) ∧
((p_A16_0002.Original ∧
p_A16_0003.Original) ∧
(p_A16_0004.Original ∧
p_A16_0005.Original)))) ∧
(((p_A16_0006.Original ∧
(p_A16_0007.Original ∧
p_A16_0008.Original)) ∧
((p_A16_0009.Original ∧
p_A16_0010.Original) ∧
(p_A16_0011.Original ∧
p_A16_0012.Original))) ∧
((p_A16_0013.Original ∧
(p_A16_0014.Original ∧
p_A16_0015.Original)) ∧
((p_A16_0016.Original ∧
p_A16_0017.Original) ∧
(p_A16_0018.Original ∧
p_A16_0019.Original))))))) ∧
((((((p_A16_0020.Original ∧
(p_A16_0021.Original ∧
p_A16_0022.Original)) ∧
(p_A16_0023.Original ∧
(p_A16_0024.Original ∧
p_A16_0025.Original))) ∧
((p_A16_0026.Original ∧
(p_A16_0027.Original ∧
p_A16_0028.Original)) ∧
((p_A16_0029.Original ∧
p_A16_0030.Original) ∧
(p_A16_0031.Original ∧
p_A16_0032.Original)))) ∧
(((p_A16_0033.Original ∧
(p_A16_0034.Original ∧
p_A16_0035.Original)) ∧
((p_B01_0000.Original ∧
p_B02_0000.Original) ∧
(p_B02_0001.Original ∧
p_B03_0000.Original))) ∧
((p_B03_0001.Original ∧
(p_B03_0002.Original ∧
p_B03_0003.Original)) ∧
((p_B03_0004.Original ∧
p_B03_0005.Original) ∧
(p_B03_0006.Original ∧
p_B03_0007.Original))))) ∧
((((p_B03_0008.Original ∧
(p_B03_0009.Original ∧
p_B04_0000.Original)) ∧
((p_B04_0001.Original ∧
p_B04_0002.Original) ∧
(p_B04_0003.Original ∧
p_B04_0004.Original))) ∧
((p_B04_0005.Original ∧
(p_B04_0006.Original ∧
p_B04_0007.Original)) ∧
((p_B04_0008.Original ∧
p_B04_0009.Original) ∧
(p_B04_0010.Original ∧
p_B04_0011.Original)))) ∧
(((p_B04_0012.Original ∧
(p_B04_0013.Original ∧
p_B04_0014.Original)) ∧
((p_B05_0000.Original ∧
p_B05_0001.Original) ∧
(p_B05_0002.Original ∧
p_B05_0003.Original))) ∧
((p_B05_0004.Original ∧
(p_B05_0005.Original ∧
p_B05_0006.Original)) ∧
((p_B05_0007.Original ∧
p_B05_0008.Original) ∧
(p_B05_0009.Original ∧
p_B05_0010.Original)))))) ∧
(((((p_B06_0000.Original ∧
(p_B06_0001.Original ∧
p_B06_0002.Original)) ∧
(p_B06_0003.Original ∧
(p_B06_0004.Original ∧
p_B06_0005.Original))) ∧
((p_B06_0006.Original ∧
(p_B06_0007.Original ∧
p_B06_0008.Original)) ∧
((p_B06_0009.Original ∧
p_B06_0010.Original) ∧
(p_B06_0011.Original ∧
p_B06_0012.Original)))) ∧
(((p_B06_0013.Original ∧
(p_B06_0014.Original ∧
p_B07_0000.Original)) ∧
((p_B07_0001.Original ∧
p_B07_0002.Original) ∧
(p_B07_0003.Original ∧
p_B07_0004.Original))) ∧
((p_B07_0005.Original ∧
(p_B07_0006.Original ∧
p_B07_0007.Original)) ∧
((p_B07_0008.Original ∧
p_B07_0009.Original) ∧
(p_B07_0010.Original ∧
p_B07_0011.Original))))) ∧
((((p_B07_0012.Original ∧
(p_B07_0013.Original ∧
p_B07_0014.Original)) ∧
((p_B07_0015.Original ∧
p_B07_0016.Original) ∧
(p_B07_0017.Original ∧
p_B07_0018.Original))) ∧
((p_B07_0019.Original ∧
(p_B07_0020.Original ∧
p_B08_0000.Original)) ∧
((p_B08_0001.Original ∧
p_B08_0002.Original) ∧
(p_B08_0003.Original ∧
p_B08_0004.Original)))) ∧
(((p_B08_0005.Original ∧
(p_B08_0006.Original ∧
p_B08_0007.Original)) ∧
((p_B08_0008.Original ∧
p_B08_0009.Original) ∧
(p_B08_0010.Original ∧
p_B08_0011.Original))) ∧
((p_B08_0012.Original ∧
(p_B08_0013.Original ∧
p_B08_0014.Original)) ∧
((p_B08_0015.Original ∧
p_B08_0016.Original) ∧
(p_B08_0017.Original ∧
p_B08_0018.Original)))))))) :=
⟨⟨⟨⟨⟨⟨⟨ok_A14_0000.original (by decide +kernel),
⟨ok_A14_0001.original (by decide +kernel),
ok_A14_0002.original (by decide +kernel)⟩⟩,
⟨ok_A14_0003.original (by decide +kernel),
⟨ok_A14_0004.original (by decide +kernel),
ok_A14_0005.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A14_0006.original (by decide +kernel),
⟨ok_A14_0007.original (by decide +kernel),
ok_A14_0008.original (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0009.original (by decide +kernel),
ok_A14_0010.original (by decide +kernel)⟩,
⟨ok_A14_0011.original (by decide +kernel),
ok_A14_0012.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A14_0013.original (by decide +kernel),
⟨ok_A14_0014.original (by decide +kernel),
ok_A14_0015.original (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0016.original (by decide +kernel),
ok_A14_0017.original (by decide +kernel)⟩,
⟨ok_A14_0018.original (by decide +kernel),
ok_A14_0019.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A14_0020.original (by decide +kernel),
⟨ok_A14_0021.original (by decide +kernel),
ok_A14_0022.original (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0023.original (by decide +kernel),
ok_A14_0024.original (by decide +kernel)⟩,
⟨ok_A14_0025.original (by decide +kernel),
ok_A14_0026.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A14_0027.original (by decide +kernel),
⟨ok_A14_0028.original (by decide +kernel),
ok_A14_0029.original (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0030.original (by decide +kernel),
ok_A14_0031.original (by decide +kernel)⟩,
⟨ok_A14_0032.original (by decide +kernel),
ok_A14_0033.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A14_0034.original (by decide +kernel),
⟨ok_A14_0035.original (by decide +kernel),
ok_A14_0036.original (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0037.original (by decide +kernel),
ok_A14_0038.original (by decide +kernel)⟩,
⟨ok_A14_0039.original (by decide +kernel),
ok_A14_0040.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A14_0041.original (by decide +kernel),
⟨ok_A14_0042.original (by decide +kernel),
ok_A14_0043.original (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0044.original (by decide +kernel),
ok_A14_0045.original (by decide +kernel)⟩,
⟨ok_A14_0046.original (by decide +kernel),
ok_A14_0047.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A14_0048.original (by decide +kernel),
⟨ok_A14_0049.original (by decide +kernel),
ok_A14_0050.original (by decide +kernel)⟩⟩,
⟨⟨ok_A14_0051.original (by decide +kernel),
ok_A14_0052.original (by decide +kernel)⟩,
⟨ok_A14_0053.original (by decide +kernel),
ok_A14_0054.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_A14_0055.original (by decide +kernel),
⟨ok_A14_0056.original (by decide +kernel),
ok_A15_0000.original (by decide +kernel)⟩⟩,
⟨ok_A15_0001.original (by decide +kernel),
⟨ok_A15_0002.original (by decide +kernel),
ok_A15_0003.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A15_0004.original (by decide +kernel),
⟨ok_A15_0005.original (by decide +kernel),
ok_A15_0006.original (by decide +kernel)⟩⟩,
⟨⟨ok_A15_0007.original (by decide +kernel),
ok_A15_0008.original (by decide +kernel)⟩,
⟨ok_A15_0009.original (by decide +kernel),
ok_A15_0010.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A15_0011.original (by decide +kernel),
⟨ok_A15_0012.original (by decide +kernel),
ok_A15_0013.original (by decide +kernel)⟩⟩,
⟨⟨ok_A15_0014.original (by decide +kernel),
ok_A15_0015.original (by decide +kernel)⟩,
⟨ok_A15_0016.original (by decide +kernel),
ok_A15_0017.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A15_0018.original (by decide +kernel),
⟨ok_A15_0019.original (by decide +kernel),
ok_A15_0020.original (by decide +kernel)⟩⟩,
⟨⟨ok_A15_0021.original (by decide +kernel),
ok_A15_0022.original (by decide +kernel)⟩,
⟨ok_A15_0023.original (by decide +kernel),
ok_A15_0024.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A15_0025.original (by decide +kernel),
⟨ok_A15_0026.original (by decide +kernel),
ok_A15_0027.original (by decide +kernel)⟩⟩,
⟨⟨ok_A15_0028.original (by decide +kernel),
ok_A15_0029.original (by decide +kernel)⟩,
⟨ok_A15_0030.original (by decide +kernel),
ok_A15_0031.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A15_0032.original (by decide +kernel),
⟨ok_A16_0000.original (by decide +kernel),
ok_A16_0001.original (by decide +kernel)⟩⟩,
⟨⟨ok_A16_0002.original (by decide +kernel),
ok_A16_0003.original (by decide +kernel)⟩,
⟨ok_A16_0004.original (by decide +kernel),
ok_A16_0005.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A16_0006.original (by decide +kernel),
⟨ok_A16_0007.original (by decide +kernel),
ok_A16_0008.original (by decide +kernel)⟩⟩,
⟨⟨ok_A16_0009.original (by decide +kernel),
ok_A16_0010.original (by decide +kernel)⟩,
⟨ok_A16_0011.original (by decide +kernel),
ok_A16_0012.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A16_0013.original (by decide +kernel),
⟨ok_A16_0014.original (by decide +kernel),
ok_A16_0015.original (by decide +kernel)⟩⟩,
⟨⟨ok_A16_0016.original (by decide +kernel),
ok_A16_0017.original (by decide +kernel)⟩,
⟨ok_A16_0018.original (by decide +kernel),
ok_A16_0019.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨ok_A16_0020.original (by decide +kernel),
⟨ok_A16_0021.original (by decide +kernel),
ok_A16_0022.original (by decide +kernel)⟩⟩,
⟨ok_A16_0023.original (by decide +kernel),
⟨ok_A16_0024.original (by decide +kernel),
ok_A16_0025.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_A16_0026.original (by decide +kernel),
⟨ok_A16_0027.original (by decide +kernel),
ok_A16_0028.original (by decide +kernel)⟩⟩,
⟨⟨ok_A16_0029.original (by decide +kernel),
ok_A16_0030.original (by decide +kernel)⟩,
⟨ok_A16_0031.original (by decide +kernel),
ok_A16_0032.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_A16_0033.original (by decide +kernel),
⟨ok_A16_0034.original (by decide +kernel),
ok_A16_0035.original (by decide +kernel)⟩⟩,
⟨⟨ok_B01_0000.original (by decide +kernel),
ok_B02_0000.original (by decide +kernel)⟩,
⟨ok_B02_0001.original (by decide +kernel),
ok_B03_0000.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B03_0001.original (by decide +kernel),
⟨ok_B03_0002.original (by decide +kernel),
ok_B03_0003.original (by decide +kernel)⟩⟩,
⟨⟨ok_B03_0004.original (by decide +kernel),
ok_B03_0005.original (by decide +kernel)⟩,
⟨ok_B03_0006.original (by decide +kernel),
ok_B03_0007.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B03_0008.original (by decide +kernel),
⟨ok_B03_0009.original (by decide +kernel),
ok_B04_0000.original (by decide +kernel)⟩⟩,
⟨⟨ok_B04_0001.original (by decide +kernel),
ok_B04_0002.original (by decide +kernel)⟩,
⟨ok_B04_0003.original (by decide +kernel),
ok_B04_0004.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B04_0005.original (by decide +kernel),
⟨ok_B04_0006.original (by decide +kernel),
ok_B04_0007.original (by decide +kernel)⟩⟩,
⟨⟨ok_B04_0008.original (by decide +kernel),
ok_B04_0009.original (by decide +kernel)⟩,
⟨ok_B04_0010.original (by decide +kernel),
ok_B04_0011.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B04_0012.original (by decide +kernel),
⟨ok_B04_0013.original (by decide +kernel),
ok_B04_0014.original (by decide +kernel)⟩⟩,
⟨⟨ok_B05_0000.original (by decide +kernel),
ok_B05_0001.original (by decide +kernel)⟩,
⟨ok_B05_0002.original (by decide +kernel),
ok_B05_0003.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B05_0004.original (by decide +kernel),
⟨ok_B05_0005.original (by decide +kernel),
ok_B05_0006.original (by decide +kernel)⟩⟩,
⟨⟨ok_B05_0007.original (by decide +kernel),
ok_B05_0008.original (by decide +kernel)⟩,
⟨ok_B05_0009.original (by decide +kernel),
ok_B05_0010.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B06_0000.original (by decide +kernel),
⟨ok_B06_0001.original (by decide +kernel),
ok_B06_0002.original (by decide +kernel)⟩⟩,
⟨ok_B06_0003.original (by decide +kernel),
⟨ok_B06_0004.original (by decide +kernel),
ok_B06_0005.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B06_0006.original (by decide +kernel),
⟨ok_B06_0007.original (by decide +kernel),
ok_B06_0008.original (by decide +kernel)⟩⟩,
⟨⟨ok_B06_0009.original (by decide +kernel),
ok_B06_0010.original (by decide +kernel)⟩,
⟨ok_B06_0011.original (by decide +kernel),
ok_B06_0012.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B06_0013.original (by decide +kernel),
⟨ok_B06_0014.original (by decide +kernel),
ok_B07_0000.original (by decide +kernel)⟩⟩,
⟨⟨ok_B07_0001.original (by decide +kernel),
ok_B07_0002.original (by decide +kernel)⟩,
⟨ok_B07_0003.original (by decide +kernel),
ok_B07_0004.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B07_0005.original (by decide +kernel),
⟨ok_B07_0006.original (by decide +kernel),
ok_B07_0007.original (by decide +kernel)⟩⟩,
⟨⟨ok_B07_0008.original (by decide +kernel),
ok_B07_0009.original (by decide +kernel)⟩,
⟨ok_B07_0010.original (by decide +kernel),
ok_B07_0011.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B07_0012.original (by decide +kernel),
⟨ok_B07_0013.original (by decide +kernel),
ok_B07_0014.original (by decide +kernel)⟩⟩,
⟨⟨ok_B07_0015.original (by decide +kernel),
ok_B07_0016.original (by decide +kernel)⟩,
⟨ok_B07_0017.original (by decide +kernel),
ok_B07_0018.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B07_0019.original (by decide +kernel),
⟨ok_B07_0020.original (by decide +kernel),
ok_B08_0000.original (by decide +kernel)⟩⟩,
⟨⟨ok_B08_0001.original (by decide +kernel),
ok_B08_0002.original (by decide +kernel)⟩,
⟨ok_B08_0003.original (by decide +kernel),
ok_B08_0004.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B08_0005.original (by decide +kernel),
⟨ok_B08_0006.original (by decide +kernel),
ok_B08_0007.original (by decide +kernel)⟩⟩,
⟨⟨ok_B08_0008.original (by decide +kernel),
ok_B08_0009.original (by decide +kernel)⟩,
⟨ok_B08_0010.original (by decide +kernel),
ok_B08_0011.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B08_0012.original (by decide +kernel),
⟨ok_B08_0013.original (by decide +kernel),
ok_B08_0014.original (by decide +kernel)⟩⟩,
⟨⟨ok_B08_0015.original (by decide +kernel),
ok_B08_0016.original (by decide +kernel)⟩,
⟨ok_B08_0017.original (by decide +kernel),
ok_B08_0018.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩
end LongReplay
