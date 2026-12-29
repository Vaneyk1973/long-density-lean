import ScaleWeights
import ScaleLeafC04_0000
import ScaleLeafC05_0000
import ScaleLeafC06_0000
import ScaleLeafC07_0000
import ScaleLeafC08_0000
import ScaleLeafC09_0000
import ScaleLeafC10_0000
import ScaleLeafC11_0000
import ScaleLeafC12_0000
import ScaleLeafC13_0000
import ScaleLeafC14_0000
import ScaleLeafC15_0000
import ScaleLeafD01_0000
import ScaleLeafD01_0016
import ScaleLeafD02_0000
import ScaleLeafD02_0015
import ScaleLeafE01_0000
import ScaleLeafE02_0000
import ScaleLeafE03_0000
import ScaleLeafE04_0000
import ScaleLeafE05_0000
import ScaleLeafG01_0000
import ScaleLeafG01_0013
import ScaleLeafG01_0026
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_C04_0000 :
(((((((p_C04_0000.Original ∧
p_C05_0000.Original) ∧
(p_C05_0001.Original ∧
p_C06_0000.Original)) ∧
((p_C06_0001.Original ∧
p_C06_0002.Original) ∧
(p_C07_0000.Original ∧
(p_C07_0001.Original ∧
p_C07_0002.Original)))) ∧
(((p_C08_0000.Original ∧
p_C08_0001.Original) ∧
(p_C08_0002.Original ∧
p_C09_0000.Original)) ∧
((p_C09_0001.Original ∧
p_C09_0002.Original) ∧
(p_C09_0003.Original ∧
(p_C10_0000.Original ∧
p_C10_0001.Original))))) ∧
((((p_C10_0002.Original ∧
p_C10_0003.Original) ∧
(p_C10_0004.Original ∧
p_C11_0000.Original)) ∧
((p_C11_0001.Original ∧
p_C11_0002.Original) ∧
(p_C11_0003.Original ∧
(p_C11_0004.Original ∧
p_C11_0005.Original)))) ∧
(((p_C12_0000.Original ∧
p_C12_0001.Original) ∧
(p_C12_0002.Original ∧
(p_C12_0003.Original ∧
p_C12_0004.Original))) ∧
((p_C12_0005.Original ∧
p_C13_0000.Original) ∧
(p_C13_0001.Original ∧
(p_C13_0002.Original ∧
p_C13_0003.Original)))))) ∧
(((((p_C13_0004.Original ∧
p_C13_0005.Original) ∧
(p_C14_0000.Original ∧
p_C14_0001.Original)) ∧
((p_C14_0002.Original ∧
p_C14_0003.Original) ∧
(p_C14_0004.Original ∧
(p_C15_0000.Original ∧
p_C15_0001.Original)))) ∧
(((p_C15_0002.Original ∧
p_C15_0003.Original) ∧
(p_C15_0004.Original ∧
p_D01_0000.Original)) ∧
((p_D01_0001.Original ∧
p_D01_0002.Original) ∧
(p_D01_0003.Original ∧
(p_D01_0004.Original ∧
p_D01_0005.Original))))) ∧
((((p_D01_0006.Original ∧
p_D01_0007.Original) ∧
(p_D01_0008.Original ∧
p_D01_0009.Original)) ∧
((p_D01_0010.Original ∧
p_D01_0011.Original) ∧
(p_D01_0012.Original ∧
(p_D01_0013.Original ∧
p_D01_0014.Original)))) ∧
(((p_D01_0015.Original ∧
p_D01_0016.Original) ∧
(p_D01_0017.Original ∧
(p_D01_0018.Original ∧
p_D01_0019.Original))) ∧
((p_D01_0020.Original ∧
p_D01_0021.Original) ∧
(p_D01_0022.Original ∧
(p_D01_0023.Original ∧
p_D01_0024.Original))))))) ∧
((((((p_D01_0025.Original ∧
p_D01_0026.Original) ∧
(p_D01_0027.Original ∧
p_D01_0028.Original)) ∧
((p_D01_0029.Original ∧
p_D02_0000.Original) ∧
(p_D02_0001.Original ∧
(p_D02_0002.Original ∧
p_D02_0003.Original)))) ∧
(((p_D02_0004.Original ∧
p_D02_0005.Original) ∧
(p_D02_0006.Original ∧
p_D02_0007.Original)) ∧
((p_D02_0008.Original ∧
p_D02_0009.Original) ∧
(p_D02_0010.Original ∧
(p_D02_0011.Original ∧
p_D02_0012.Original))))) ∧
((((p_D02_0013.Original ∧
p_D02_0014.Original) ∧
(p_D02_0015.Original ∧
p_D02_0016.Original)) ∧
((p_D02_0017.Original ∧
p_E01_0000.Original) ∧
(p_E02_0000.Original ∧
(p_E03_0000.Original ∧
p_E03_0001.Original)))) ∧
(((p_E03_0002.Original ∧
p_E04_0000.Original) ∧
(p_E04_0001.Original ∧
(p_E04_0002.Original ∧
p_E05_0000.Original))) ∧
((p_E05_0001.Original ∧
p_E05_0002.Original) ∧
(p_E05_0003.Original ∧
(p_G01_0000.Original ∧
p_G01_0001.Original)))))) ∧
(((((p_G01_0002.Original ∧
p_G01_0003.Original) ∧
(p_G01_0004.Original ∧
p_G01_0005.Original)) ∧
((p_G01_0006.Original ∧
p_G01_0007.Original) ∧
(p_G01_0008.Original ∧
(p_G01_0009.Original ∧
p_G01_0010.Original)))) ∧
(((p_G01_0011.Original ∧
p_G01_0012.Original) ∧
(p_G01_0013.Original ∧
p_G01_0014.Original)) ∧
((p_G01_0015.Original ∧
p_G01_0016.Original) ∧
(p_G01_0017.Original ∧
(p_G01_0018.Original ∧
p_G01_0019.Original))))) ∧
((((p_G01_0020.Original ∧
p_G01_0021.Original) ∧
(p_G01_0022.Original ∧
p_G01_0023.Original)) ∧
((p_G01_0024.Original ∧
p_G01_0025.Original) ∧
(p_G01_0026.Original ∧
(p_G01_0027.Original ∧
p_G01_0028.Original)))) ∧
(((p_G01_0029.Original ∧
p_G01_0030.Original) ∧
(p_G01_0031.Original ∧
(p_G01_0032.Original ∧
p_G01_0033.Original))) ∧
((p_G01_0034.Original ∧
p_G01_0035.Original) ∧
(p_G01_0036.Original ∧
(p_G01_0037.Original ∧
p_G01_0038.Original)))))))) :=
⟨⟨⟨⟨⟨⟨⟨ok_C04_0000.original (by decide +kernel),
ok_C05_0000.original (by decide +kernel)⟩,
⟨ok_C05_0001.original (by decide +kernel),
ok_C06_0000.original (by decide +kernel)⟩⟩,
⟨⟨ok_C06_0001.original (by decide +kernel),
ok_C06_0002.original (by decide +kernel)⟩,
⟨ok_C07_0000.original (by decide +kernel),
⟨ok_C07_0001.original (by decide +kernel),
ok_C07_0002.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_C08_0000.original (by decide +kernel),
ok_C08_0001.original (by decide +kernel)⟩,
⟨ok_C08_0002.original (by decide +kernel),
ok_C09_0000.original (by decide +kernel)⟩⟩,
⟨⟨ok_C09_0001.original (by decide +kernel),
ok_C09_0002.original (by decide +kernel)⟩,
⟨ok_C09_0003.original (by decide +kernel),
⟨ok_C10_0000.original (by decide +kernel),
ok_C10_0001.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_C10_0002.original (by decide +kernel),
ok_C10_0003.original (by decide +kernel)⟩,
⟨ok_C10_0004.original (by decide +kernel),
ok_C11_0000.original (by decide +kernel)⟩⟩,
⟨⟨ok_C11_0001.original (by decide +kernel),
ok_C11_0002.original (by decide +kernel)⟩,
⟨ok_C11_0003.original (by decide +kernel),
⟨ok_C11_0004.original (by decide +kernel),
ok_C11_0005.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_C12_0000.original (by decide +kernel),
ok_C12_0001.original (by decide +kernel)⟩,
⟨ok_C12_0002.original (by decide +kernel),
⟨ok_C12_0003.original (by decide +kernel),
ok_C12_0004.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_C12_0005.original (by decide +kernel),
ok_C13_0000.original (by decide +kernel)⟩,
⟨ok_C13_0001.original (by decide +kernel),
⟨ok_C13_0002.original (by decide +kernel),
ok_C13_0003.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_C13_0004.original (by decide +kernel),
ok_C13_0005.original (by decide +kernel)⟩,
⟨ok_C14_0000.original (by decide +kernel),
ok_C14_0001.original (by decide +kernel)⟩⟩,
⟨⟨ok_C14_0002.original (by decide +kernel),
ok_C14_0003.original (by decide +kernel)⟩,
⟨ok_C14_0004.original (by decide +kernel),
⟨ok_C15_0000.original (by decide +kernel),
ok_C15_0001.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_C15_0002.original (by decide +kernel),
ok_C15_0003.original (by decide +kernel)⟩,
⟨ok_C15_0004.original (by decide +kernel),
ok_D01_0000.original (by decide +kernel)⟩⟩,
⟨⟨ok_D01_0001.original (by decide +kernel),
ok_D01_0002.original (by decide +kernel)⟩,
⟨ok_D01_0003.original (by decide +kernel),
⟨ok_D01_0004.original (by decide +kernel),
ok_D01_0005.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_D01_0006.original (by decide +kernel),
ok_D01_0007.original (by decide +kernel)⟩,
⟨ok_D01_0008.original (by decide +kernel),
ok_D01_0009.original (by decide +kernel)⟩⟩,
⟨⟨ok_D01_0010.original (by decide +kernel),
ok_D01_0011.original (by decide +kernel)⟩,
⟨ok_D01_0012.original (by decide +kernel),
⟨ok_D01_0013.original (by decide +kernel),
ok_D01_0014.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_D01_0015.original (by decide +kernel),
ok_D01_0016.original (by decide +kernel)⟩,
⟨ok_D01_0017.original (by decide +kernel),
⟨ok_D01_0018.original (by decide +kernel),
ok_D01_0019.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_D01_0020.original (by decide +kernel),
ok_D01_0021.original (by decide +kernel)⟩,
⟨ok_D01_0022.original (by decide +kernel),
⟨ok_D01_0023.original (by decide +kernel),
ok_D01_0024.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨⟨ok_D01_0025.original (by decide +kernel),
ok_D01_0026.original (by decide +kernel)⟩,
⟨ok_D01_0027.original (by decide +kernel),
ok_D01_0028.original (by decide +kernel)⟩⟩,
⟨⟨ok_D01_0029.original (by decide +kernel),
ok_D02_0000.original (by decide +kernel)⟩,
⟨ok_D02_0001.original (by decide +kernel),
⟨ok_D02_0002.original (by decide +kernel),
ok_D02_0003.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_D02_0004.original (by decide +kernel),
ok_D02_0005.original (by decide +kernel)⟩,
⟨ok_D02_0006.original (by decide +kernel),
ok_D02_0007.original (by decide +kernel)⟩⟩,
⟨⟨ok_D02_0008.original (by decide +kernel),
ok_D02_0009.original (by decide +kernel)⟩,
⟨ok_D02_0010.original (by decide +kernel),
⟨ok_D02_0011.original (by decide +kernel),
ok_D02_0012.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_D02_0013.original (by decide +kernel),
ok_D02_0014.original (by decide +kernel)⟩,
⟨ok_D02_0015.original (by decide +kernel),
ok_D02_0016.original (by decide +kernel)⟩⟩,
⟨⟨ok_D02_0017.original (by decide +kernel),
ok_E01_0000.original (by decide +kernel)⟩,
⟨ok_E02_0000.original (by decide +kernel),
⟨ok_E03_0000.original (by decide +kernel),
ok_E03_0001.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_E03_0002.original (by decide +kernel),
ok_E04_0000.original (by decide +kernel)⟩,
⟨ok_E04_0001.original (by decide +kernel),
⟨ok_E04_0002.original (by decide +kernel),
ok_E05_0000.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_E05_0001.original (by decide +kernel),
ok_E05_0002.original (by decide +kernel)⟩,
⟨ok_E05_0003.original (by decide +kernel),
⟨ok_G01_0000.original (by decide +kernel),
ok_G01_0001.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_G01_0002.original (by decide +kernel),
ok_G01_0003.original (by decide +kernel)⟩,
⟨ok_G01_0004.original (by decide +kernel),
ok_G01_0005.original (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0006.original (by decide +kernel),
ok_G01_0007.original (by decide +kernel)⟩,
⟨ok_G01_0008.original (by decide +kernel),
⟨ok_G01_0009.original (by decide +kernel),
ok_G01_0010.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_G01_0011.original (by decide +kernel),
ok_G01_0012.original (by decide +kernel)⟩,
⟨ok_G01_0013.original (by decide +kernel),
ok_G01_0014.original (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0015.original (by decide +kernel),
ok_G01_0016.original (by decide +kernel)⟩,
⟨ok_G01_0017.original (by decide +kernel),
⟨ok_G01_0018.original (by decide +kernel),
ok_G01_0019.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_G01_0020.original (by decide +kernel),
ok_G01_0021.original (by decide +kernel)⟩,
⟨ok_G01_0022.original (by decide +kernel),
ok_G01_0023.original (by decide +kernel)⟩⟩,
⟨⟨ok_G01_0024.original (by decide +kernel),
ok_G01_0025.original (by decide +kernel)⟩,
⟨ok_G01_0026.original (by decide +kernel),
⟨ok_G01_0027.original (by decide +kernel),
ok_G01_0028.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_G01_0029.original (by decide +kernel),
ok_G01_0030.original (by decide +kernel)⟩,
⟨ok_G01_0031.original (by decide +kernel),
⟨ok_G01_0032.original (by decide +kernel),
ok_G01_0033.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_G01_0034.original (by decide +kernel),
ok_G01_0035.original (by decide +kernel)⟩,
⟨ok_G01_0036.original (by decide +kernel),
⟨ok_G01_0037.original (by decide +kernel),
ok_G01_0038.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩
end LongReplay
