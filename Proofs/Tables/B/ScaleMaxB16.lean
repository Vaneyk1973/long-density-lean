import ScaleMax
import ScaleLeafB16_0000
import ScaleLeafB16_0018
import ScaleLeafB16_0036
import ScaleLeafB16_0054
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B16 :
((((((p_B16_0000.ExactMax ∧
p_B16_0001.ExactMax) ∧
(p_B16_0002.ExactMax ∧
p_B16_0003.ExactMax)) ∧
((p_B16_0004.ExactMax ∧
p_B16_0005.ExactMax) ∧
(p_B16_0006.ExactMax ∧
p_B16_0007.ExactMax))) ∧
(((p_B16_0008.ExactMax ∧
p_B16_0009.ExactMax) ∧
(p_B16_0010.ExactMax ∧
p_B16_0011.ExactMax)) ∧
((p_B16_0012.ExactMax ∧
p_B16_0013.ExactMax) ∧
(p_B16_0014.ExactMax ∧
p_B16_0015.ExactMax)))) ∧
((((p_B16_0016.ExactMax ∧
p_B16_0017.ExactMax) ∧
(p_B16_0018.ExactMax ∧
p_B16_0019.ExactMax)) ∧
((p_B16_0020.ExactMax ∧
p_B16_0021.ExactMax) ∧
(p_B16_0022.ExactMax ∧
p_B16_0023.ExactMax))) ∧
(((p_B16_0024.ExactMax ∧
p_B16_0025.ExactMax) ∧
(p_B16_0026.ExactMax ∧
p_B16_0027.ExactMax)) ∧
((p_B16_0028.ExactMax ∧
p_B16_0029.ExactMax) ∧
(p_B16_0030.ExactMax ∧
p_B16_0031.ExactMax))))) ∧
(((((p_B16_0032.ExactMax ∧
p_B16_0033.ExactMax) ∧
(p_B16_0034.ExactMax ∧
p_B16_0035.ExactMax)) ∧
((p_B16_0036.ExactMax ∧
p_B16_0037.ExactMax) ∧
(p_B16_0038.ExactMax ∧
p_B16_0039.ExactMax))) ∧
(((p_B16_0040.ExactMax ∧
p_B16_0041.ExactMax) ∧
(p_B16_0042.ExactMax ∧
p_B16_0043.ExactMax)) ∧
((p_B16_0044.ExactMax ∧
p_B16_0045.ExactMax) ∧
(p_B16_0046.ExactMax ∧
p_B16_0047.ExactMax)))) ∧
((((p_B16_0048.ExactMax ∧
p_B16_0049.ExactMax) ∧
(p_B16_0050.ExactMax ∧
p_B16_0051.ExactMax)) ∧
((p_B16_0052.ExactMax ∧
p_B16_0053.ExactMax) ∧
(p_B16_0054.ExactMax ∧
p_B16_0055.ExactMax))) ∧
(((p_B16_0056.ExactMax ∧
p_B16_0057.ExactMax) ∧
(p_B16_0058.ExactMax ∧
p_B16_0059.ExactMax)) ∧
((p_B16_0060.ExactMax ∧
p_B16_0061.ExactMax) ∧
(p_B16_0062.ExactMax ∧
(p_B16_0063.ExactMax ∧
p_B16_0064.ExactMax))))))) :=
⟨⟨⟨⟨⟨⟨ok_B16_0000.exactMax 128 (by decide +kernel),
ok_B16_0001.exactMax 64 (by decide +kernel)⟩,
⟨ok_B16_0002.exactMax 128 (by decide +kernel),
ok_B16_0003.exactMax 128 (by decide +kernel)⟩⟩,
⟨⟨ok_B16_0004.exactMax 128 (by decide +kernel),
ok_B16_0005.exactMax 64 (by decide +kernel)⟩,
⟨ok_B16_0006.exactMax 128 (by decide +kernel),
ok_B16_0007.exactMax 128 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_B16_0008.exactMax 128 (by decide +kernel),
ok_B16_0009.exactMax 128 (by decide +kernel)⟩,
⟨ok_B16_0010.exactMax 64 (by decide +kernel),
ok_B16_0011.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_B16_0012.exactMax 64 (by decide +kernel),
ok_B16_0013.exactMax 64 (by decide +kernel)⟩,
⟨ok_B16_0014.exactMax 128 (by decide +kernel),
ok_B16_0015.exactMax 32 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B16_0016.exactMax 64 (by decide +kernel),
ok_B16_0017.exactMax 64 (by decide +kernel)⟩,
⟨ok_B16_0018.exactMax 32 (by decide +kernel),
ok_B16_0019.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_B16_0020.exactMax 32 (by decide +kernel),
ok_B16_0021.exactMax 32 (by decide +kernel)⟩,
⟨ok_B16_0022.exactMax 32 (by decide +kernel),
ok_B16_0023.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_B16_0024.exactMax 128 (by decide +kernel),
ok_B16_0025.exactMax 32 (by decide +kernel)⟩,
⟨ok_B16_0026.exactMax 64 (by decide +kernel),
ok_B16_0027.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_B16_0028.exactMax 32 (by decide +kernel),
ok_B16_0029.exactMax 32 (by decide +kernel)⟩,
⟨ok_B16_0030.exactMax 32 (by decide +kernel),
ok_B16_0031.exactMax 32 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B16_0032.exactMax 64 (by decide +kernel),
ok_B16_0033.exactMax 32 (by decide +kernel)⟩,
⟨ok_B16_0034.exactMax 32 (by decide +kernel),
ok_B16_0035.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_B16_0036.exactMax 32 (by decide +kernel),
ok_B16_0037.exactMax 64 (by decide +kernel)⟩,
⟨ok_B16_0038.exactMax 32 (by decide +kernel),
ok_B16_0039.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_B16_0040.exactMax 64 (by decide +kernel),
ok_B16_0041.exactMax 32 (by decide +kernel)⟩,
⟨ok_B16_0042.exactMax 32 (by decide +kernel),
ok_B16_0043.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_B16_0044.exactMax 64 (by decide +kernel),
ok_B16_0045.exactMax 32 (by decide +kernel)⟩,
⟨ok_B16_0046.exactMax 32 (by decide +kernel),
ok_B16_0047.exactMax 32 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B16_0048.exactMax 32 (by decide +kernel),
ok_B16_0049.exactMax 32 (by decide +kernel)⟩,
⟨ok_B16_0050.exactMax 32 (by decide +kernel),
ok_B16_0051.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_B16_0052.exactMax 32 (by decide +kernel),
ok_B16_0053.exactMax 32 (by decide +kernel)⟩,
⟨ok_B16_0054.exactMax 32 (by decide +kernel),
ok_B16_0055.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_B16_0056.exactMax 32 (by decide +kernel),
ok_B16_0057.exactMax 32 (by decide +kernel)⟩,
⟨ok_B16_0058.exactMax 32 (by decide +kernel),
ok_B16_0059.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_B16_0060.exactMax 32 (by decide +kernel),
ok_B16_0061.exactMax 32 (by decide +kernel)⟩,
⟨ok_B16_0062.exactMax 32 (by decide +kernel),
⟨ok_B16_0063.exactMax 25 (by decide +kernel),
ok_B16_0064.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
