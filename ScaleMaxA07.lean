import ScaleMax
import ScaleLeafA07_0000
import ScaleLeafA07_0019
import ScaleLeafA07_0038
import ScaleLeafA07_0057
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A07 :
((((((p_A07_0000.ExactMax ∧
p_A07_0001.ExactMax) ∧
(p_A07_0002.ExactMax ∧
p_A07_0003.ExactMax)) ∧
((p_A07_0004.ExactMax ∧
p_A07_0005.ExactMax) ∧
(p_A07_0006.ExactMax ∧
p_A07_0007.ExactMax))) ∧
(((p_A07_0008.ExactMax ∧
p_A07_0009.ExactMax) ∧
(p_A07_0010.ExactMax ∧
p_A07_0011.ExactMax)) ∧
((p_A07_0012.ExactMax ∧
p_A07_0013.ExactMax) ∧
(p_A07_0014.ExactMax ∧
p_A07_0015.ExactMax)))) ∧
((((p_A07_0016.ExactMax ∧
p_A07_0017.ExactMax) ∧
(p_A07_0018.ExactMax ∧
p_A07_0019.ExactMax)) ∧
((p_A07_0020.ExactMax ∧
p_A07_0021.ExactMax) ∧
(p_A07_0022.ExactMax ∧
p_A07_0023.ExactMax))) ∧
(((p_A07_0024.ExactMax ∧
p_A07_0025.ExactMax) ∧
(p_A07_0026.ExactMax ∧
p_A07_0027.ExactMax)) ∧
((p_A07_0028.ExactMax ∧
p_A07_0029.ExactMax) ∧
(p_A07_0030.ExactMax ∧
p_A07_0031.ExactMax))))) ∧
(((((p_A07_0032.ExactMax ∧
p_A07_0033.ExactMax) ∧
(p_A07_0034.ExactMax ∧
p_A07_0035.ExactMax)) ∧
((p_A07_0036.ExactMax ∧
p_A07_0037.ExactMax) ∧
(p_A07_0038.ExactMax ∧
p_A07_0039.ExactMax))) ∧
(((p_A07_0040.ExactMax ∧
p_A07_0041.ExactMax) ∧
(p_A07_0042.ExactMax ∧
p_A07_0043.ExactMax)) ∧
((p_A07_0044.ExactMax ∧
p_A07_0045.ExactMax) ∧
(p_A07_0046.ExactMax ∧
p_A07_0047.ExactMax)))) ∧
((((p_A07_0048.ExactMax ∧
p_A07_0049.ExactMax) ∧
(p_A07_0050.ExactMax ∧
p_A07_0051.ExactMax)) ∧
((p_A07_0052.ExactMax ∧
p_A07_0053.ExactMax) ∧
(p_A07_0054.ExactMax ∧
p_A07_0055.ExactMax))) ∧
(((p_A07_0056.ExactMax ∧
p_A07_0057.ExactMax) ∧
(p_A07_0058.ExactMax ∧
p_A07_0059.ExactMax)) ∧
((p_A07_0060.ExactMax ∧
p_A07_0061.ExactMax) ∧
(p_A07_0062.ExactMax ∧
(p_A07_0063.ExactMax ∧
p_A07_0064.ExactMax))))))) :=
⟨⟨⟨⟨⟨⟨ok_A07_0000.exactMax 32 (by decide +kernel),
ok_A07_0001.exactMax 32 (by decide +kernel)⟩,
⟨ok_A07_0002.exactMax 32 (by decide +kernel),
ok_A07_0003.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_A07_0004.exactMax 32 (by decide +kernel),
ok_A07_0005.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0006.exactMax 25 (by decide +kernel),
ok_A07_0007.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A07_0008.exactMax 25 (by decide +kernel),
ok_A07_0009.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0010.exactMax 25 (by decide +kernel),
ok_A07_0011.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A07_0012.exactMax 25 (by decide +kernel),
ok_A07_0013.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0014.exactMax 25 (by decide +kernel),
ok_A07_0015.exactMax 25 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A07_0016.exactMax 25 (by decide +kernel),
ok_A07_0017.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0018.exactMax 25 (by decide +kernel),
ok_A07_0019.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A07_0020.exactMax 25 (by decide +kernel),
ok_A07_0021.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0022.exactMax 25 (by decide +kernel),
ok_A07_0023.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A07_0024.exactMax 25 (by decide +kernel),
ok_A07_0025.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0026.exactMax 25 (by decide +kernel),
ok_A07_0027.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A07_0028.exactMax 25 (by decide +kernel),
ok_A07_0029.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0030.exactMax 25 (by decide +kernel),
ok_A07_0031.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_A07_0032.exactMax 25 (by decide +kernel),
ok_A07_0033.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0034.exactMax 25 (by decide +kernel),
ok_A07_0035.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A07_0036.exactMax 25 (by decide +kernel),
ok_A07_0037.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0038.exactMax 25 (by decide +kernel),
ok_A07_0039.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A07_0040.exactMax 25 (by decide +kernel),
ok_A07_0041.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0042.exactMax 25 (by decide +kernel),
ok_A07_0043.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A07_0044.exactMax 25 (by decide +kernel),
ok_A07_0045.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0046.exactMax 25 (by decide +kernel),
ok_A07_0047.exactMax 25 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨⟨ok_A07_0048.exactMax 25 (by decide +kernel),
ok_A07_0049.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0050.exactMax 25 (by decide +kernel),
ok_A07_0051.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A07_0052.exactMax 25 (by decide +kernel),
ok_A07_0053.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0054.exactMax 25 (by decide +kernel),
ok_A07_0055.exactMax 25 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_A07_0056.exactMax 25 (by decide +kernel),
ok_A07_0057.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0058.exactMax 25 (by decide +kernel),
ok_A07_0059.exactMax 25 (by decide +kernel)⟩⟩,
⟨⟨ok_A07_0060.exactMax 25 (by decide +kernel),
ok_A07_0061.exactMax 25 (by decide +kernel)⟩,
⟨ok_A07_0062.exactMax 25 (by decide +kernel),
⟨ok_A07_0063.exactMax 25 (by decide +kernel),
ok_A07_0064.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
