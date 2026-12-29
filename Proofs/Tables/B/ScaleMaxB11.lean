import ScaleMax
import ScaleLeafB11_0000
import ScaleLeafB11_0016
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B11 :
((((p_B11_0000.ExactMax ∧
(p_B11_0001.ExactMax ∧
p_B11_0002.ExactMax)) ∧
(p_B11_0003.ExactMax ∧
(p_B11_0004.ExactMax ∧
p_B11_0005.ExactMax))) ∧
((p_B11_0006.ExactMax ∧
(p_B11_0007.ExactMax ∧
p_B11_0008.ExactMax)) ∧
((p_B11_0009.ExactMax ∧
p_B11_0010.ExactMax) ∧
(p_B11_0011.ExactMax ∧
p_B11_0012.ExactMax)))) ∧
(((p_B11_0013.ExactMax ∧
(p_B11_0014.ExactMax ∧
p_B11_0015.ExactMax)) ∧
((p_B11_0016.ExactMax ∧
p_B11_0017.ExactMax) ∧
(p_B11_0018.ExactMax ∧
p_B11_0019.ExactMax))) ∧
((p_B11_0020.ExactMax ∧
(p_B11_0021.ExactMax ∧
p_B11_0022.ExactMax)) ∧
((p_B11_0023.ExactMax ∧
p_B11_0024.ExactMax) ∧
(p_B11_0025.ExactMax ∧
p_B11_0026.ExactMax))))) :=
⟨⟨⟨⟨ok_B11_0000.exactMax 128 (by decide +kernel),
⟨ok_B11_0001.exactMax 128 (by decide +kernel),
ok_B11_0002.exactMax 64 (by decide +kernel)⟩⟩,
⟨ok_B11_0003.exactMax 64 (by decide +kernel),
⟨ok_B11_0004.exactMax 64 (by decide +kernel),
ok_B11_0005.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B11_0006.exactMax 64 (by decide +kernel),
⟨ok_B11_0007.exactMax 64 (by decide +kernel),
ok_B11_0008.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_B11_0009.exactMax 64 (by decide +kernel),
ok_B11_0010.exactMax 64 (by decide +kernel)⟩,
⟨ok_B11_0011.exactMax 64 (by decide +kernel),
ok_B11_0012.exactMax 64 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B11_0013.exactMax 64 (by decide +kernel),
⟨ok_B11_0014.exactMax 64 (by decide +kernel),
ok_B11_0015.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_B11_0016.exactMax 64 (by decide +kernel),
ok_B11_0017.exactMax 64 (by decide +kernel)⟩,
⟨ok_B11_0018.exactMax 64 (by decide +kernel),
ok_B11_0019.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B11_0020.exactMax 48 (by decide +kernel),
⟨ok_B11_0021.exactMax 64 (by decide +kernel),
ok_B11_0022.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_B11_0023.exactMax 33 (by decide +kernel),
ok_B11_0024.exactMax 33 (by decide +kernel)⟩,
⟨ok_B11_0025.exactMax 33 (by decide +kernel),
ok_B11_0026.exactMax 33 (by decide +kernel)⟩⟩⟩⟩⟩
end LongReplay
