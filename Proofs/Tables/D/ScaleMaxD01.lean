import ScaleMax
import ScaleLeafD01_0000
import ScaleLeafD01_0016
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_D01 :
((((p_D01_0000.ExactMax ∧
(p_D01_0001.ExactMax ∧
p_D01_0002.ExactMax)) ∧
((p_D01_0003.ExactMax ∧
p_D01_0004.ExactMax) ∧
(p_D01_0005.ExactMax ∧
p_D01_0006.ExactMax))) ∧
(((p_D01_0007.ExactMax ∧
p_D01_0008.ExactMax) ∧
(p_D01_0009.ExactMax ∧
p_D01_0010.ExactMax)) ∧
((p_D01_0011.ExactMax ∧
p_D01_0012.ExactMax) ∧
(p_D01_0013.ExactMax ∧
p_D01_0014.ExactMax)))) ∧
(((p_D01_0015.ExactMax ∧
(p_D01_0016.ExactMax ∧
p_D01_0017.ExactMax)) ∧
((p_D01_0018.ExactMax ∧
p_D01_0019.ExactMax) ∧
(p_D01_0020.ExactMax ∧
p_D01_0021.ExactMax))) ∧
(((p_D01_0022.ExactMax ∧
p_D01_0023.ExactMax) ∧
(p_D01_0024.ExactMax ∧
p_D01_0025.ExactMax)) ∧
((p_D01_0026.ExactMax ∧
p_D01_0027.ExactMax) ∧
(p_D01_0028.ExactMax ∧
p_D01_0029.ExactMax))))) :=
⟨⟨⟨⟨ok_D01_0000.exactMax 128 (by decide +kernel),
⟨ok_D01_0001.exactMax 64 (by decide +kernel),
ok_D01_0002.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_D01_0003.exactMax 32 (by decide +kernel),
ok_D01_0004.exactMax 32 (by decide +kernel)⟩,
⟨ok_D01_0005.exactMax 32 (by decide +kernel),
ok_D01_0006.exactMax 64 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_D01_0007.exactMax 32 (by decide +kernel),
ok_D01_0008.exactMax 64 (by decide +kernel)⟩,
⟨ok_D01_0009.exactMax 64 (by decide +kernel),
ok_D01_0010.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_D01_0011.exactMax 32 (by decide +kernel),
ok_D01_0012.exactMax 64 (by decide +kernel)⟩,
⟨ok_D01_0013.exactMax 32 (by decide +kernel),
ok_D01_0014.exactMax 64 (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_D01_0015.exactMax 32 (by decide +kernel),
⟨ok_D01_0016.exactMax 32 (by decide +kernel),
ok_D01_0017.exactMax 64 (by decide +kernel)⟩⟩,
⟨⟨ok_D01_0018.exactMax 32 (by decide +kernel),
ok_D01_0019.exactMax 32 (by decide +kernel)⟩,
⟨ok_D01_0020.exactMax 32 (by decide +kernel),
ok_D01_0021.exactMax 32 (by decide +kernel)⟩⟩⟩,
⟨⟨⟨ok_D01_0022.exactMax 32 (by decide +kernel),
ok_D01_0023.exactMax 32 (by decide +kernel)⟩,
⟨ok_D01_0024.exactMax 32 (by decide +kernel),
ok_D01_0025.exactMax 32 (by decide +kernel)⟩⟩,
⟨⟨ok_D01_0026.exactMax 32 (by decide +kernel),
ok_D01_0027.exactMax 32 (by decide +kernel)⟩,
⟨ok_D01_0028.exactMax 32 (by decide +kernel),
ok_D01_0029.exactMax 25 (by decide +kernel)⟩⟩⟩⟩⟩
end LongReplay
