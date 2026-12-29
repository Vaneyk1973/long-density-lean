import ScaleMax
import ScaleLeafB02_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B02 :
(p_B02_0000.ExactMax ∧
p_B02_0001.ExactMax) :=
⟨ok_B02_0000.exactMax 32 (by decide +kernel),
ok_B02_0001.exactMax 17 (by decide +kernel)⟩
end LongReplay
