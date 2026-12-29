import ScaleMax
import ScaleLeafC05_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_C05 :
(p_C05_0000.ExactMax ∧
p_C05_0001.ExactMax) :=
⟨ok_C05_0000.exactMax 11 (by decide +kernel),
ok_C05_0001.exactMax 11 (by decide +kernel)⟩
end LongReplay
