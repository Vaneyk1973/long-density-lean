import ScaleMax
import ScaleLeafE02_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_E02 :
p_E02_0000.ExactMax :=
ok_E02_0000.exactMax 11 (by decide +kernel)
end LongReplay
