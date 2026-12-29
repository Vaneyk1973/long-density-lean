import ScaleMax
import ScaleLeafE01_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_E01 :
p_E01_0000.ExactMax :=
ok_E01_0000.exactMax 11 (by decide +kernel)
end LongReplay
