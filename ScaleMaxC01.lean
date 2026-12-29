import ScaleMax
import ScaleLeafC01_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_C01 :
p_C01_0000.ExactMax :=
ok_C01_0000.exactMax 11 (by decide +kernel)
end LongReplay
