import ScaleMax
import ScaleLeafA01_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_A01 :
p_A01_0000.ExactMax :=
ok_A01_0000.exactMax 12 (by decide +kernel)
end LongReplay
