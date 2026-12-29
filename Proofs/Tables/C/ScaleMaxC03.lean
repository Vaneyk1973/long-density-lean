import ScaleMax
import ScaleLeafC03_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_C03 :
p_C03_0000.ExactMax :=
ok_C03_0000.exactMax 11 (by decide +kernel)
end LongReplay
