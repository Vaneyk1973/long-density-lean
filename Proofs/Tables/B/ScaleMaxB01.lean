import ScaleMax
import ScaleLeafB01_0000
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem max_B01 :
p_B01_0000.ExactMax :=
ok_B01_0000.exactMax 16 (by decide +kernel)
end LongReplay
