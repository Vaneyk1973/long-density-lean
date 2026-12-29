import DPMax
import DPMaxG01

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceG : Set ℝ :=
  spaceG01

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxG : Result spaceG 1950345920731 70963192903680 :=
  reduce maxG01 (by decide) (by decide)

end LongReplay.GridMax
