import DPMax
import DPMaxD01
import DPMaxD02

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceD : Set ℝ :=
  (spaceD01 ∪ spaceD02)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxD : Result spaceD 7674474761 1096704000000 :=
  reduce (left maxD01 maxD02 (by decide)) (by decide) (by decide)

end LongReplay.GridMax
