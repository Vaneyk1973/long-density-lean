import DPMax
import DPMaxE01
import DPMaxE02
import DPMaxE03
import DPMaxE04
import DPMaxE05

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceE : Set ℝ :=
  ((spaceE01 ∪ spaceE02) ∪ (spaceE03 ∪ (spaceE04 ∪ spaceE05)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxE : Result spaceE 171510919 1380000000 :=
  reduce (right (right maxE01 maxE02 (by decide)) (right maxE03 (right maxE04 maxE05 (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
