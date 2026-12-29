import DPMax
import DPMaxB01
import DPMaxB02
import DPMaxB03
import DPMaxB04
import DPMaxB05
import DPMaxB06
import DPMaxB07
import DPMaxB08
import DPMaxB09
import DPMaxB10
import DPMaxB11
import DPMaxB12
import DPMaxB13
import DPMaxB14
import DPMaxB15
import DPMaxB16
import DPMaxB17
import DPMaxB18
import DPMaxB19

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceB : Set ℝ :=
  ((((spaceB01 ∪ spaceB02) ∪ (spaceB03 ∪ spaceB04)) ∪ ((spaceB05 ∪ spaceB06) ∪ (spaceB07 ∪ (spaceB08 ∪ spaceB09)))) ∪ (((spaceB10 ∪ spaceB11) ∪ (spaceB12 ∪ (spaceB13 ∪ spaceB14))) ∪ ((spaceB15 ∪ spaceB16) ∪ (spaceB17 ∪ (spaceB18 ∪ spaceB19)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxB : Result spaceB 921190529469577 92131603200000000 :=
  reduce (right (right (right (right maxB01 maxB02 (by decide)) (right maxB03 maxB04 (by decide)) (by decide)) (right (left maxB05 maxB06 (by decide)) (right maxB07 (left maxB08 maxB09 (by decide)) (by decide)) (by decide)) (by decide)) (left (right (left maxB10 maxB11 (by decide)) (right maxB12 (left maxB13 maxB14 (by decide)) (by decide)) (by decide)) (left (left maxB15 maxB16 (by decide)) (right maxB17 (left maxB18 maxB19 (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
