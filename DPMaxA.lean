import DPMax
import DPMaxA01
import DPMaxA02
import DPMaxA03
import DPMaxA04
import DPMaxA05
import DPMaxA06
import DPMaxA07
import DPMaxA08
import DPMaxA09
import DPMaxA10
import DPMaxA11
import DPMaxA12
import DPMaxA13
import DPMaxA14
import DPMaxA15
import DPMaxA16

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceA : Set ℝ :=
  ((((spaceA01 ∪ spaceA02) ∪ (spaceA03 ∪ spaceA04)) ∪ ((spaceA05 ∪ spaceA06) ∪ (spaceA07 ∪ spaceA08))) ∪ (((spaceA09 ∪ spaceA10) ∪ (spaceA11 ∪ spaceA12)) ∪ ((spaceA13 ∪ spaceA14) ∪ (spaceA15 ∪ spaceA16))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxA : Result spaceA 63795341271689 1904394049560576 :=
  reduce (left (right (right (right maxA01 maxA02 (by decide)) (right maxA03 maxA04 (by decide)) (by decide)) (left (right maxA05 maxA06 (by decide)) (right maxA07 maxA08 (by decide)) (by decide)) (by decide)) (left (left (left maxA09 maxA10 (by decide)) (left maxA11 maxA12 (by decide)) (by decide)) (left (right maxA13 maxA14 (by decide)) (right maxA15 maxA16 (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
