import DPMax
import DPMaxC01
import DPMaxC02
import DPMaxC03
import DPMaxC04
import DPMaxC05
import DPMaxC06
import DPMaxC07
import DPMaxC08
import DPMaxC09
import DPMaxC10
import DPMaxC11
import DPMaxC12
import DPMaxC13
import DPMaxC14
import DPMaxC15

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC : Set ℝ :=
  (((spaceC01 ∪ (spaceC02 ∪ spaceC03)) ∪ ((spaceC04 ∪ spaceC05) ∪ (spaceC06 ∪ spaceC07))) ∪ (((spaceC08 ∪ spaceC09) ∪ (spaceC10 ∪ spaceC11)) ∪ ((spaceC12 ∪ spaceC13) ∪ (spaceC14 ∪ spaceC15))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC : Result spaceC 2135907689 15367500000 :=
  reduce (right (right (right maxC01 (right maxC02 maxC03 (by decide)) (by decide)) (left (right maxC04 maxC05 (by decide)) (right maxC06 maxC07 (by decide)) (by decide)) (by decide)) (right (right (right maxC08 maxC09 (by decide)) (right maxC10 maxC11 (by decide)) (by decide)) (right (right maxC12 maxC13 (by decide)) (right maxC14 maxC15 (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
