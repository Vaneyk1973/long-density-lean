import DPBounds
import BlockC04_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_C04 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 10 q 8 g m_C04_0000)
    : ∃ t, Tree.All 10 8 (JoinLeafAt a c h cap 10 q 8 g) (fun _ => 0) (fun _ => 8) t :=
  show Region a c h cap 10 q 8 g (fun _ => 0) (fun _ => 8) from
  (atLeaf 0 leaf0 (by rfl) (by rfl))
end LongReplay
