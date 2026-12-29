import DPBounds
import BlockE01_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_E01 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 10 q 5 g m_E01_0000)
    : ∃ t, Tree.All 10 5 (JoinLeafAt a c h cap 10 q 5 g) (fun _ => 0) (fun _ => 5) t :=
  show Region a c h cap 10 q 5 g (fun _ => 0) (fun _ => 5) from
  (atLeaf 0 leaf0 (by rfl) (by rfl))
end LongReplay
