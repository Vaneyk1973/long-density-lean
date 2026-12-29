import DPBounds
import BlockB02_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_B02 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 16 q 6 g m_B02_0000)
    (leaf1 : Leaf a c h cap 16 q 6 g m_B02_0001)
    : ∃ t, Tree.All 16 6 (JoinLeafAt a c h cap 16 q 6 g) (fun _ => 0) (fun _ => 6) t :=
  show Region a c h cap 16 q 6 g (fun _ => 0) (fun _ => 6) from
  (atNode 7 1 (by decide) (by decide)
    (atLeaf 0 leaf0 (by rfl) (by rfl))
    (atLeaf 1 leaf1 (by rfl) (by rfl)))
end LongReplay
