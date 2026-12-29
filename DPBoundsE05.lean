import DPBounds
import BlockE05_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_E05 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 24 q 39 g m_E05_0000)
    (leaf1 : Leaf a c h cap 24 q 39 g m_E05_0001)
    (leaf2 : Leaf a c h cap 24 q 39 g m_E05_0002)
    (leaf3 : Leaf a c h cap 24 q 39 g m_E05_0003)
    : ∃ t, Tree.All 24 39 (JoinLeafAt a c h cap 24 q 39 g) (fun _ => 0) (fun _ => 39) t :=
  show Region a c h cap 24 q 39 g (fun _ => 0) (fun _ => 39) from
  (atNode 0 5 (by decide) (by decide)
    (atNode 1 17 (by decide) (by decide)
      (atNode 2 12 (by decide) (by decide)
        (atLeaf 0 leaf0 (by rfl) (by rfl))
        (atLeaf 1 leaf1 (by rfl) (by rfl)))
      (atLeaf 2 leaf2 (by rfl) (by rfl)))
    (atLeaf 3 leaf3 (by rfl) (by rfl)))
end LongReplay
