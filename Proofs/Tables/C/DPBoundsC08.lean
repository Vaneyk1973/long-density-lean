import DPBounds
import BlockC08_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_C08 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 10 q 10 g m_C08_0000)
    (leaf1 : Leaf a c h cap 10 q 10 g m_C08_0001)
    (leaf2 : Leaf a c h cap 10 q 10 g m_C08_0002)
    : ∃ t, Tree.All 10 10 (JoinLeafAt a c h cap 10 q 10 g) (fun _ => 0) (fun _ => 10) t :=
  show Region a c h cap 10 q 10 g (fun _ => 0) (fun _ => 10) from
  (atNode 0 1 (by decide) (by decide)
    (atNode 1 5 (by decide) (by decide)
      (atLeaf 0 leaf0 (by rfl) (by rfl))
      (atLeaf 1 leaf1 (by rfl) (by rfl)))
    (atLeaf 2 leaf2 (by rfl) (by rfl)))
end LongReplay
