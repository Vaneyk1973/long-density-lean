import DPBounds
import BlockC14_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_C14 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 10 q 11 g m_C14_0000)
    (leaf1 : Leaf a c h cap 10 q 11 g m_C14_0001)
    (leaf2 : Leaf a c h cap 10 q 11 g m_C14_0002)
    (leaf3 : Leaf a c h cap 10 q 11 g m_C14_0003)
    (leaf4 : Leaf a c h cap 10 q 11 g m_C14_0004)
    : ∃ t, Tree.All 10 11 (JoinLeafAt a c h cap 10 q 11 g) (fun _ => 0) (fun _ => 11) t :=
  show Region a c h cap 10 q 11 g (fun _ => 0) (fun _ => 11) from
  (atNode 0 2 (by decide) (by decide)
    (atNode 1 5 (by decide) (by decide)
      (atNode 0 1 (by decide) (by decide)
        (atLeaf 0 leaf0 (by rfl) (by rfl))
        (atLeaf 1 leaf1 (by rfl) (by rfl)))
      (atNode 0 1 (by decide) (by decide)
        (atLeaf 2 leaf2 (by rfl) (by rfl))
        (atLeaf 3 leaf3 (by rfl) (by rfl))))
    (atLeaf 4 leaf4 (by rfl) (by rfl)))
end LongReplay
