import DPBounds
import BlockB19_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_B19 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 10 q 11 g m_B19_0000)
    (leaf1 : Leaf a c h cap 10 q 11 g m_B19_0001)
    (leaf2 : Leaf a c h cap 10 q 11 g m_B19_0002)
    (leaf3 : Leaf a c h cap 10 q 11 g m_B19_0003)
    (leaf4 : Leaf a c h cap 10 q 11 g m_B19_0004)
    (leaf5 : Leaf a c h cap 10 q 11 g m_B19_0005)
    : ∃ t, Tree.All 10 11 (JoinLeafAt a c h cap 10 q 11 g) (fun _ => 0) (fun _ => 11) t :=
  show Region a c h cap 10 q 11 g (fun _ => 0) (fun _ => 11) from
  (atNode 1 1 (by decide) (by decide)
    (atNode 3 1 (by decide) (by decide)
      (atNode 4 1 (by decide) (by decide)
        (atNode 5 1 (by decide) (by decide)
          (atNode 7 3 (by decide) (by decide)
            (atLeaf 0 leaf0 (by rfl) (by rfl))
            (atLeaf 1 leaf1 (by rfl) (by rfl)))
          (atLeaf 2 leaf2 (by rfl) (by rfl)))
        (atLeaf 3 leaf3 (by rfl) (by rfl)))
      (atLeaf 4 leaf4 (by rfl) (by rfl)))
    (atLeaf 5 leaf5 (by rfl) (by rfl)))
end LongReplay
