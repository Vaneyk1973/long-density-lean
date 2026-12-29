import DPBounds
import BlockA02_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_A02 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 16 q 12 g m_A02_0000)
    (leaf1 : Leaf a c h cap 16 q 12 g m_A02_0001)
    (leaf2 : Leaf a c h cap 16 q 12 g m_A02_0002)
    (leaf3 : Leaf a c h cap 16 q 12 g m_A02_0003)
    (leaf4 : Leaf a c h cap 16 q 12 g m_A02_0004)
    : ∃ t, Tree.All 16 12 (JoinLeafAt a c h cap 16 q 12 g) (fun _ => 0) (fun _ => 12) t :=
  show Region a c h cap 16 q 12 g (fun _ => 0) (fun _ => 12) from
  (atNode 3 1 (by decide) (by decide)
    (atNode 4 1 (by decide) (by decide)
      (atNode 5 1 (by decide) (by decide)
        (atNode 7 5 (by decide) (by decide)
          (atLeaf 0 leaf0 (by rfl) (by rfl))
          (atLeaf 1 leaf1 (by rfl) (by rfl)))
        (atLeaf 2 leaf2 (by rfl) (by rfl)))
      (atLeaf 3 leaf3 (by rfl) (by rfl)))
    (atLeaf 4 leaf4 (by rfl) (by rfl)))
end LongReplay
