import DPBounds
import BlockA03_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_A03 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 16 q 13 g m_A03_0000)
    (leaf1 : Leaf a c h cap 16 q 13 g m_A03_0001)
    (leaf2 : Leaf a c h cap 16 q 13 g m_A03_0002)
    (leaf3 : Leaf a c h cap 16 q 13 g m_A03_0003)
    (leaf4 : Leaf a c h cap 16 q 13 g m_A03_0004)
    : ∃ t, Tree.All 16 13 (JoinLeafAt a c h cap 16 q 13 g) (fun _ => 0) (fun _ => 13) t :=
  show Region a c h cap 16 q 13 g (fun _ => 0) (fun _ => 13) from
  (atNode 1 1 (by decide) (by decide)
    (atNode 3 3 (by decide) (by decide)
      (atNode 4 1 (by decide) (by decide)
        (atNode 5 2 (by decide) (by decide)
          (atLeaf 0 leaf0 (by rfl) (by rfl))
          (atLeaf 1 leaf1 (by rfl) (by rfl)))
        (atLeaf 2 leaf2 (by rfl) (by rfl)))
      (atLeaf 3 leaf3 (by rfl) (by rfl)))
    (atLeaf 4 leaf4 (by rfl) (by rfl)))
end LongReplay
