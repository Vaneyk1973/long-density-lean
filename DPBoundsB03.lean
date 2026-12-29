import DPBounds
import BlockB03_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_B03 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 24 q 16 g m_B03_0000)
    (leaf1 : Leaf a c h cap 24 q 16 g m_B03_0001)
    (leaf2 : Leaf a c h cap 24 q 16 g m_B03_0002)
    (leaf3 : Leaf a c h cap 24 q 16 g m_B03_0003)
    (leaf4 : Leaf a c h cap 24 q 16 g m_B03_0004)
    (leaf5 : Leaf a c h cap 24 q 16 g m_B03_0005)
    (leaf6 : Leaf a c h cap 24 q 16 g m_B03_0006)
    (leaf7 : Leaf a c h cap 24 q 16 g m_B03_0007)
    (leaf8 : Leaf a c h cap 24 q 16 g m_B03_0008)
    (leaf9 : Leaf a c h cap 24 q 16 g m_B03_0009)
    : ∃ t, Tree.All 24 16 (JoinLeafAt a c h cap 24 q 16 g) (fun _ => 0) (fun _ => 16) t :=
  show Region a c h cap 24 q 16 g (fun _ => 0) (fun _ => 16) from
  (atNode 3 3 (by decide) (by decide)
    (atNode 7 3 (by decide) (by decide)
      (atNode 8 3 (by decide) (by decide)
        (atNode 9 3 (by decide) (by decide)
          (atNode 10 3 (by decide) (by decide)
            (atNode 11 3 (by decide) (by decide)
              (atNode 15 7 (by decide) (by decide)
                (atNode 16 6 (by decide) (by decide)
                  (atNode 17 6 (by decide) (by decide)
                    (atLeaf 0 leaf0 (by rfl) (by rfl))
                    (atLeaf 1 leaf1 (by rfl) (by rfl)))
                  (atLeaf 2 leaf2 (by rfl) (by rfl)))
                (atLeaf 3 leaf3 (by rfl) (by rfl)))
              (atLeaf 4 leaf4 (by rfl) (by rfl)))
            (atLeaf 5 leaf5 (by rfl) (by rfl)))
          (atLeaf 6 leaf6 (by rfl) (by rfl)))
        (atLeaf 7 leaf7 (by rfl) (by rfl)))
      (atLeaf 8 leaf8 (by rfl) (by rfl)))
    (atLeaf 9 leaf9 (by rfl) (by rfl)))
end LongReplay
