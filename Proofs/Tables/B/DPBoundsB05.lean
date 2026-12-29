import DPBounds
import BlockB05_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_B05 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 24 q 20 g m_B05_0000)
    (leaf1 : Leaf a c h cap 24 q 20 g m_B05_0001)
    (leaf2 : Leaf a c h cap 24 q 20 g m_B05_0002)
    (leaf3 : Leaf a c h cap 24 q 20 g m_B05_0003)
    (leaf4 : Leaf a c h cap 24 q 20 g m_B05_0004)
    (leaf5 : Leaf a c h cap 24 q 20 g m_B05_0005)
    (leaf6 : Leaf a c h cap 24 q 20 g m_B05_0006)
    (leaf7 : Leaf a c h cap 24 q 20 g m_B05_0007)
    (leaf8 : Leaf a c h cap 24 q 20 g m_B05_0008)
    (leaf9 : Leaf a c h cap 24 q 20 g m_B05_0009)
    (leaf10 : Leaf a c h cap 24 q 20 g m_B05_0010)
    : ∃ t, Tree.All 24 20 (JoinLeafAt a c h cap 24 q 20 g) (fun _ => 0) (fun _ => 20) t :=
  show Region a c h cap 24 q 20 g (fun _ => 0) (fun _ => 20) from
  (atNode 3 1 (by decide) (by decide)
    (atNode 4 3 (by decide) (by decide)
      (atNode 7 4 (by decide) (by decide)
        (atNode 8 4 (by decide) (by decide)
          (atNode 9 3 (by decide) (by decide)
            (atNode 10 3 (by decide) (by decide)
              (atNode 11 3 (by decide) (by decide)
                (atNode 15 6 (by decide) (by decide)
                  (atNode 16 5 (by decide) (by decide)
                    (atNode 17 5 (by decide) (by decide)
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
    (atLeaf 10 leaf10 (by rfl) (by rfl)))
end LongReplay
