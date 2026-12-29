import DPBounds
import BlockA04_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_A04 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 16 q 15 g m_A04_0000)
    (leaf1 : Leaf a c h cap 16 q 15 g m_A04_0001)
    (leaf2 : Leaf a c h cap 16 q 15 g m_A04_0002)
    (leaf3 : Leaf a c h cap 16 q 15 g m_A04_0003)
    (leaf4 : Leaf a c h cap 16 q 15 g m_A04_0004)
    (leaf5 : Leaf a c h cap 16 q 15 g m_A04_0005)
    (leaf6 : Leaf a c h cap 16 q 15 g m_A04_0006)
    (leaf7 : Leaf a c h cap 16 q 15 g m_A04_0007)
    (leaf8 : Leaf a c h cap 16 q 15 g m_A04_0008)
    (leaf9 : Leaf a c h cap 16 q 15 g m_A04_0009)
    : ∃ t, Tree.All 16 15 (JoinLeafAt a c h cap 16 q 15 g) (fun _ => 0) (fun _ => 15) t :=
  show Region a c h cap 16 q 15 g (fun _ => 0) (fun _ => 15) from
  (atNode 1 1 (by decide) (by decide)
    (atNode 2 1 (by decide) (by decide)
      (atNode 3 4 (by decide) (by decide)
        (atNode 4 2 (by decide) (by decide)
          (atNode 5 3 (by decide) (by decide)
            (atNode 7 5 (by decide) (by decide)
              (atNode 8 5 (by decide) (by decide)
                (atNode 9 5 (by decide) (by decide)
                  (atNode 3 1 (by decide) (by decide)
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
