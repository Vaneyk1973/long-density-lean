import DPBounds
import BlockC03_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_C03 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 10 q 7 g m_C03_0000)
    : ∃ t, Tree.All 10 7 (JoinLeafAt a c h cap 10 q 7 g) (fun _ => 0) (fun _ => 7) t :=
  show Region a c h cap 10 q 7 g (fun _ => 0) (fun _ => 7) from
  (atLeaf 0 leaf0 (by rfl) (by rfl))
end LongReplay
