import DPBounds
import BlockB01_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_B01 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 10 q 2 g m_B01_0000)
    : ∃ t, Tree.All 10 2 (JoinLeafAt a c h cap 10 q 2 g) (fun _ => 0) (fun _ => 2) t :=
  show Region a c h cap 10 q 2 g (fun _ => 0) (fun _ => 2) from
  (atLeaf 0 leaf0 (by rfl) (by rfl))
end LongReplay
