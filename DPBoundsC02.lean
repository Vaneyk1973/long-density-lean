import DPBounds
import BlockC02_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_C02 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 10 q 6 g m_C02_0000)
    : ∃ t, Tree.All 10 6 (JoinLeafAt a c h cap 10 q 6 g) (fun _ => 0) (fun _ => 6) t :=
  show Region a c h cap 10 q 6 g (fun _ => 0) (fun _ => 6) from
  (atLeaf 0 leaf0 (by rfl) (by rfl))
end LongReplay
