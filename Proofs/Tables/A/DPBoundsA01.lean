import DPBounds
import BlockA01_0000
namespace LongReplay
open Tree Frankl.Literature.LongAudit
set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem bounds_A01 (a c h cap : ℝ) (q : ℕ) (g : ℕ → ℝ)
    (leaf0 : Leaf a c h cap 10 q 4 g m_A01_0000)
    : ∃ t, Tree.All 10 4 (JoinLeafAt a c h cap 10 q 4 g) (fun _ => 0) (fun _ => 4) t :=
  show Region a c h cap 10 q 4 g (fun _ => 0) (fun _ => 4) from
  (atLeaf 0 leaf0 (by rfl) (by rfl))
end LongReplay
