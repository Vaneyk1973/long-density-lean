import DPMax
import ScaleLeafE03_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceE03 : Set ℝ :=
  ((values p_E03_0000 3 9 240 zsE03 m_E03_0000) ∪ ((values p_E03_0001 3 9 240 zsE03 m_E03_0001) ∪ (values p_E03_0002 3 9 240 zsE03 m_E03_0002)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxE03 : Result spaceE03 38955883 330000000 :=
  reduce (right (atLeaf leaf_E03_0000 ok_E03_0000 Scale.ptsE03_ok rfl (by decide) mat_E03_0000 rfl rfl) (left (atLeaf leaf_E03_0001 ok_E03_0001 Scale.ptsE03_ok rfl (by decide) mat_E03_0001 rfl rfl) (atLeaf leaf_E03_0002 ok_E03_0002 Scale.ptsE03_ok rfl (by decide) mat_E03_0002 rfl rfl) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
