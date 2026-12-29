import DPMax
import ScaleLeafA03_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceA03 : Set ℝ :=
  (((values p_A03_0000 4 13 96 zsA03 m_A03_0000) ∪ (values p_A03_0001 4 13 96 zsA03 m_A03_0001)) ∪ ((values p_A03_0002 4 13 96 zsA03 m_A03_0002) ∪ ((values p_A03_0003 4 13 96 zsA03 m_A03_0003) ∪ (values p_A03_0004 4 13 96 zsA03 m_A03_0004))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxA03 : Result spaceA03 21063639475 636480063648 :=
  reduce (left (left (atLeaf leaf_A03_0000 ok_A03_0000 Scale.ptsA03_ok rfl (by decide) mat_A03_0000 rfl rfl) (atLeaf leaf_A03_0001 ok_A03_0001 Scale.ptsA03_ok rfl (by decide) mat_A03_0001 rfl rfl) (by decide)) (left (atLeaf leaf_A03_0002 ok_A03_0002 Scale.ptsA03_ok rfl (by decide) mat_A03_0002 rfl rfl) (left (atLeaf leaf_A03_0003 ok_A03_0003 Scale.ptsA03_ok rfl (by decide) mat_A03_0003 rfl rfl) (atLeaf leaf_A03_0004 ok_A03_0004 Scale.ptsA03_ok rfl (by decide) mat_A03_0004 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
