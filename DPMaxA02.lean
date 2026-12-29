import DPMax
import ScaleLeafA02_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceA02 : Set ℝ :=
  (((values p_A02_0000 4 12 96 zsA02 m_A02_0000) ∪ (values p_A02_0001 4 12 96 zsA02 m_A02_0001)) ∪ ((values p_A02_0002 4 12 96 zsA02 m_A02_0002) ∪ ((values p_A02_0003 4 12 96 zsA02 m_A02_0003) ∪ (values p_A02_0004 4 12 96 zsA02 m_A02_0004))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxA02 : Result spaceA02 19777713 604444384 :=
  reduce (left (left (atLeaf leaf_A02_0000 ok_A02_0000 Scale.ptsA02_ok rfl (by decide) mat_A02_0000 rfl rfl) (atLeaf leaf_A02_0001 ok_A02_0001 Scale.ptsA02_ok rfl (by decide) mat_A02_0001 rfl rfl) (by decide)) (right (atLeaf leaf_A02_0002 ok_A02_0002 Scale.ptsA02_ok rfl (by decide) mat_A02_0002 rfl rfl) (right (atLeaf leaf_A02_0003 ok_A02_0003 Scale.ptsA02_ok rfl (by decide) mat_A02_0003 rfl rfl) (atLeaf leaf_A02_0004 ok_A02_0004 Scale.ptsA02_ok rfl (by decide) mat_A02_0004 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
