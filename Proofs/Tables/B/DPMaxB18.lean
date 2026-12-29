import DPMax
import ScaleLeafB18_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceB18 : Set ℝ :=
  (((values p_B18_0000 4 20 96 zsB18 m_B18_0000) ∪ ((values p_B18_0001 4 20 96 zsB18 m_B18_0001) ∪ (values p_B18_0002 4 20 96 zsB18 m_B18_0002))) ∪ ((values p_B18_0003 4 20 96 zsB18 m_B18_0003) ∪ ((values p_B18_0004 4 20 96 zsB18 m_B18_0004) ∪ (values p_B18_0005 4 20 96 zsB18 m_B18_0005))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxB18 : Result spaceB18 7270734781 731136000000 :=
  reduce (left (left (atLeaf leaf_B18_0000 ok_B18_0000 Scale.ptsB18_ok rfl (by decide) mat_B18_0000 rfl rfl) (right (atLeaf leaf_B18_0001 ok_B18_0001 Scale.ptsB18_ok rfl (by decide) mat_B18_0001 rfl rfl) (atLeaf leaf_B18_0002 ok_B18_0002 Scale.ptsB18_ok rfl (by decide) mat_B18_0002 rfl rfl) (by decide)) (by decide)) (right (atLeaf leaf_B18_0003 ok_B18_0003 Scale.ptsB18_ok rfl (by decide) mat_B18_0003 rfl rfl) (left (atLeaf leaf_B18_0004 ok_B18_0004 Scale.ptsB18_ok rfl (by decide) mat_B18_0004 rfl rfl) (atLeaf leaf_B18_0005 ok_B18_0005 Scale.ptsB18_ok rfl (by decide) mat_B18_0005 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
