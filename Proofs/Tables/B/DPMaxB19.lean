import DPMax
import ScaleLeafB19_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceB19 : Set ℝ :=
  (((values p_B19_0000 3 11 48 zsB19 m_B19_0000) ∪ ((values p_B19_0001 3 11 48 zsB19 m_B19_0001) ∪ (values p_B19_0002 3 11 48 zsB19 m_B19_0002))) ∪ ((values p_B19_0003 3 11 48 zsB19 m_B19_0003) ∪ ((values p_B19_0004 3 11 48 zsB19 m_B19_0004) ∪ (values p_B19_0005 3 11 48 zsB19 m_B19_0005))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxB19 : Result spaceB19 1567337047 158400000000 :=
  reduce (left (left (atLeaf leaf_B19_0000 ok_B19_0000 Scale.ptsB19_ok rfl (by decide) mat_B19_0000 rfl rfl) (right (atLeaf leaf_B19_0001 ok_B19_0001 Scale.ptsB19_ok rfl (by decide) mat_B19_0001 rfl rfl) (atLeaf leaf_B19_0002 ok_B19_0002 Scale.ptsB19_ok rfl (by decide) mat_B19_0002 rfl rfl) (by decide)) (by decide)) (left (atLeaf leaf_B19_0003 ok_B19_0003 Scale.ptsB19_ok rfl (by decide) mat_B19_0003 rfl rfl) (left (atLeaf leaf_B19_0004 ok_B19_0004 Scale.ptsB19_ok rfl (by decide) mat_B19_0004 rfl rfl) (atLeaf leaf_B19_0005 ok_B19_0005 Scale.ptsB19_ok rfl (by decide) mat_B19_0005 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
