import DPMax
import ScaleLeafA04_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceA04 : Set ℝ :=
  ((((values p_A04_0000 4 15 96 zsA04 m_A04_0000) ∪ (values p_A04_0001 4 15 96 zsA04 m_A04_0001)) ∪ ((values p_A04_0002 4 15 96 zsA04 m_A04_0002) ∪ ((values p_A04_0003 4 15 96 zsA04 m_A04_0003) ∪ (values p_A04_0004 4 15 96 zsA04 m_A04_0004)))) ∪ (((values p_A04_0005 4 15 96 zsA04 m_A04_0005) ∪ (values p_A04_0006 4 15 96 zsA04 m_A04_0006)) ∪ ((values p_A04_0007 4 15 96 zsA04 m_A04_0007) ∪ ((values p_A04_0008 4 15 96 zsA04 m_A04_0008) ∪ (values p_A04_0009 4 15 96 zsA04 m_A04_0009)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxA04 : Result spaceA04 45916387159 1370880137088 :=
  reduce (left (left (left (atLeaf leaf_A04_0000 ok_A04_0000 Scale.ptsA04_ok rfl (by decide) mat_A04_0000 rfl rfl) (atLeaf leaf_A04_0001 ok_A04_0001 Scale.ptsA04_ok rfl (by decide) mat_A04_0001 rfl rfl) (by decide)) (right (atLeaf leaf_A04_0002 ok_A04_0002 Scale.ptsA04_ok rfl (by decide) mat_A04_0002 rfl rfl) (right (atLeaf leaf_A04_0003 ok_A04_0003 Scale.ptsA04_ok rfl (by decide) mat_A04_0003 rfl rfl) (atLeaf leaf_A04_0004 ok_A04_0004 Scale.ptsA04_ok rfl (by decide) mat_A04_0004 rfl rfl) (by decide)) (by decide)) (by decide)) (left (right (atLeaf leaf_A04_0005 ok_A04_0005 Scale.ptsA04_ok rfl (by decide) mat_A04_0005 rfl rfl) (atLeaf leaf_A04_0006 ok_A04_0006 Scale.ptsA04_ok rfl (by decide) mat_A04_0006 rfl rfl) (by decide)) (right (atLeaf leaf_A04_0007 ok_A04_0007 Scale.ptsA04_ok rfl (by decide) mat_A04_0007 rfl rfl) (left (atLeaf leaf_A04_0008 ok_A04_0008 Scale.ptsA04_ok rfl (by decide) mat_A04_0008 rfl rfl) (atLeaf leaf_A04_0009 ok_A04_0009 Scale.ptsA04_ok rfl (by decide) mat_A04_0009 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
