import DPMax
import ScaleLeafB03_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceB03 : Set ℝ :=
  ((((values p_B03_0000 5 16 192 zsB03 m_B03_0000) ∪ (values p_B03_0001 5 16 192 zsB03 m_B03_0001)) ∪ ((values p_B03_0002 5 16 192 zsB03 m_B03_0002) ∪ ((values p_B03_0003 5 16 192 zsB03 m_B03_0003) ∪ (values p_B03_0004 5 16 192 zsB03 m_B03_0004)))) ∪ (((values p_B03_0005 5 16 192 zsB03 m_B03_0005) ∪ (values p_B03_0006 5 16 192 zsB03 m_B03_0006)) ∪ ((values p_B03_0007 5 16 192 zsB03 m_B03_0007) ∪ ((values p_B03_0008 5 16 192 zsB03 m_B03_0008) ∪ (values p_B03_0009 5 16 192 zsB03 m_B03_0009)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxB03 : Result spaceB03 5170679071 522000000000 :=
  reduce (left (left (left (atLeaf leaf_B03_0000 ok_B03_0000 Scale.ptsB03_ok rfl (by decide) mat_B03_0000 rfl rfl) (atLeaf leaf_B03_0001 ok_B03_0001 Scale.ptsB03_ok rfl (by decide) mat_B03_0001 rfl rfl) (by decide)) (left (atLeaf leaf_B03_0002 ok_B03_0002 Scale.ptsB03_ok rfl (by decide) mat_B03_0002 rfl rfl) (right (atLeaf leaf_B03_0003 ok_B03_0003 Scale.ptsB03_ok rfl (by decide) mat_B03_0003 rfl rfl) (atLeaf leaf_B03_0004 ok_B03_0004 Scale.ptsB03_ok rfl (by decide) mat_B03_0004 rfl rfl) (by decide)) (by decide)) (by decide)) (left (left (atLeaf leaf_B03_0005 ok_B03_0005 Scale.ptsB03_ok rfl (by decide) mat_B03_0005 rfl rfl) (atLeaf leaf_B03_0006 ok_B03_0006 Scale.ptsB03_ok rfl (by decide) mat_B03_0006 rfl rfl) (by decide)) (right (atLeaf leaf_B03_0007 ok_B03_0007 Scale.ptsB03_ok rfl (by decide) mat_B03_0007 rfl rfl) (left (atLeaf leaf_B03_0008 ok_B03_0008 Scale.ptsB03_ok rfl (by decide) mat_B03_0008 rfl rfl) (atLeaf leaf_B03_0009 ok_B03_0009 Scale.ptsB03_ok rfl (by decide) mat_B03_0009 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
