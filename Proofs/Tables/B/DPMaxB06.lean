import DPMax
import ScaleLeafB06_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceB06 : Set ℝ :=
  ((((values p_B06_0000 5 22 192 zsB06 m_B06_0000) ∪ ((values p_B06_0001 5 22 192 zsB06 m_B06_0001) ∪ (values p_B06_0002 5 22 192 zsB06 m_B06_0002))) ∪ (((values p_B06_0003 5 22 192 zsB06 m_B06_0003) ∪ (values p_B06_0004 5 22 192 zsB06 m_B06_0004)) ∪ ((values p_B06_0005 5 22 192 zsB06 m_B06_0005) ∪ (values p_B06_0006 5 22 192 zsB06 m_B06_0006)))) ∪ ((((values p_B06_0007 5 22 192 zsB06 m_B06_0007) ∪ (values p_B06_0008 5 22 192 zsB06 m_B06_0008)) ∪ ((values p_B06_0009 5 22 192 zsB06 m_B06_0009) ∪ (values p_B06_0010 5 22 192 zsB06 m_B06_0010))) ∪ (((values p_B06_0011 5 22 192 zsB06 m_B06_0011) ∪ (values p_B06_0012 5 22 192 zsB06 m_B06_0012)) ∪ ((values p_B06_0013 5 22 192 zsB06 m_B06_0013) ∪ (values p_B06_0014 5 22 192 zsB06 m_B06_0014)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxB06 : Result spaceB06 215038697059 21772800000000 :=
  reduce (left (left (left (atLeaf leaf_B06_0000 ok_B06_0000 Scale.ptsB06_ok rfl (by decide) mat_B06_0000 rfl rfl) (right (atLeaf leaf_B06_0001 ok_B06_0001 Scale.ptsB06_ok rfl (by decide) mat_B06_0001 rfl rfl) (atLeaf leaf_B06_0002 ok_B06_0002 Scale.ptsB06_ok rfl (by decide) mat_B06_0002 rfl rfl) (by decide)) (by decide)) (right (left (atLeaf leaf_B06_0003 ok_B06_0003 Scale.ptsB06_ok rfl (by decide) mat_B06_0003 rfl rfl) (atLeaf leaf_B06_0004 ok_B06_0004 Scale.ptsB06_ok rfl (by decide) mat_B06_0004 rfl rfl) (by decide)) (right (atLeaf leaf_B06_0005 ok_B06_0005 Scale.ptsB06_ok rfl (by decide) mat_B06_0005 rfl rfl) (atLeaf leaf_B06_0006 ok_B06_0006 Scale.ptsB06_ok rfl (by decide) mat_B06_0006 rfl rfl) (by decide)) (by decide)) (by decide)) (right (left (left (atLeaf leaf_B06_0007 ok_B06_0007 Scale.ptsB06_ok rfl (by decide) mat_B06_0007 rfl rfl) (atLeaf leaf_B06_0008 ok_B06_0008 Scale.ptsB06_ok rfl (by decide) mat_B06_0008 rfl rfl) (by decide)) (left (atLeaf leaf_B06_0009 ok_B06_0009 Scale.ptsB06_ok rfl (by decide) mat_B06_0009 rfl rfl) (atLeaf leaf_B06_0010 ok_B06_0010 Scale.ptsB06_ok rfl (by decide) mat_B06_0010 rfl rfl) (by decide)) (by decide)) (left (left (atLeaf leaf_B06_0011 ok_B06_0011 Scale.ptsB06_ok rfl (by decide) mat_B06_0011 rfl rfl) (atLeaf leaf_B06_0012 ok_B06_0012 Scale.ptsB06_ok rfl (by decide) mat_B06_0012 rfl rfl) (by decide)) (left (atLeaf leaf_B06_0013 ok_B06_0013 Scale.ptsB06_ok rfl (by decide) mat_B06_0013 rfl rfl) (atLeaf leaf_B06_0014 ok_B06_0014 Scale.ptsB06_ok rfl (by decide) mat_B06_0014 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
