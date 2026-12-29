import DPMax
import ScaleLeafB09_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceB09 : Set ℝ :=
  ((((values p_B09_0000 5 27 192 zsB09 m_B09_0000) ∪ ((values p_B09_0001 5 27 192 zsB09 m_B09_0001) ∪ (values p_B09_0002 5 27 192 zsB09 m_B09_0002))) ∪ (((values p_B09_0003 5 27 192 zsB09 m_B09_0003) ∪ (values p_B09_0004 5 27 192 zsB09 m_B09_0004)) ∪ ((values p_B09_0005 5 27 192 zsB09 m_B09_0005) ∪ (values p_B09_0006 5 27 192 zsB09 m_B09_0006)))) ∪ (((values p_B09_0007 5 27 192 zsB09 m_B09_0007) ∪ ((values p_B09_0008 5 27 192 zsB09 m_B09_0008) ∪ (values p_B09_0009 5 27 192 zsB09 m_B09_0009))) ∪ (((values p_B09_0010 5 27 192 zsB09 m_B09_0010) ∪ (values p_B09_0011 5 27 192 zsB09 m_B09_0011)) ∪ ((values p_B09_0012 5 27 192 zsB09 m_B09_0012) ∪ (values p_B09_0013 5 27 192 zsB09 m_B09_0013)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxB09 : Result spaceB09 318802556457541 32022144000000000 :=
  reduce (left (left (left (atLeaf leaf_B09_0000 ok_B09_0000 Scale.ptsB09_ok rfl (by decide) mat_B09_0000 rfl rfl) (left (atLeaf leaf_B09_0001 ok_B09_0001 Scale.ptsB09_ok rfl (by decide) mat_B09_0001 rfl rfl) (atLeaf leaf_B09_0002 ok_B09_0002 Scale.ptsB09_ok rfl (by decide) mat_B09_0002 rfl rfl) (by decide)) (by decide)) (right (right (atLeaf leaf_B09_0003 ok_B09_0003 Scale.ptsB09_ok rfl (by decide) mat_B09_0003 rfl rfl) (atLeaf leaf_B09_0004 ok_B09_0004 Scale.ptsB09_ok rfl (by decide) mat_B09_0004 rfl rfl) (by decide)) (right (atLeaf leaf_B09_0005 ok_B09_0005 Scale.ptsB09_ok rfl (by decide) mat_B09_0005 rfl rfl) (atLeaf leaf_B09_0006 ok_B09_0006 Scale.ptsB09_ok rfl (by decide) mat_B09_0006 rfl rfl) (by decide)) (by decide)) (by decide)) (left (left (atLeaf leaf_B09_0007 ok_B09_0007 Scale.ptsB09_ok rfl (by decide) mat_B09_0007 rfl rfl) (left (atLeaf leaf_B09_0008 ok_B09_0008 Scale.ptsB09_ok rfl (by decide) mat_B09_0008 rfl rfl) (atLeaf leaf_B09_0009 ok_B09_0009 Scale.ptsB09_ok rfl (by decide) mat_B09_0009 rfl rfl) (by decide)) (by decide)) (left (left (atLeaf leaf_B09_0010 ok_B09_0010 Scale.ptsB09_ok rfl (by decide) mat_B09_0010 rfl rfl) (atLeaf leaf_B09_0011 ok_B09_0011 Scale.ptsB09_ok rfl (by decide) mat_B09_0011 rfl rfl) (by decide)) (left (atLeaf leaf_B09_0012 ok_B09_0012 Scale.ptsB09_ok rfl (by decide) mat_B09_0012 rfl rfl) (atLeaf leaf_B09_0013 ok_B09_0013 Scale.ptsB09_ok rfl (by decide) mat_B09_0013 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
