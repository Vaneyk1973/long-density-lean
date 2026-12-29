import DPMax
import ScaleLeafD02_0000
import ScaleLeafD02_0015

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceD02 : Set ℝ :=
  (((((values p_D02_0000 5 43 192 zsD02 m_D02_0000) ∪ (values p_D02_0001 5 43 192 zsD02 m_D02_0001)) ∪ ((values p_D02_0002 5 43 192 zsD02 m_D02_0002) ∪ (values p_D02_0003 5 43 192 zsD02 m_D02_0003))) ∪ (((values p_D02_0004 5 43 192 zsD02 m_D02_0004) ∪ (values p_D02_0005 5 43 192 zsD02 m_D02_0005)) ∪ ((values p_D02_0006 5 43 192 zsD02 m_D02_0006) ∪ ((values p_D02_0007 5 43 192 zsD02 m_D02_0007) ∪ (values p_D02_0008 5 43 192 zsD02 m_D02_0008))))) ∪ ((((values p_D02_0009 5 43 192 zsD02 m_D02_0009) ∪ (values p_D02_0010 5 43 192 zsD02 m_D02_0010)) ∪ ((values p_D02_0011 5 43 192 zsD02 m_D02_0011) ∪ (values p_D02_0012 5 43 192 zsD02 m_D02_0012))) ∪ (((values p_D02_0013 5 43 192 zsD02 m_D02_0013) ∪ (values p_D02_0014 5 43 192 zsD02 m_D02_0014)) ∪ ((values p_D02_0015 5 43 192 zsD02 m_D02_0015) ∪ ((values p_D02_0016 5 43 192 zsD02 m_D02_0016) ∪ (values p_D02_0017 5 43 192 zsD02 m_D02_0017))))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxD02 : Result spaceD02 11289589463 1647359835264 :=
  reduce (left (right (right (left (atLeaf leaf_D02_0000 ok_D02_0000 Scale.ptsD02_ok rfl (by decide) mat_D02_0000 rfl rfl) (atLeaf leaf_D02_0001 ok_D02_0001 Scale.ptsD02_ok rfl (by decide) mat_D02_0001 rfl rfl) (by decide)) (left (atLeaf leaf_D02_0002 ok_D02_0002 Scale.ptsD02_ok rfl (by decide) mat_D02_0002 rfl rfl) (atLeaf leaf_D02_0003 ok_D02_0003 Scale.ptsD02_ok rfl (by decide) mat_D02_0003 rfl rfl) (by decide)) (by decide)) (left (left (atLeaf leaf_D02_0004 ok_D02_0004 Scale.ptsD02_ok rfl (by decide) mat_D02_0004 rfl rfl) (atLeaf leaf_D02_0005 ok_D02_0005 Scale.ptsD02_ok rfl (by decide) mat_D02_0005 rfl rfl) (by decide)) (right (atLeaf leaf_D02_0006 ok_D02_0006 Scale.ptsD02_ok rfl (by decide) mat_D02_0006 rfl rfl) (right (atLeaf leaf_D02_0007 ok_D02_0007 Scale.ptsD02_ok rfl (by decide) mat_D02_0007 rfl rfl) (atLeaf leaf_D02_0008 ok_D02_0008 Scale.ptsD02_ok rfl (by decide) mat_D02_0008 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide)) (right (left (left (atLeaf leaf_D02_0009 ok_D02_0009 Scale.ptsD02_ok rfl (by decide) mat_D02_0009 rfl rfl) (atLeaf leaf_D02_0010 ok_D02_0010 Scale.ptsD02_ok rfl (by decide) mat_D02_0010 rfl rfl) (by decide)) (right (atLeaf leaf_D02_0011 ok_D02_0011 Scale.ptsD02_ok rfl (by decide) mat_D02_0011 rfl rfl) (atLeaf leaf_D02_0012 ok_D02_0012 Scale.ptsD02_ok rfl (by decide) mat_D02_0012 rfl rfl) (by decide)) (by decide)) (right (left (atLeaf leaf_D02_0013 ok_D02_0013 Scale.ptsD02_ok rfl (by decide) mat_D02_0013 rfl rfl) (atLeaf leaf_D02_0014 ok_D02_0014 Scale.ptsD02_ok rfl (by decide) mat_D02_0014 rfl rfl) (by decide)) (left (atLeaf leaf_D02_0015 ok_D02_0015 Scale.ptsD02_ok rfl (by decide) mat_D02_0015 rfl rfl) (left (atLeaf leaf_D02_0016 ok_D02_0016 Scale.ptsD02_ok rfl (by decide) mat_D02_0016 rfl rfl) (atLeaf leaf_D02_0017 ok_D02_0017 Scale.ptsD02_ok rfl (by decide) mat_D02_0017 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
