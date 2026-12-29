import DPMax
import ScaleLeafC10_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC10 : Set ℝ :=
  (((values p_C10_0000 3 11 192 zsC10 m_C10_0000) ∪ (values p_C10_0001 3 11 192 zsC10 m_C10_0001)) ∪ ((values p_C10_0002 3 11 192 zsC10 m_C10_0002) ∪ ((values p_C10_0003 3 11 192 zsC10 m_C10_0003) ∪ (values p_C10_0004 3 11 192 zsC10 m_C10_0004))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC10 : Result spaceC10 541364869 3900000000 :=
  reduce (right (left (atLeaf leaf_C10_0000 ok_C10_0000 Scale.ptsC10_ok rfl (by decide) mat_C10_0000 rfl rfl) (atLeaf leaf_C10_0001 ok_C10_0001 Scale.ptsC10_ok rfl (by decide) mat_C10_0001 rfl rfl) (by decide)) (left (atLeaf leaf_C10_0002 ok_C10_0002 Scale.ptsC10_ok rfl (by decide) mat_C10_0002 rfl rfl) (left (atLeaf leaf_C10_0003 ok_C10_0003 Scale.ptsC10_ok rfl (by decide) mat_C10_0003 rfl rfl) (atLeaf leaf_C10_0004 ok_C10_0004 Scale.ptsC10_ok rfl (by decide) mat_C10_0004 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
