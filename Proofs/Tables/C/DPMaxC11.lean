import DPMax
import ScaleLeafC11_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC11 : Set ℝ :=
  (((values p_C11_0000 3 11 384 zsC11 m_C11_0000) ∪ ((values p_C11_0001 3 11 384 zsC11 m_C11_0001) ∪ (values p_C11_0002 3 11 384 zsC11 m_C11_0002))) ∪ ((values p_C11_0003 3 11 384 zsC11 m_C11_0003) ∪ ((values p_C11_0004 3 11 384 zsC11 m_C11_0004) ∪ (values p_C11_0005 3 11 384 zsC11 m_C11_0005))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC11 : Result spaceC11 57319739 412800000 :=
  reduce (right (left (atLeaf leaf_C11_0000 ok_C11_0000 Scale.ptsC11_ok rfl (by decide) mat_C11_0000 rfl rfl) (left (atLeaf leaf_C11_0001 ok_C11_0001 Scale.ptsC11_ok rfl (by decide) mat_C11_0001 rfl rfl) (atLeaf leaf_C11_0002 ok_C11_0002 Scale.ptsC11_ok rfl (by decide) mat_C11_0002 rfl rfl) (by decide)) (by decide)) (left (atLeaf leaf_C11_0003 ok_C11_0003 Scale.ptsC11_ok rfl (by decide) mat_C11_0003 rfl rfl) (left (atLeaf leaf_C11_0004 ok_C11_0004 Scale.ptsC11_ok rfl (by decide) mat_C11_0004 rfl rfl) (atLeaf leaf_C11_0005 ok_C11_0005 Scale.ptsC11_ok rfl (by decide) mat_C11_0005 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
