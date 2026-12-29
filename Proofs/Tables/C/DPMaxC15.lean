import DPMax
import ScaleLeafC15_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC15 : Set ℝ :=
  (((values p_C15_0000 3 11 48 zsC15 m_C15_0000) ∪ (values p_C15_0001 3 11 48 zsC15 m_C15_0001)) ∪ ((values p_C15_0002 3 11 48 zsC15 m_C15_0002) ∪ ((values p_C15_0003 3 11 48 zsC15 m_C15_0003) ∪ (values p_C15_0004 3 11 48 zsC15 m_C15_0004))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC15 : Result spaceC15 2135907689 15367500000 :=
  reduce (left (left (atLeaf leaf_C15_0000 ok_C15_0000 Scale.ptsC15_ok rfl (by decide) mat_C15_0000 rfl rfl) (atLeaf leaf_C15_0001 ok_C15_0001 Scale.ptsC15_ok rfl (by decide) mat_C15_0001 rfl rfl) (by decide)) (left (atLeaf leaf_C15_0002 ok_C15_0002 Scale.ptsC15_ok rfl (by decide) mat_C15_0002 rfl rfl) (left (atLeaf leaf_C15_0003 ok_C15_0003 Scale.ptsC15_ok rfl (by decide) mat_C15_0003 rfl rfl) (atLeaf leaf_C15_0004 ok_C15_0004 Scale.ptsC15_ok rfl (by decide) mat_C15_0004 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
