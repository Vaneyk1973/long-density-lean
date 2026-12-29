import DPMax
import ScaleLeafC09_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC09 : Set ℝ :=
  (((values p_C09_0000 3 11 96 zsC09 m_C09_0000) ∪ (values p_C09_0001 3 11 96 zsC09 m_C09_0001)) ∪ ((values p_C09_0002 3 11 96 zsC09 m_C09_0002) ∪ (values p_C09_0003 3 11 96 zsC09 m_C09_0003)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC09 : Result spaceC09 27460337 198000000 :=
  reduce (right (left (atLeaf leaf_C09_0000 ok_C09_0000 Scale.ptsC09_ok rfl (by decide) mat_C09_0000 rfl rfl) (atLeaf leaf_C09_0001 ok_C09_0001 Scale.ptsC09_ok rfl (by decide) mat_C09_0001 rfl rfl) (by decide)) (left (atLeaf leaf_C09_0002 ok_C09_0002 Scale.ptsC09_ok rfl (by decide) mat_C09_0002 rfl rfl) (atLeaf leaf_C09_0003 ok_C09_0003 Scale.ptsC09_ok rfl (by decide) mat_C09_0003 rfl rfl) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
