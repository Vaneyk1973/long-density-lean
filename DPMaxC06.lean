import DPMax
import ScaleLeafC06_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC06 : Set ℝ :=
  ((values p_C06_0000 3 9 48 zsC06 m_C06_0000) ∪ ((values p_C06_0001 3 9 48 zsC06 m_C06_0001) ∪ (values p_C06_0002 3 9 48 zsC06 m_C06_0002)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC06 : Result spaceC06 120367649 990000000 :=
  reduce (right (atLeaf leaf_C06_0000 ok_C06_0000 Scale.ptsC06_ok rfl (by decide) mat_C06_0000 rfl rfl) (left (atLeaf leaf_C06_0001 ok_C06_0001 Scale.ptsC06_ok rfl (by decide) mat_C06_0001 rfl rfl) (atLeaf leaf_C06_0002 ok_C06_0002 Scale.ptsC06_ok rfl (by decide) mat_C06_0002 rfl rfl) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
