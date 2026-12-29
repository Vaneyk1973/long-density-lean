import DPMax
import ScaleLeafC04_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC04 : Set ℝ :=
  (values p_C04_0000 3 8 48 zsC04 m_C04_0000)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC04 : Result spaceC04 1837354279 15840000000 :=
  reduce (atLeaf leaf_C04_0000 ok_C04_0000 Scale.ptsC04_ok rfl (by decide) mat_C04_0000 rfl rfl) (by decide) (by decide)

end LongReplay.GridMax
