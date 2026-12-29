import DPMax
import ScaleLeafC01_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC01 : Set ℝ :=
  (values p_C01_0000 3 4 48 zsC01 m_C01_0000)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC01 : Result spaceC01 7 132 :=
  reduce (atLeaf leaf_C01_0000 ok_C01_0000 Scale.ptsC01_ok rfl (by decide) mat_C01_0000 rfl rfl) (by decide) (by decide)

end LongReplay.GridMax
