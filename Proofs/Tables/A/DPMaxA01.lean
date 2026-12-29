import DPMax
import ScaleLeafA01_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceA01 : Set ℝ :=
  (values p_A01_0000 3 4 48 zsA01 m_A01_0000)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxA01 : Result spaceA01 17 528 :=
  reduce (atLeaf leaf_A01_0000 ok_A01_0000 Scale.ptsA01_ok rfl (by decide) mat_A01_0000 rfl rfl) (by decide) (by decide)

end LongReplay.GridMax
