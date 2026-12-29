import DPMax
import ScaleLeafB01_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceB01 : Set ℝ :=
  (values p_B01_0000 3 2 48 zsB01 m_B01_0000)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxB01 : Result spaceB01 7 768 :=
  reduce (atLeaf leaf_B01_0000 ok_B01_0000 Scale.ptsB01_ok rfl (by decide) mat_B01_0000 rfl rfl) (by decide) (by decide)

end LongReplay.GridMax
