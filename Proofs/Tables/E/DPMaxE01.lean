import DPMax
import ScaleLeafE01_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceE01 : Set ℝ :=
  (values p_E01_0000 3 5 240 zsE01 m_E01_0000)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxE01 : Result spaceE01 7 110 :=
  reduce (atLeaf leaf_E01_0000 ok_E01_0000 Scale.ptsE01_ok rfl (by decide) mat_E01_0000 rfl rfl) (by decide) (by decide)

end LongReplay.GridMax
