import DPMax
import ScaleLeafE02_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceE02 : Set ℝ :=
  (values p_E02_0000 3 8 240 zsE02 m_E02_0000)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxE02 : Result spaceE02 1875388749 16622220560 :=
  reduce (atLeaf leaf_E02_0000 ok_E02_0000 Scale.ptsE02_ok rfl (by decide) mat_E02_0000 rfl rfl) (by decide) (by decide)

end LongReplay.GridMax
