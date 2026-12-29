import DPMax
import ScaleLeafC03_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC03 : Set ℝ :=
  (values p_C03_0000 3 7 48 zsC03 m_C03_0000)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC03 : Result spaceC03 112864267 1267200000 :=
  reduce (atLeaf leaf_C03_0000 ok_C03_0000 Scale.ptsC03_ok rfl (by decide) mat_C03_0000 rfl rfl) (by decide) (by decide)

end LongReplay.GridMax
