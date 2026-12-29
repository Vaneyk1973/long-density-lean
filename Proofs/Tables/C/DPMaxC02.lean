import DPMax
import ScaleLeafC02_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC02 : Set ℝ :=
  (values p_C02_0000 3 6 48 zsC02 m_C02_0000)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC02 : Result spaceC02 250952187 3080000000 :=
  reduce (atLeaf leaf_C02_0000 ok_C02_0000 Scale.ptsC02_ok rfl (by decide) mat_C02_0000 rfl rfl) (by decide) (by decide)

end LongReplay.GridMax
