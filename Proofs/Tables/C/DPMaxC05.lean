import DPMax
import ScaleLeafC05_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC05 : Set ℝ :=
  ((values p_C05_0000 3 8 48 zsC05 m_C05_0000) ∪ (values p_C05_0001 3 8 48 zsC05 m_C05_0001))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC05 : Result spaceC05 3182353 24000000 :=
  reduce (left (atLeaf leaf_C05_0000 ok_C05_0000 Scale.ptsC05_ok rfl (by decide) mat_C05_0000 rfl rfl) (atLeaf leaf_C05_0001 ok_C05_0001 Scale.ptsC05_ok rfl (by decide) mat_C05_0001 rfl rfl) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
