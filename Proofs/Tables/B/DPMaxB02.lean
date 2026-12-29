import DPMax
import ScaleLeafB02_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceB02 : Set ℝ :=
  ((values p_B02_0000 4 6 96 zsB02 m_B02_0000) ∪ (values p_B02_0001 4 6 96 zsB02 m_B02_0001))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxB02 : Result spaceB02 5 512 :=
  reduce (left (atLeaf leaf_B02_0000 ok_B02_0000 Scale.ptsB02_ok rfl (by decide) mat_B02_0000 rfl rfl) (atLeaf leaf_B02_0001 ok_B02_0001 Scale.ptsB02_ok rfl (by decide) mat_B02_0001 rfl rfl) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
