import DPMax
import ScaleLeafC08_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC08 : Set ℝ :=
  ((values p_C08_0000 3 10 48 zsC08 m_C08_0000) ∪ ((values p_C08_0001 3 10 48 zsC08 m_C08_0001) ∪ (values p_C08_0002 3 10 48 zsC08 m_C08_0002)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC08 : Result spaceC08 89889383 652800000 :=
  reduce (left (atLeaf leaf_C08_0000 ok_C08_0000 Scale.ptsC08_ok rfl (by decide) mat_C08_0000 rfl rfl) (left (atLeaf leaf_C08_0001 ok_C08_0001 Scale.ptsC08_ok rfl (by decide) mat_C08_0001 rfl rfl) (atLeaf leaf_C08_0002 ok_C08_0002 Scale.ptsC08_ok rfl (by decide) mat_C08_0002 rfl rfl) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
