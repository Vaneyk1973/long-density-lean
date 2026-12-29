import DPMax
import ScaleLeafC07_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC07 : Set ℝ :=
  ((values p_C07_0000 3 9 48 zsC07 m_C07_0000) ∪ ((values p_C07_0001 3 9 48 zsC07 m_C07_0001) ∪ (values p_C07_0002 3 9 48 zsC07 m_C07_0002)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC07 : Result spaceC07 244321783 1980000000 :=
  reduce (left (atLeaf leaf_C07_0000 ok_C07_0000 Scale.ptsC07_ok rfl (by decide) mat_C07_0000 rfl rfl) (left (atLeaf leaf_C07_0001 ok_C07_0001 Scale.ptsC07_ok rfl (by decide) mat_C07_0001 rfl rfl) (atLeaf leaf_C07_0002 ok_C07_0002 Scale.ptsC07_ok rfl (by decide) mat_C07_0002 rfl rfl) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
