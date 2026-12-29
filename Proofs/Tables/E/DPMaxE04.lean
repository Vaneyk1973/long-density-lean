import DPMax
import ScaleLeafE04_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceE04 : Set ℝ :=
  ((values p_E04_0000 3 9 96 zsE04 m_E04_0000) ∪ ((values p_E04_0001 3 9 96 zsE04 m_E04_0001) ∪ (values p_E04_0002 3 9 96 zsE04 m_E04_0002)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxE04 : Result spaceE04 15048685757 123578194176 :=
  reduce (left (atLeaf leaf_E04_0000 ok_E04_0000 Scale.ptsE04_ok rfl (by decide) mat_E04_0000 rfl rfl) (left (atLeaf leaf_E04_0001 ok_E04_0001 Scale.ptsE04_ok rfl (by decide) mat_E04_0001 rfl rfl) (atLeaf leaf_E04_0002 ok_E04_0002 Scale.ptsE04_ok rfl (by decide) mat_E04_0002 rfl rfl) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
