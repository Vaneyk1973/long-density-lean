import DPMax
import ScaleLeafE05_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceE05 : Set ℝ :=
  (((values p_E05_0000 5 39 960 zsE05 m_E05_0000) ∪ (values p_E05_0001 5 39 960 zsE05 m_E05_0001)) ∪ ((values p_E05_0002 5 39 960 zsE05 m_E05_0002) ∪ (values p_E05_0003 5 39 960 zsE05 m_E05_0003)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxE05 : Result spaceE05 171510919 1380000000 :=
  reduce (right (right (atLeaf leaf_E05_0000 ok_E05_0000 Scale.ptsE05_ok rfl (by decide) mat_E05_0000 rfl rfl) (atLeaf leaf_E05_0001 ok_E05_0001 Scale.ptsE05_ok rfl (by decide) mat_E05_0001 rfl rfl) (by decide)) (left (atLeaf leaf_E05_0002 ok_E05_0002 Scale.ptsE05_ok rfl (by decide) mat_E05_0002 rfl rfl) (atLeaf leaf_E05_0003 ok_E05_0003 Scale.ptsE05_ok rfl (by decide) mat_E05_0003 rfl rfl) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
