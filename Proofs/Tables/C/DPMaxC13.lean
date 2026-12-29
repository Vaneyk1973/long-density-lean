import DPMax
import ScaleLeafC13_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC13 : Set ℝ :=
  (((values p_C13_0000 3 11 1536 zsC13 m_C13_0000) ∪ ((values p_C13_0001 3 11 1536 zsC13 m_C13_0001) ∪ (values p_C13_0002 3 11 1536 zsC13 m_C13_0002))) ∪ ((values p_C13_0003 3 11 1536 zsC13 m_C13_0003) ∪ ((values p_C13_0004 3 11 1536 zsC13 m_C13_0004) ∪ (values p_C13_0005 3 11 1536 zsC13 m_C13_0005))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC13 : Result spaceC13 759960911 5472000000 :=
  reduce (right (left (atLeaf leaf_C13_0000 ok_C13_0000 Scale.ptsC13_ok rfl (by decide) mat_C13_0000 rfl rfl) (left (atLeaf leaf_C13_0001 ok_C13_0001 Scale.ptsC13_ok rfl (by decide) mat_C13_0001 rfl rfl) (atLeaf leaf_C13_0002 ok_C13_0002 Scale.ptsC13_ok rfl (by decide) mat_C13_0002 rfl rfl) (by decide)) (by decide)) (left (atLeaf leaf_C13_0003 ok_C13_0003 Scale.ptsC13_ok rfl (by decide) mat_C13_0003 rfl rfl) (left (atLeaf leaf_C13_0004 ok_C13_0004 Scale.ptsC13_ok rfl (by decide) mat_C13_0004 rfl rfl) (atLeaf leaf_C13_0005 ok_C13_0005 Scale.ptsC13_ok rfl (by decide) mat_C13_0005 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
