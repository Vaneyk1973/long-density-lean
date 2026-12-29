import DPMax
import ScaleLeafC14_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceC14 : Set ℝ :=
  (((values p_C14_0000 3 11 3072 zsC14 m_C14_0000) ∪ (values p_C14_0001 3 11 3072 zsC14 m_C14_0001)) ∪ ((values p_C14_0002 3 11 3072 zsC14 m_C14_0002) ∪ ((values p_C14_0003 3 11 3072 zsC14 m_C14_0003) ∪ (values p_C14_0004 3 11 3072 zsC14 m_C14_0004))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxC14 : Result spaceC14 4375334003887 31488000000000 :=
  reduce (left (left (atLeaf leaf_C14_0000 ok_C14_0000 Scale.ptsC14_ok rfl (by decide) mat_C14_0000 rfl rfl) (atLeaf leaf_C14_0001 ok_C14_0001 Scale.ptsC14_ok rfl (by decide) mat_C14_0001 rfl rfl) (by decide)) (left (atLeaf leaf_C14_0002 ok_C14_0002 Scale.ptsC14_ok rfl (by decide) mat_C14_0002 rfl rfl) (left (atLeaf leaf_C14_0003 ok_C14_0003 Scale.ptsC14_ok rfl (by decide) mat_C14_0003 rfl rfl) (atLeaf leaf_C14_0004 ok_C14_0004 Scale.ptsC14_ok rfl (by decide) mat_C14_0004 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
