import DPMax
import ScaleLeafB05_0000

open Frankl.Literature.LongAudit
namespace LongReplay.GridMax

noncomputable def spaceB05 : Set ℝ :=
  ((((values p_B05_0000 5 20 192 zsB05 m_B05_0000) ∪ (values p_B05_0001 5 20 192 zsB05 m_B05_0001)) ∪ ((values p_B05_0002 5 20 192 zsB05 m_B05_0002) ∪ ((values p_B05_0003 5 20 192 zsB05 m_B05_0003) ∪ (values p_B05_0004 5 20 192 zsB05 m_B05_0004)))) ∪ (((values p_B05_0005 5 20 192 zsB05 m_B05_0005) ∪ ((values p_B05_0006 5 20 192 zsB05 m_B05_0006) ∪ (values p_B05_0007 5 20 192 zsB05 m_B05_0007))) ∪ ((values p_B05_0008 5 20 192 zsB05 m_B05_0008) ∪ ((values p_B05_0009 5 20 192 zsB05 m_B05_0009) ∪ (values p_B05_0010 5 20 192 zsB05 m_B05_0010)))))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem maxB05 : Result spaceB05 420565741 42240000000 :=
  reduce (left (left (left (atLeaf leaf_B05_0000 ok_B05_0000 Scale.ptsB05_ok rfl (by decide) mat_B05_0000 rfl rfl) (atLeaf leaf_B05_0001 ok_B05_0001 Scale.ptsB05_ok rfl (by decide) mat_B05_0001 rfl rfl) (by decide)) (right (atLeaf leaf_B05_0002 ok_B05_0002 Scale.ptsB05_ok rfl (by decide) mat_B05_0002 rfl rfl) (left (atLeaf leaf_B05_0003 ok_B05_0003 Scale.ptsB05_ok rfl (by decide) mat_B05_0003 rfl rfl) (atLeaf leaf_B05_0004 ok_B05_0004 Scale.ptsB05_ok rfl (by decide) mat_B05_0004 rfl rfl) (by decide)) (by decide)) (by decide)) (left (left (atLeaf leaf_B05_0005 ok_B05_0005 Scale.ptsB05_ok rfl (by decide) mat_B05_0005 rfl rfl) (left (atLeaf leaf_B05_0006 ok_B05_0006 Scale.ptsB05_ok rfl (by decide) mat_B05_0006 rfl rfl) (atLeaf leaf_B05_0007 ok_B05_0007 Scale.ptsB05_ok rfl (by decide) mat_B05_0007 rfl rfl) (by decide)) (by decide)) (left (atLeaf leaf_B05_0008 ok_B05_0008 Scale.ptsB05_ok rfl (by decide) mat_B05_0008 rfl rfl) (right (atLeaf leaf_B05_0009 ok_B05_0009 Scale.ptsB05_ok rfl (by decide) mat_B05_0009 rfl rfl) (atLeaf leaf_B05_0010 ok_B05_0010 Scale.ptsB05_ok rfl (by decide) mat_B05_0010 rfl rfl) (by decide)) (by decide)) (by decide)) (by decide)) (by decide) (by decide)

end LongReplay.GridMax
