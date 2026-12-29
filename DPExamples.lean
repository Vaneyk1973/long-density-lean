import DPMaxA01
import ScaleLeafB14_0354
open Frankl.Literature.LongAudit

namespace LongReplay.GridMax
theorem a01_attained : IsGreatest
    (values p_A01_0000 3 4 48 zsA01 m_A01_0000) ((17 : ℝ)/528) := by
  simpa only [spaceA01, Int.cast_ofNat] using maxA01.2

theorem b14_attained : IsGreatest
    (values p_B14_0356 6 65 384 zsB14 m_B14_0356)
    ((2203692536544859 : ℝ)/221423133057684480) := by
  have h : Result (values p_B14_0356 6 65 384 zsB14 m_B14_0356)
      2203692536544859 221423133057684480 :=
    reduce (atLeaf leaf_B14_0356 ok_B14_0356 Scale.ptsB14_ok rfl (by decide)
      mat_B14_0356 rfl rfl) (by decide) (by decide)
  simpa only [Int.cast_ofNat] using h.2

#print axioms a01_attained
#print axioms b14_attained
end LongReplay.GridMax
