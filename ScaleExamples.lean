import ScaleMaxA01
import ScaleLeafB14_0354
import ScaleLeafB14_0003
import ScaleRatioA
import ScaleRatioB

open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
theorem exampleA01 :
    Leaf (4/3) 0 (1/8) (67/2000) 10 3 4 (joinGrid zsA01 48) m_A01_0000 ∧
    p_A01_0000.ExactMax ∧ RatioMin 3 0 0 :=
  ⟨real_A01_0000, max_A01, min_A01⟩

theorem exampleB14 :
    Leaf (1/3) (2/3) (49/192) (1/100) 64 6 65 (joinGrid zsB14 384) m_B14_0356 ∧
    p_B14_0356.ExactMax ∧ RatioMin 6 (1/4) (2/3) :=
  ⟨real_B14_0356, ok_B14_0356.exactMax 65 (by decide +kernel), min_B14⟩

#print axioms exampleA01
#print axioms exampleB14
#print axioms real_B14_0003
#print axioms Scale.Params.fast
end LongReplay
