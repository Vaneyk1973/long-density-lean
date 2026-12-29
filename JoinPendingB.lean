import JoinTableB
import JoinCoveredA
import JoinCoveredC
import JoinCoveredD
import JoinCoveredE
import JoinCoveredG
import JoinCapB01
import JoinCapB02
import JoinCapB03
import JoinCapB04
import JoinCapB05
import JoinCapB06
import JoinCapB07
import JoinCapB08
import JoinCapB09
import JoinCapB10
import JoinCapB11
import JoinCapB12
import JoinCapB15
import JoinCapB16
import JoinCapB17
import JoinCapB18
import JoinCapB19

namespace Frankl.Literature.LongAudit

/-- The Table B coverage proof reduced to its two ranges still building. -/
theorem coveredB_of_B13_B14
    (capB13 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 4) ((2 : ℝ) / 3) ((1 : ℝ) / 100))
    (capB14 : Cap ((1 : ℝ) / 3) ((49 : ℝ) / 192) ((2 : ℝ) / 3) ((1 : ℝ) / 100)) : Covered (1 / 3) (1 / 3) 0 (1 / 100) :=
  joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) (tableB_of_caps capB01 capB02 capB03 capB04 capB05 capB06 capB07 capB08 capB09 capB10 capB11 capB12 capB13 capB14 capB15 capB16 capB17 capB18 capB19)

/-- Conditional integration milestone, with exactly B13 and B14 left to prove. -/
theorem sixCovered_of_B13_B14
    (capB13 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 4) ((2 : ℝ) / 3) ((1 : ℝ) / 100))
    (capB14 : Cap ((1 : ℝ) / 3) ((49 : ℝ) / 192) ((2 : ℝ) / 3) ((1 : ℝ) / 100)) : SixCovered :=
  ⟨coveredA, coveredB_of_B13_B14 capB13 capB14, coveredC, coveredD, coveredE, coveredG⟩

end Frankl.Literature.LongAudit
