import JoinTableB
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
import JoinCapB13
import JoinCapB14
import JoinCapB15
import JoinCapB16
import JoinCapB17
import JoinCapB18
import JoinCapB19

namespace Frankl.Literature.LongAudit

theorem coveredB : Covered ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((0 : ℝ)) ((1 : ℝ) / 100) :=
  joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) (tableB_of_caps capB01 capB02 capB03 capB04 capB05 capB06 capB07 capB08 capB09 capB10 capB11 capB12 capB13 capB14 capB15 capB16 capB17 capB18 capB19)

end Frankl.Literature.LongAudit
