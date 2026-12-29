import JoinTableC
import JoinCapC01
import JoinCapC02
import JoinCapC03
import JoinCapC04
import JoinCapC05
import JoinCapC06
import JoinCapC07
import JoinCapC08
import JoinCapC09
import JoinCapC10
import JoinCapC11
import JoinCapC12
import JoinCapC13
import JoinCapC14
import JoinCapC15

namespace Frankl.Literature.LongAudit

theorem coveredC : Covered ((7 : ℝ) / 3) ((1 : ℝ) / 3) ((0 : ℝ)) ((139 : ℝ) / 1000) :=
  joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) (tableC_of_caps capC01 capC02 capC03 capC04 capC05 capC06 capC07 capC08 capC09 capC10 capC11 capC12 capC13 capC14 capC15)

end Frankl.Literature.LongAudit
