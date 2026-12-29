import JoinTableA
import JoinCapA01
import JoinCapA02
import JoinCapA03
import JoinCapA04
import JoinCapA05
import JoinCapA06
import JoinCapA07
import JoinCapA08
import JoinCapA09
import JoinCapA10
import JoinCapA11
import JoinCapA12
import JoinCapA13
import JoinCapA14
import JoinCapA15
import JoinCapA16

namespace Frankl.Literature.LongAudit

theorem coveredA : Covered ((4 : ℝ) / 3) ((1 : ℝ) / 3) ((0 : ℝ)) ((67 : ℝ) / 2000) :=
  joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) (tableA_of_caps capA01 capA02 capA03 capA04 capA05 capA06 capA07 capA08 capA09 capA10 capA11 capA12 capA13 capA14 capA15 capA16)

end Frankl.Literature.LongAudit
