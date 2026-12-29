import JoinTableE
import JoinCapE01
import JoinCapE02
import JoinCapE03
import JoinCapE04
import JoinCapE05

namespace Frankl.Literature.LongAudit

theorem coveredE : Covered ((7 : ℝ) / 3) ((3 : ℝ) / 10) ((0 : ℝ)) ((63 : ℝ) / 500) :=
  joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) (tableE_of_caps capE01 capE02 capE03 capE04 capE05)

end Frankl.Literature.LongAudit
