import JoinTableG
import JoinCapG01

namespace Frankl.Literature.LongAudit

theorem coveredG : Covered ((4 : ℝ) / 3) ((7 : ℝ) / 24) ((3 : ℝ) / 10) ((11 : ℝ) / 400) :=
  joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) (tableG_of_caps capG01)

end Frankl.Literature.LongAudit
