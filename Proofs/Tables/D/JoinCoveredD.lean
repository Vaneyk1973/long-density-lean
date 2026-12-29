import JoinTableD
import JoinCapD01
import JoinCapD02

namespace Frankl.Literature.LongAudit

theorem coveredD : Covered ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((7 : ℝ) / 24) ((7 : ℝ) / 1000) :=
  joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) (tableD_of_caps capD01 capD02)

end Frankl.Literature.LongAudit
