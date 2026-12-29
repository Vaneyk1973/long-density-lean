import JoinConclusions
import JoinCoveredA
import JoinCoveredB
import JoinCoveredC
import JoinCoveredD
import JoinCoveredE
import JoinCoveredG

namespace Frankl.Literature.LongAudit

/-- All six Section 8 tables, from the original subdivided certificate. -/
theorem section8_sixCovered : SixCovered :=
  ⟨coveredA, coveredB, coveredC, coveredD, coveredE, coveredG⟩

variable {α : Type} [DecidableEq α]

theorem section8_main : type_of% (@joinMain_of_covered α _ section8_sixCovered) :=
  joinMain_of_covered section8_sixCovered

theorem section8_quantitative : type_of% (@joinQuantitative_of_covered α _ section8_sixCovered) :=
  joinQuantitative_of_covered section8_sixCovered

theorem section8_padding : type_of% (@joinPadding_of_covered α _ section8_sixCovered) :=
  joinPadding_of_covered section8_sixCovered

#print axioms section8_sixCovered
#print axioms section8_main
#print axioms section8_quantitative
#print axioms section8_padding

end Frankl.Literature.LongAudit
