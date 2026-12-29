import JoinFinal
open Frankl.Literature.LongAudit
theorem LongCertificateAudit.checked : (Covered (4/3) (1/3) 0 (67/2000) ∧
  Covered (1/3) (1/3) 0 (1/100) ∧
  Covered (7/3) (1/3) 0 (139/1000) ∧
  Covered (1/3) (1/3) (7/24) (7/1000) ∧
  Covered (7/3) (3/10) 0 (63/500) ∧
  Covered (4/3) (7/24) (3/10) (11/400)) := by
  exact @Frankl.Literature.LongAudit.section8_sixCovered
#print axioms LongCertificateAudit.checked
