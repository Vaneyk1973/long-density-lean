import V3BatchLeaf0
import V3BatchLeaf1
import V3BatchLeaf2
import V3BatchLeaf3
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem longcert_scan_output_getd_source_index (n : Nat) (rows : List (Nat × Nat × List Int)) (m r : Nat) (x : Int) : m < rows.length → r < (LongCert.scan (LongCert.runRows (LongCert.firstRow n) (List.take m rows)) (rows.getD m (0, 0, [])).2.2 (rows.getD m (0, 0, [])).1 (rows.getD m (0, 0, [])).2.1 0 none).length → (LongCert.scan (LongCert.runRows (LongCert.firstRow n) (List.take m rows)) (rows.getD m (0, 0, [])).2.2 (rows.getD m (0, 0, [])).1 (rows.getD m (0, 0, [])).2.1 0 none).getD r none = some x → ∃ d : Nat, d ≤ r ∧ d < (LongCert.runRows (LongCert.firstRow n) (List.take m rows)).length ∧ d < (rows.getD m (0, 0, [])).2.2.length ∧ (rows.getD m (0, 0, [])).1 ≤ d ∧ d ≤ (rows.getD m (0, 0, [])).2.1 ∧ ∃ y : Int, (LongCert.runRows (LongCert.firstRow n) (List.take m rows)).getD d none = some y ∧ x = y + (rows.getD m (0, 0, [])).2.2.getD d 0 := by
    intro _hm hlen hget
    have hres := Frankl.Literature.longcert_scan_getd_some_extracts_cell
      (LongCert.runRows (LongCert.firstRow n) (List.take m rows))
      ((rows.getD m (0, 0, [])).2.2)
      ((rows.getD m (0, 0, [])).1)
      ((rows.getD m (0, 0, [])).2.1)
      0 none r x hlen hget
    rcases hres with hbad | ⟨d, y, hdr, hdS, hdv, _hcell, hprior, hlo, hhi, hx⟩
    · cases hbad
    · have hlo' : (rows.getD m (0, 0, [])).1 ≤ d := by simpa only [Nat.zero_add] using hlo
      have hhi' : d ≤ (rows.getD m (0, 0, [])).2.1 := by simpa only [Nat.zero_add] using hhi
      exact ⟨d, hdr, hdS, hdv, hlo', hhi', y, hprior, hx⟩
end Frankl.Literature


#print axioms Frankl.Literature.longcert_scan_output_getd_source_index
#check Frankl.Literature.longcert_scan_output_getd_source_index
