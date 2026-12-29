import V3Entry0d998144bd983ee84ee87cc9
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem longcert_runrows_getd_strict_width_and_row_bounds (n : Nat) (rows : List (Nat × Nat × List Int)) (m r : Nat) (x : Int) : m ≤ rows.length → r < (LongCert.runRows (LongCert.firstRow n) (List.take m rows)).length → (LongCert.runRows (LongCert.firstRow n) (List.take m rows)).getD r none = some x → (r < n ∧ ∀ i : Nat, i < m → r < ((rows.getD i (0, 0, [])).2.2).length) := by
    intro hm hr _hget
    have hWidth := Frankl.Literature.longcert_runrows_arbitrary_width_bound (states := LongCert.firstRow n) (rows := List.take m rows)
    have hLeN : (LongCert.runRows (LongCert.firstRow n) (List.take m rows)).length ≤ n := by
      simpa [LongCert.firstRow] using hWidth.1
    constructor
    · exact Nat.lt_of_lt_of_le hr hLeN
    · intro i hi
      have hmem : rows.getD i (0, 0, []) ∈ List.take m rows :=
        Frankl.Literature.longcert_rows_getd_mem_take_of_lt_le (rows := rows) (i := i) (m := m) (0, 0, []) hi hm
      have hrow := hWidth.2 (rows.getD i (0, 0, [])) hmem
      exact Nat.lt_of_lt_of_le hr hrow
end Frankl.Literature


#print axioms Frankl.Literature.longcert_runrows_getd_strict_width_and_row_bounds
#check Frankl.Literature.longcert_runrows_getd_strict_width_and_row_bounds
