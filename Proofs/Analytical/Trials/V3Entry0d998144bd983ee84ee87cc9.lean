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
theorem longcert_rows_getd_mem_take_of_lt_le (rows : List (Nat × Nat × List Int)) (d : Nat × Nat × List Int) (i m : Nat) : i < m → m ≤ rows.length → rows.getD i d ∈ List.take m rows := by
    intro hi hm
    induction m generalizing rows i with
    | zero =>
        exact absurd hi (Nat.not_lt_zero i)
    | succ m ih =>
        cases rows with
        | nil =>
            exact absurd hm (Nat.not_succ_le_zero m)
        | cons a as =>
            cases i with
            | zero =>
                rw [List.take_succ_cons, List.getD_cons_zero, List.mem_cons]
                exact Or.inl rfl
            | succ k =>
                have hk : k < m := Nat.lt_of_succ_lt_succ hi
                have hm' : m ≤ as.length := Nat.le_of_succ_le_succ hm
                have hgoal : as.getD k d ∈ List.take m as := ih as k hk hm'
                rw [List.take_succ_cons, List.getD_cons_succ, List.mem_cons]
                exact Or.inr hgoal
end Frankl.Literature


#print axioms Frankl.Literature.longcert_rows_getd_mem_take_of_lt_le
#check Frankl.Literature.longcert_rows_getd_mem_take_of_lt_le
