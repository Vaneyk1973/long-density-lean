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
theorem longcert_append_singleton_getd_below_length (p : List Nat) (k i : Nat) : i < p.length → (p ++ [k]).getD i 0 = p.getD i 0 := by
    induction p generalizing i with
    | nil =>
        intro h
        exact False.elim (Nat.not_lt_zero i h)
    | cons a p ih =>
        intro h
        cases i with
        | zero => rfl
        | succ i =>
            exact ih i (Nat.lt_of_succ_lt_succ h)
end Frankl.Literature


#print axioms Frankl.Literature.longcert_append_singleton_getd_below_length
#check Frankl.Literature.longcert_append_singleton_getd_below_length
