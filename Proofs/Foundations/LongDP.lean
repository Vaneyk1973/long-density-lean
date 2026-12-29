import Init
namespace LongCert
def stepMax (prev : Option Int) (cur : Option Int) : Option Int :=
  match prev, cur with
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)
def cell (prior : Option Int) (val : Int) (lo hi k : Nat) : Option Int :=
  if lo ≤ k ∧ k ≤ hi then prior.map (fun v => v + val) else none
def scan (prior : List (Option Int)) (vals : List Int) (lo hi k : Nat)
    (best : Option Int) : List (Option Int) :=
  match prior, vals with
  | a :: xs, v :: vs =>
    let z := stepMax best (cell a v lo hi k)
    z :: scan xs vs lo hi (k+1) z
  | _, _ => []
def firstRow (n : Nat) := List.replicate n (some (0 : Int))
def runRows (states : List (Option Int)) (rows : List (Nat × Nat × List Int)) : List (Option Int) :=
  rows.foldl (fun x r => scan x r.2.2 r.1 r.2.1 0 none) states
end LongCert


namespace LongReplay
open LongCert
def Verified (rows : List (Nat × Nat × List Int)) (width : Nat)
    (value offset scale num den : Int) : Prop :=
  (runRows (firstRow width) rows)[width-1]? = some (some value) ∧
  0 < scale ∧ 0 < den ∧ (offset + value) * den ≤ num * scale
end LongReplay
