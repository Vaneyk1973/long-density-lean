import LongMath
namespace LongCert
inductive Tree where
  | leaf (weights : List (Nat × Nat))
  | node (j s : Nat) (left right : Tree)
structure Row where
  num : Nat
  den : Nat
  depth : Nat
  height : Nat
  tree : Tree
def Tree.count : Tree → Nat
  | .leaf _ => 1
  | .node _ _ l r => l.count + r.count
def weightTotal (w : List (Nat × Nat)) : Nat := (w.map Prod.snd).sum
def mass (w : List (Nat × Nat)) (j : Nat) : Nat :=
  (w.map fun p => if p.1 = j then p.2 else 0).sum
def goodCuts (w : List (Nat × Nat)) : Bool :=
  !w.isEmpty && w.all (fun p => 0 < p.1 && p.1 ≤ 512 && 0 < p.2)
def Tree.valid (H : Nat) : Tree → Bool
  | .leaf w => goodCuts w
  | .node j s l r => 0 < j && j ≤ H && 0 < s && l.valid H && r.valid H
def gridNum (q : Nat) (h : Nat) (den : Nat) : List Nat :=
  ((List.range (6 * 2^q)).filter fun i =>
    i % 6 != 1 && i % 6 != 5 && i * den < h * (6 * 2^q))
def leafOK (w : List (Nat × Nat)) (j : Nat) : Bool :=
  goodCuts w && 0 < weightTotal w && mass w j ≤ weightTotal w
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

