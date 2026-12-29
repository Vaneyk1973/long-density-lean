import LongDP
import LongMath
namespace LongReplay
abbrev Rows := List (Nat × Nat × List Int)
def low (m : Rows) (i : Nat) := (m.getD i (0,0,[])).1
def high (m : Rows) (i : Nat) := (m.getD i (0,0,[])).2.1
def val (m : Rows) (i j : Nat) := (m.getD i (0,0,[])).2.2.getD j 0
def PrefixOK (m : Rows) (w : Nat) (v : Int) : Prop :=
  Nat.rec (fun _ : ℕ => (0 : WithBot ℤ))
    (fun i (prior : ℕ → WithBot ℤ) s =>
      ((Finset.range (s+1)).filter (fun j => low m i ≤ j ∧ j ≤ high m i)).sup
        (fun j => prior j + (val m i j : WithBot ℤ))) m.length (w-1) ≤ (v : WithBot ℤ)
end LongReplay
