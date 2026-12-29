import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.IntervalCases

namespace Frankl
variable {α : Type} [DecidableEq α]

def UC (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

def freq (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter fun A => x ∈ A).card

def Abundant (F : Finset (Finset α)) (x : α) : Prop :=
  F.card ≤ 2 * freq F x

def Winner (F : Finset (Finset α)) : Prop :=
  ∃ x, Abundant F x

def TripleGoal : Prop :=
  ∀ {β : Type} [DecidableEq β] (F : Finset (Finset β)), UC F →
    ∀ T ∈ F, T.card = 3 → Winner F

def FranklGoal : Prop :=
  ∀ {β : Type} [DecidableEq β] (F : Finset (Finset β)), UC F →
    (∃ A ∈ F, A.Nonempty) → Winner F

end Frankl
open Finset
namespace Frankl.Literature
theorem longMain {α : Type} [DecidableEq α]  (F : Finset (Finset α)) (hc : Frankl.UC F) (hpos : 1 ≤ (F.biUnion id).card) : ((3 * 2 ^ (F.biUnion id).card ≤ 50 * (F ∪ ({∅} : Finset (Finset α))).card) → ((∃ x ∈ (F.biUnion id), F.card < 2 * (F.filter (fun A => x ∈ A)).card) ∨ (∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))))) ∧ (∀ V : Finset α → ℝ, (∀ A ∈ F, 0 < V A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → V A ≤ V B) → V (F.biUnion id) = 1 → ((3 * (2 : ℝ) ^ (F.biUnion id).card ≤ 50 * (∑ A ∈ F, V A)) → ((∃ x ∈ (F.biUnion id), (∑ A ∈ F, V A) < 2 * (∑ A ∈ F.filter (fun A => x ∈ A), V A)) ∨ ((∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))) ∧ (∀ A ∈ F, ∀ B ∈ F, V A = V B))))) := by
  sorry
theorem longMargin {α : Type} [DecidableEq α] (F : Finset (Finset α)) (n m : ℕ) : UC F → (∀ x, x ∈ F.biUnion id → 2 * freq F x < F.card) → (F.biUnion id).card = n → 9 ≤ n → m = (F ∪ {∅}).card → (((m : ℚ) ≤ (5759 : ℚ) / 96000 * (2 : ℚ) ^ n - (4 * (n : ℚ) + (4 : ℚ) / 3 - 20 + Finset.sum (Finset.Icc 5 (n - 2)) (fun t : ℕ => (((4 : ℚ) / 3 + (t : ℚ) - 5) * ((2 ^ (n - t) % 3 : ℕ) : ℚ)))) / (3 * ((4 : ℚ) / 3)) - (((if m % 2 = 1 then (1 : ℚ) else 2) - 1) * ((n : ℚ) - 1)) / ((4 : ℚ) / 3)) ∧ ((n = 16 → m % 2 = 1 → m ≤ 3897) ∧ (n = 16 → m % 2 = 0 → m ≤ 3886))) := by
  sorry
theorem longPadding {α : Type} [DecidableEq α] (F : Finset (Finset α)) (s d : ℕ) (hUC : Frankl.UC F) (hGround : (F.biUnion id).Nonempty)
    (hs : s = F.card) (hMax : ∀ i ∈ F.biUnion id, Frankl.freq F i ≤ d)
    (hAttained : ∃ i ∈ F.biUnion id, Frankl.freq F i = d)
    (hStrict : ∀ i ∈ F.biUnion id, 2 * Frankl.freq F i < s) :
      192000 * (s - d) < 5759 * 2 ^ (F.biUnion id).card := by
  sorry
end Frankl.Literature
