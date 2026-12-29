import AuditCoverage
import AuditCE

open Finset
namespace Frankl.Literature
theorem longMain {α : Type} [DecidableEq α]
    (a : LongAudit.Covered (4/3) (1/3) 0 (67/2000))
    (b : LongAudit.Covered (1/3) (1/3) 0 (1/100))
    (drow : LongAudit.Covered (1/3) (1/3) (7/24) (7/1000))
    (g : LongAudit.Covered (4/3) (7/24) (3/10) (11/400))
     (F : Finset (Finset α)) (hc : Frankl.UC F) (hpos : 1 ≤ (F.biUnion id).card) : ((3 * 2 ^ (F.biUnion id).card ≤ 50 * (F ∪ ({∅} : Finset (Finset α))).card) → ((∃ x ∈ (F.biUnion id), F.card < 2 * (F.filter (fun A => x ∈ A)).card) ∨ (∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))))) ∧ (∀ V : Finset α → ℝ, (∀ A ∈ F, 0 < V A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → V A ≤ V B) → V (F.biUnion id) = 1 → ((3 * (2 : ℝ) ^ (F.biUnion id).card ≤ 50 * (∑ A ∈ F, V A)) → ((∃ x ∈ (F.biUnion id), (∑ A ∈ F, V A) < 2 * (∑ A ∈ F.filter (fun A => x ∈ A), V A)) ∨ ((∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))) ∧ (∀ A ∈ F, ∀ B ∈ F, V A = V B))))) := by
  exact long_both_strict_clauses_from_covered LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl)
    LongAudit.Cap LongAudit.Covered (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    a b LongAudit.C drow LongAudit.E g F hc hpos
theorem longMargin {α : Type} [DecidableEq α]
    (a : LongAudit.Covered (4/3) (1/3) 0 (67/2000))
    (b : LongAudit.Covered (1/3) (1/3) 0 (1/100))
    (drow : LongAudit.Covered (1/3) (1/3) (7/24) (7/1000))
    (g : LongAudit.Covered (4/3) (7/24) (3/10) (11/400))
    (F : Finset (Finset α)) (n m : ℕ) : UC F → (∀ x, x ∈ F.biUnion id → 2 * freq F x < F.card) → (F.biUnion id).card = n → 9 ≤ n → m = (F ∪ {∅}).card → (((m : ℚ) ≤ (5759 : ℚ) / 96000 * (2 : ℚ) ^ n - (4 * (n : ℚ) + (4 : ℚ) / 3 - 20 + Finset.sum (Finset.Icc 5 (n - 2)) (fun t : ℕ => (((4 : ℚ) / 3 + (t : ℚ) - 5) * ((2 ^ (n - t) % 3 : ℕ) : ℚ)))) / (3 * ((4 : ℚ) / 3)) - (((if m % 2 = 1 then (1 : ℚ) else 2) - 1) * ((n : ℚ) - 1)) / ((4 : ℚ) / 3)) ∧ ((n = 16 → m % 2 = 1 → m ≤ 3897) ∧ (n = 16 → m % 2 = 0 → m ≤ 3886))) := by
  intro hUC hStrict hn hge hm
  exact long_quantitative_conclusion_from_same_covered LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl)
    LongAudit.Cap LongAudit.Covered (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    a b LongAudit.C drow LongAudit.E g F n m hUC hStrict hn hge hm
theorem longPadding {α : Type} [DecidableEq α]
    (a : LongAudit.Covered (4/3) (1/3) 0 (67/2000))
    (b : LongAudit.Covered (1/3) (1/3) 0 (1/100))
    (drow : LongAudit.Covered (1/3) (1/3) (7/24) (7/1000))
    (g : LongAudit.Covered (4/3) (7/24) (3/10) (11/400))
    (F : Finset (Finset α)) (s d : ℕ) (hUC : Frankl.UC F) (hGround : (F.biUnion id).Nonempty)
    (hs : s = F.card) (hMax : ∀ i ∈ F.biUnion id, Frankl.freq F i ≤ d)
    (hAttained : ∃ i ∈ F.biUnion id, Frankl.freq F i = d)
    (hStrict : ∀ i ∈ F.biUnion id, 2 * Frankl.freq F i < s) :
      192000 * (s - d) < 5759 * 2 ^ (F.biUnion id).card := by
  exact long_padding_from_covered LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl)
    LongAudit.Cap LongAudit.Covered (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    a b LongAudit.C drow LongAudit.E g F s d hUC hGround hs hMax hAttained hStrict
end Frankl.Literature

