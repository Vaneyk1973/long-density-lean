import JoinCoverage

open Finset Frankl.Literature Frankl.Literature.LongAudit
namespace LongReplay

/-- The six numerical bounds for a local section and a nonempty ideal. -/
def LocalScores (α : Type) [DecidableEq α] : Prop :=
  ∀ (I : Finset α) (D : Finset (Finset α)) (K : Finset α → α → Finset (Finset α)),
      (∀ X ∈ D, X ⊆ I) → (∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D) → (∅ : Finset α) ∈ D →
      (∀ A j y, y ∈ K A j ↔ y ⊆ (I \ A).erase j ∧ ∃ X ∈ D, j ∉ X ∧ A ∪ y ⊆ X) →
      ∀ (A R : Finset α) (i j : α) (E H : Finset (Finset α)) (S : ℝ → ℝ) (u v : ℝ),
        A ⊆ I → R = (I \ A).erase i →
        (i ∈ I \ A ∧ 3 * (K A i).card < 2 ^ ((I \ A).erase i).card ∧
          ∀ x ∈ I \ A, (K A i).card ≤ (K A x).card) →
        j ∈ R →
        (j ∈ I \ insert i A ∧ 3 * (K (insert i A) j).card < 2 ^ ((I \ insert i A).erase j).card ∧
          ∀ x ∈ I \ insert i A, (K (insert i A) j).card ≤ (K (insert i A) x).card) →
        (∀ Y, Y ∈ E ↔ Y ⊆ R ∧ A ∪ Y ∈ D) → (∅ : Finset α) ∈ E →
        H.Nonempty → H ⊆ E → (∀ X ∈ H, ∀ Y ∈ E, Y ⊆ X → Y ∈ H) →
        (∀ a : ℝ, S a = (a * (H.card : ℝ) +
          ∑ k ∈ R, ∑ X ∈ H, if k ∈ X then (1 : ℝ) else -1) / (2 : ℝ) ^ R.card) →
        u = ((K A i).card : ℝ) / (2 : ℝ) ^ R.card →
        v = ((K (insert i A) j).card : ℝ) / (2 : ℝ) ^ (R.erase j).card →
        S (4 / 3) ≤ 67 / 2000 ∧ S (1 / 3) ≤ 1 / 100 ∧ S (7 / 3) ≤ 139 / 1000 ∧
        (7 / 24 ≤ v → S (1 / 3) ≤ 7 / 1000) ∧ (u ≤ 3 / 10 → S (7 / 3) ≤ 63 / 500) ∧
        (u ≤ 7 / 24 → 3 / 10 ≤ v → S (4 / 3) ≤ 11 / 400)

theorem localScores_of_six (six : SixCovered) (α : Type) [DecidableEq α] :
    LocalScores α := by
  obtain ⟨ta,tb,tc,td,te,tg⟩ := six
  intro I D K hd hi _ hk
  exact long_six_covered_ranges_imply_local_score_law I D K hd hi hk F B
    (fun _ _ => rfl) (fun _ _ => rfl) Cap Covered (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl) ta tb tc td te tg

variable {α : Type} [DecidableEq α]

def Quantitative (α : Type) [DecidableEq α] : Prop :=
  ∀ (U : Finset (Finset α)) (n m : ℕ), Frankl.UC U →
    (∀ x ∈ U.biUnion id, 2 * Frankl.freq U x < U.card) →
    (U.biUnion id).card = n → 9 ≤ n → m = (U ∪ {∅}).card →
    ((m : ℚ) ≤ (5759 : ℚ) / 96000 * 2 ^ n -
      (4 * (n : ℚ) + 4 / 3 - 20 +
        (∑ t ∈ Icc 5 (n - 2), ((4 : ℚ) / 3 + t - 5) * ((2 ^ (n - t) % 3 : ℕ) : ℚ))) /
        (3 * ((4 : ℚ) / 3)) -
      (((if m % 2 = 1 then (1 : ℚ) else 2) - 1) * ((n : ℚ) - 1)) / ((4 : ℚ) / 3)) ∧
    ((n = 16 → m % 2 = 1 → m ≤ 3897) ∧ (n = 16 → m % 2 = 0 → m ≤ 3886))

theorem quantitative_of_six (six : SixCovered) (α : Type) [DecidableEq α] :
    Quantitative α := by
  intro U n m hU hlt hn h9 hm
  apply long_theorem_two_from_local_six_row_law U n m hU hlt hn h9 hm
  intro I D K hI hD hK
  obtain ⟨D', hd, _, he, _, hs, hi, _⟩ :=
    long_theorem_two_from_witnessed_real_section_bound U I n m hU hI
      (hI.symm ▸ hlt) ((congrArg Finset.card hI).trans hn) h9 hm
  have eq := hd.trans hD.symm
  rw [eq] at hs hi he
  exact localScores_of_six six α I D K hs hi he hK

def Padding (α : Type) [DecidableEq α] : Prop :=
  ∀ (U : Finset (Finset α)) (s d : ℕ), Frankl.UC U → (U.biUnion id).Nonempty →
    s = U.card → (∀ i ∈ U.biUnion id, Frankl.freq U i ≤ d) →
    (∃ i ∈ U.biUnion id, Frankl.freq U i = d) →
    (∀ i ∈ U.biUnion id, 2 * Frankl.freq U i < s) →
    192000 * (s - d) < 5759 * 2 ^ (U.biUnion id).card

theorem padding_of_six (six : SixCovered) (α : Type) [DecidableEq α] : Padding α :=
  long_corollary_eight_from_local_six_row_law (localScores_of_six six α)

def PartitionFamily (U : Finset (Finset α)) : Prop :=
  ∃ P : Finset (Finset α), (∀ X ∈ P, X.Nonempty) ∧
    (∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → X ∩ Y = ∅) ∧ P.biUnion id = U.biUnion id ∧
    (∀ X : Finset α, X ∈ U ↔ ∃ S : Finset (Finset α), S ⊆ P ∧ X = S.biUnion id)

def StrictClauses (α : Type) [DecidableEq α] : Prop :=
  ∀ (U : Finset (Finset α)), Frankl.UC U → 1 ≤ (U.biUnion id).card →
    (3 * 2 ^ (U.biUnion id).card ≤ 50 * (U ∪ {∅}).card →
      (∃ x ∈ U.biUnion id, U.card < 2 * (U.filter (fun A => x ∈ A)).card) ∨ PartitionFamily U) ∧
    (∀ V : Finset α → ℝ, (∀ A ∈ U, 0 < V A) →
      (∀ A ∈ U, ∀ B ∈ U, A ⊆ B → V A ≤ V B) → V (U.biUnion id) = 1 →
      3 * (2 : ℝ) ^ (U.biUnion id).card ≤ 50 * (∑ A ∈ U, V A) →
      (∃ x ∈ U.biUnion id, (∑ A ∈ U, V A) < 2 * (∑ A ∈ U.filter (fun A => x ∈ A), V A)) ∨
      (PartitionFamily U ∧ ∀ A ∈ U, ∀ B ∈ U, V A = V B))

theorem strictClauses_of_six (six : SixCovered) (α : Type) [DecidableEq α] : StrictClauses α :=
  long_two_primal_clauses_from_dual_partition_conclusion
    (long_dual_partition_conclusion_from_complete_order_exclusion
      (long_complete_order_exclusion_from_local_six_row_law (localScores_of_six six α)))

end LongReplay
