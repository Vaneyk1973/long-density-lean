import JoinCoverage

open Finset

namespace Frankl.Literature.LongAudit

variable {α : Type} [DecidableEq α]

private theorem joinLocalScore (tables : SixCovered) (I : Finset α) (D : Finset (Finset α))
    (K : Finset α → α → Finset (Finset α))
    (hD : ∀ X ∈ D, X ⊆ I) (hMeet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (hK : ∀ A k y, y ∈ K A k ↔ y ⊆ (I \ A).erase k ∧ ∃ X ∈ D, k ∉ X ∧ A ∪ y ⊆ X) :
    ∀ (A R : Finset α) (i j : α) (E H : Finset (Finset α)) (S : ℝ → ℝ) (u v : ℝ),
      A ⊆ I → R = (I \ A).erase i →
      (i ∈ I \ A ∧ 3 * (K A i).card < 2 ^ ((I \ A).erase i).card ∧
        ∀ x ∈ I \ A, (K A i).card ≤ (K A x).card) → j ∈ R →
      (j ∈ I \ insert i A ∧ 3 * (K (insert i A) j).card < 2 ^ ((I \ insert i A).erase j).card ∧
        ∀ x ∈ I \ insert i A, (K (insert i A) j).card ≤ (K (insert i A) x).card) →
      (∀ Y, Y ∈ E ↔ Y ⊆ R ∧ A ∪ Y ∈ D) → (∅ : Finset α) ∈ E → H.Nonempty → H ⊆ E →
      (∀ X ∈ H, ∀ Y ∈ E, Y ⊆ X → Y ∈ H) →
      (∀ a : ℝ, S a = (a * (H.card : ℝ) +
        ∑ k ∈ R, ∑ X ∈ H, if k ∈ X then (1 : ℝ) else -1) / (2 : ℝ) ^ R.card) →
      u = ((K A i).card : ℝ) / (2 : ℝ) ^ R.card →
      v = ((K (insert i A) j).card : ℝ) / (2 : ℝ) ^ (R.erase j).card →
      S (4 / 3) ≤ 67 / 2000 ∧ S (1 / 3) ≤ 1 / 100 ∧ S (7 / 3) ≤ 139 / 1000 ∧
      (7 / 24 ≤ v → S (1 / 3) ≤ 7 / 1000) ∧ (u ≤ 3 / 10 → S (7 / 3) ≤ 63 / 500) ∧
      (u ≤ 7 / 24 → 3 / 10 ≤ v → S (4 / 3) ≤ 11 / 400) :=
  long_six_covered_ranges_imply_local_score_law I D K hD hMeet hK F B
    (fun _ _ => rfl) (fun _ _ => rfl) Cap Covered (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl) tables.1 tables.2.1 tables.2.2.1 tables.2.2.2.1
    tables.2.2.2.2.1 tables.2.2.2.2.2

/-- The uniform and weighted assertions conditional on the six certified tables. -/
theorem joinMain_of_covered (tables : SixCovered) (family : Finset (Finset α))
    (hc : Frankl.UC family) (hpos : 1 ≤ (family.biUnion id).card) :
    let Partition := ∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧
      (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = family.biUnion id ∧
      (∀ A : Finset α, A ∈ family ↔ ∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id)
    ((3 * 2 ^ (family.biUnion id).card ≤ 50 * (family ∪ ({∅} : Finset (Finset α))).card) →
      (∃ x ∈ family.biUnion id, family.card < 2 * (family.filter (fun A => x ∈ A)).card) ∨ Partition) ∧
    (∀ V : Finset α → ℝ, (∀ A ∈ family, 0 < V A) →
      (∀ A ∈ family, ∀ B ∈ family, A ⊆ B → V A ≤ V B) → V (family.biUnion id) = 1 →
      3 * (2 : ℝ) ^ (family.biUnion id).card ≤ 50 * (∑ A ∈ family, V A) →
      (∃ x ∈ family.biUnion id, (∑ A ∈ family, V A) < 2 * (∑ A ∈ family.filter (fun A => x ∈ A), V A)) ∨
      (Partition ∧ ∀ A ∈ family, ∀ B ∈ family, V A = V B)) :=
  long_two_primal_clauses_from_dual_partition_conclusion
    (long_dual_partition_conclusion_from_complete_order_exclusion
      (long_complete_order_exclusion_from_local_six_row_law
        (fun I D K hD hMeet _ hK => joinLocalScore tables I D K hD hMeet hK))) family hc hpos

/-- The quantitative bound and the two parity bounds at dimension 16. -/
theorem joinQuantitative_of_covered (tables : SixCovered) (family : Finset (Finset α))
    (n m : ℕ) (hUC : Frankl.UC family)
    (hStrict : ∀ x ∈ family.biUnion id, 2 * Frankl.freq family x < family.card)
    (hn : (family.biUnion id).card = n) (hn9 : 9 ≤ n) (hm : m = (family ∪ {∅}).card) :
    ((m : ℚ) ≤ (5759 : ℚ) / 96000 * (2 : ℚ) ^ n -
      (4 * (n : ℚ) + (4 : ℚ) / 3 - 20 +
        ∑ t ∈ Icc 5 (n - 2), ((4 : ℚ) / 3 + (t : ℚ) - 5) * ((2 ^ (n - t) % 3 : ℕ) : ℚ)) /
          (3 * ((4 : ℚ) / 3)) -
      (((if m % 2 = 1 then (1 : ℚ) else 2) - 1) * ((n : ℚ) - 1)) / ((4 : ℚ) / 3)) ∧
    ((n = 16 → m % 2 = 1 → m ≤ 3897) ∧ (n = 16 → m % 2 = 0 → m ≤ 3886)) :=
  long_theorem_two_from_local_six_row_law family n m hUC hStrict hn hn9 hm (by
    intro I D K hI hD hK
    subst I
    obtain ⟨D', hEq, _, he, _, hs, hi, _⟩ :=
      long_theorem_two_from_witnessed_real_section_bound family (family.biUnion id) n m
        hUC rfl hStrict hn hn9 hm
    have same : D = D' := hD.trans hEq.symm
    rw [← same] at hs hi he
    exact joinLocalScore tables _ D K hs hi hK)

/-- The padding corollary conditional on the six certified tables. -/
theorem joinPadding_of_covered (tables : SixCovered) (family : Finset (Finset α))
    (s d : ℕ) (hUC : Frankl.UC family) (hGround : (family.biUnion id).Nonempty)
    (hs : s = family.card) (hMax : ∀ i ∈ family.biUnion id, Frankl.freq family i ≤ d)
    (hAttained : ∃ i ∈ family.biUnion id, Frankl.freq family i = d)
    (hStrict : ∀ i ∈ family.biUnion id, 2 * Frankl.freq family i < s) :
    192000 * (s - d) < 5759 * 2 ^ (family.biUnion id).card :=
  long_corollary_eight_from_local_six_row_law
    (fun I D K hD hMeet _ hK => joinLocalScore tables I D K hD hMeet hK)
    family s d hUC hGround hs hMax hAttained hStrict

/-- Exact Section 8 density comparisons in the three early-section cases. -/
theorem joinDensityChecks :
    let L : ℚ := 4 / 3
    let A : ℚ := 67 / 2000
    let overhead := A / 2 + (L + 1) / 48
    let P : ℚ := 5759 / 96000
    (overhead + (7 / 1000) / 4 + A / 8 + (139 / 1000) / 16) / L ≤ P ∧
    (overhead + (1 / 100) / 4 + A / 8 + (63 / 500) / 16) / L ≤ P ∧
    (overhead + (1 / 100) / 4 + (11 / 400) / 8 + (139 / 1000) / 16) / L ≤ P ∧
    P < 3 / 50 := by decide +kernel

end Frankl.Literature.LongAudit
