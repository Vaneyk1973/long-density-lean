import LongMath
import V3Frozen
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_both_strict_clauses_from_covered (bitSum B : ℕ → ℕ → ℕ)
    (hF : ∀ d q : ℕ, bitSum d q = ∑ a ∈ Finset.range q, ∑ k ∈ Finset.range d, (a / 2 ^ k) % 2)
    (hB : ∀ d q : ℕ, B d q = d * q - 2 * bitSum d q)
    (Cap Covered : ℝ → ℝ → ℝ → ℝ → Prop)
    (hCap : ∀ a h c M, Cap a h c M ↔
      ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
        (∀ r < T, 0 ≤ x r) → (∑ r ∈ Finset.range T, x r) ≤ h →
        (∀ r < T, m r ≤ 2 ^ d ∧ (m r : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (r + 1), x s) →
        (∀ ell : ℕ, 1 ≤ ell → ell ≤ 512 →
          (fun (coeff Ecut : ℕ → ℕ → ℝ) =>
            S ≤ ∑ r ∈ Finset.range T, (coeff ell (r + 1) * x r - Ecut ell (r + 1) *
              ((B d (m r) : ℝ) / (2 : ℝ) ^ d - 2 * ((m r : ℝ) / (2 : ℝ) ^ d))))
            (fun l q => (a + (1 - c * min 1 (max 0 (2 - (q : ℝ) / (l : ℝ)))) *
              (2 * (bitSum q q : ℝ) / (q : ℝ))) / (q : ℝ) - 2 / ((max q l : ℕ) : ℝ))
            (fun l q => if l ≤ q then 1 / ((q : ℝ) * ((q : ℝ) + 1)) else 0)) → S ≤ M)
    (hCovered : ∀ a hmax b0 M, Covered a hmax b0 M ↔
      ∀ u β : ℝ, 0 ≤ u → u ≤ hmax → u ≤ β → β ≤ 1 / 3 → b0 ≤ β →
        ∃ h c : ℝ, 0 < h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧ 0 ≤ c ∧ c ≤ 1 ∧
          (∀ d m : ℕ, (m : ℝ) ≤ (1 - β) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M)
    (hA : Covered (4 / 3) (1 / 3) 0 (67 / 2000))
    (hBrow : Covered (1 / 3) (1 / 3) 0 (1 / 100))
    (hC : Covered (7 / 3) (1 / 3) 0 (139 / 1000))
    (hDrow : Covered (1 / 3) (1 / 3) (7 / 24) (7 / 1000))
    (hErow : Covered (7 / 3) (3 / 10) 0 (63 / 500))
    (hG : Covered (4 / 3) (7 / 24) (3 / 10) (11 / 400))
    (F : Finset (Finset α)) (hc : Frankl.UC F) (hpos : 1 ≤ (F.biUnion id).card) : ((3 * 2 ^ (F.biUnion id).card ≤ 50 * (F ∪ ({∅} : Finset (Finset α))).card) → ((∃ x ∈ (F.biUnion id), F.card < 2 * (F.filter (fun A => x ∈ A)).card) ∨ (∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))))) ∧ (∀ V : Finset α → ℝ, (∀ A ∈ F, 0 < V A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → V A ≤ V B) → V (F.biUnion id) = 1 → ((3 * (2 : ℝ) ^ (F.biUnion id).card ≤ 50 * (∑ A ∈ F, V A)) → ((∃ x ∈ (F.biUnion id), (∑ A ∈ F, V A) < 2 * (∑ A ∈ F.filter (fun A => x ∈ A), V A)) ∨ ((∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))) ∧ (∀ A ∈ F, ∀ B ∈ F, V A = V B))))) := by
    have hLaw : ∀ (I : Finset α) (D : Finset (Finset α)) (K : Finset α → α → Finset (Finset α)),
      (∀ X ∈ D, X ⊆ I) → (∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D) → (∅ : Finset α) ∈ D →
      (∀ A j y, y ∈ K A j ↔ y ⊆ (I \ A).erase j ∧ ∃ X ∈ D, j ∉ X ∧ A ∪ y ⊆ X) →
      ∀ (A R : Finset α) (i j : α) (E' H : Finset (Finset α))
          (S : ℝ → ℝ) (u v : ℝ),
          A ⊆ I → R = (I \ A).erase i →
          (i ∈ I \ A ∧ 3 * (K A i).card < 2 ^ ((I \ A).erase i).card ∧
            ∀ x ∈ I \ A, (K A i).card ≤ (K A x).card) →
          j ∈ R →
          (j ∈ I \ insert i A ∧ 3 * (K (insert i A) j).card < 2 ^ ((I \ insert i A).erase j).card ∧
            ∀ x ∈ I \ insert i A, (K (insert i A) j).card ≤ (K (insert i A) x).card) →
          (∀ Y, Y ∈ E' ↔ Y ⊆ R ∧ A ∪ Y ∈ D) → (∅ : Finset α) ∈ E' →
          H.Nonempty → H ⊆ E' → (∀ X ∈ H, ∀ Y ∈ E', Y ⊆ X → Y ∈ H) →
          (∀ a : ℝ, S a = (a * (H.card : ℝ) +
            ∑ k ∈ R, ∑ X ∈ H, if k ∈ X then (1 : ℝ) else -1) / (2 : ℝ) ^ R.card) →
          u = ((K A i).card : ℝ) / (2 : ℝ) ^ R.card →
          v = ((K (insert i A) j).card : ℝ) / (2 : ℝ) ^ (R.erase j).card →
          S (4 / 3) ≤ 67 / 2000 ∧ S (1 / 3) ≤ 1 / 100 ∧ S (7 / 3) ≤ 139 / 1000 ∧
          (7 / 24 ≤ v → S (1 / 3) ≤ 7 / 1000) ∧ (u ≤ 3 / 10 → S (7 / 3) ≤ 63 / 500) ∧
          (u ≤ 7 / 24 → 3 / 10 ≤ v → S (4 / 3) ≤ 11 / 400) := by
      intro I D K hD hMeet _ hK
      exact long_six_covered_ranges_imply_local_score_law I D K hD hMeet hK bitSum B hF hB Cap Covered hCap hCovered hA hBrow hC hDrow hErow hG
    exact long_two_primal_clauses_from_dual_partition_conclusion (long_dual_partition_conclusion_from_complete_order_exclusion (long_complete_order_exclusion_from_local_six_row_law hLaw)) F hc hpos
theorem long_quantitative_conclusion_from_same_covered (bitSum B : ℕ → ℕ → ℕ)
    (hF : ∀ d q : ℕ, bitSum d q = ∑ a ∈ Finset.range q, ∑ k ∈ Finset.range d, (a / 2 ^ k) % 2)
    (hB : ∀ d q : ℕ, B d q = d * q - 2 * bitSum d q)
    (Cap Covered : ℝ → ℝ → ℝ → ℝ → Prop)
    (hCap : ∀ a h c M, Cap a h c M ↔
      ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
        (∀ r < T, 0 ≤ x r) → (∑ r ∈ Finset.range T, x r) ≤ h →
        (∀ r < T, m r ≤ 2 ^ d ∧ (m r : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (r + 1), x s) →
        (∀ ell : ℕ, 1 ≤ ell → ell ≤ 512 →
          (fun (coeff Ecut : ℕ → ℕ → ℝ) =>
            S ≤ ∑ r ∈ Finset.range T, (coeff ell (r + 1) * x r - Ecut ell (r + 1) *
              ((B d (m r) : ℝ) / (2 : ℝ) ^ d - 2 * ((m r : ℝ) / (2 : ℝ) ^ d))))
            (fun l q => (a + (1 - c * min 1 (max 0 (2 - (q : ℝ) / (l : ℝ)))) *
              (2 * (bitSum q q : ℝ) / (q : ℝ))) / (q : ℝ) - 2 / ((max q l : ℕ) : ℝ))
            (fun l q => if l ≤ q then 1 / ((q : ℝ) * ((q : ℝ) + 1)) else 0)) → S ≤ M)
    (hCovered : ∀ a hmax b0 M, Covered a hmax b0 M ↔
      ∀ u β : ℝ, 0 ≤ u → u ≤ hmax → u ≤ β → β ≤ 1 / 3 → b0 ≤ β →
        ∃ h c : ℝ, 0 < h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧ 0 ≤ c ∧ c ≤ 1 ∧
          (∀ d m : ℕ, (m : ℝ) ≤ (1 - β) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M)
    (hA : Covered (4 / 3) (1 / 3) 0 (67 / 2000))
    (hBrow : Covered (1 / 3) (1 / 3) 0 (1 / 100))
    (hC : Covered (7 / 3) (1 / 3) 0 (139 / 1000))
    (hDrow : Covered (1 / 3) (1 / 3) (7 / 24) (7 / 1000))
    (hErow : Covered (7 / 3) (3 / 10) 0 (63 / 500))
    (hG : Covered (4 / 3) (7 / 24) (3 / 10) (11 / 400))
    (F : Finset (Finset α)) (n m : ℕ)
        (hUC : Frankl.UC F) (hStrict : ∀ x ∈ F.biUnion id, 2 * Frankl.freq F x < F.card)
        (hn : (F.biUnion id).card = n) (hn9 : 9 ≤ n) (hm : m = (F ∪ {∅}).card)
         :
        ((m : ℚ) ≤ (5759 : ℚ) / 96000 * (2 : ℚ) ^ n -
          (4 * (n : ℚ) + (4 : ℚ) / 3 - 20 +
            (∑ t ∈ Finset.Icc 5 (n - 2), ((4 : ℚ) / 3 + (t : ℚ) - 5) *
              ((2 ^ (n - t) % 3 : ℕ) : ℚ))) / (3 * ((4 : ℚ) / 3)) -
          (((if m % 2 = 1 then (1 : ℚ) else 2) - 1) * ((n : ℚ) - 1)) / ((4 : ℚ) / 3)) ∧
        ((n = 16 → m % 2 = 1 → m ≤ 3897) ∧ (n = 16 → m % 2 = 0 → m ≤ 3886)) := by
    have hLaw : ∀ (I : Finset α) (D : Finset (Finset α)) (K : Finset α → α → Finset (Finset α)),
      (∀ X ∈ D, X ⊆ I) → (∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D) → (∅ : Finset α) ∈ D →
      (∀ A j y, y ∈ K A j ↔ y ⊆ (I \ A).erase j ∧ ∃ X ∈ D, j ∉ X ∧ A ∪ y ⊆ X) →
      ∀ (A R : Finset α) (i j : α) (E' H : Finset (Finset α))
          (S : ℝ → ℝ) (u v : ℝ),
          A ⊆ I → R = (I \ A).erase i →
          (i ∈ I \ A ∧ 3 * (K A i).card < 2 ^ ((I \ A).erase i).card ∧
            ∀ x ∈ I \ A, (K A i).card ≤ (K A x).card) →
          j ∈ R →
          (j ∈ I \ insert i A ∧ 3 * (K (insert i A) j).card < 2 ^ ((I \ insert i A).erase j).card ∧
            ∀ x ∈ I \ insert i A, (K (insert i A) j).card ≤ (K (insert i A) x).card) →
          (∀ Y, Y ∈ E' ↔ Y ⊆ R ∧ A ∪ Y ∈ D) → (∅ : Finset α) ∈ E' →
          H.Nonempty → H ⊆ E' → (∀ X ∈ H, ∀ Y ∈ E', Y ⊆ X → Y ∈ H) →
          (∀ a : ℝ, S a = (a * (H.card : ℝ) +
            ∑ k ∈ R, ∑ X ∈ H, if k ∈ X then (1 : ℝ) else -1) / (2 : ℝ) ^ R.card) →
          u = ((K A i).card : ℝ) / (2 : ℝ) ^ R.card →
          v = ((K (insert i A) j).card : ℝ) / (2 : ℝ) ^ (R.erase j).card →
          S (4 / 3) ≤ 67 / 2000 ∧ S (1 / 3) ≤ 1 / 100 ∧ S (7 / 3) ≤ 139 / 1000 ∧
          (7 / 24 ≤ v → S (1 / 3) ≤ 7 / 1000) ∧ (u ≤ 3 / 10 → S (7 / 3) ≤ 63 / 500) ∧
          (u ≤ 7 / 24 → 3 / 10 ≤ v → S (4 / 3) ≤ 11 / 400) := by
      intro I D K hD hMeet _ hK
      exact long_six_covered_ranges_imply_local_score_law I D K hD hMeet hK bitSum B hF hB Cap Covered hCap hCovered hA hBrow hC hDrow hErow hG
    apply long_theorem_two_from_local_six_row_law F n m hUC hStrict hn hn9 hm
    intro I D K hI hD hK
    subst I
    obtain ⟨D', hEq, _, he, _, hs, hi, _⟩ :=
      long_theorem_two_from_witnessed_real_section_bound F (F.biUnion id) n m hUC rfl hStrict hn hn9 hm
    have same : D = D' := hD.trans hEq.symm
    rw [← same] at hs hi he
    exact hLaw _ D K hs hi he hK

theorem long_padding_from_covered (bitSum B : ℕ → ℕ → ℕ)
    (hF : ∀ d q : ℕ, bitSum d q = ∑ a ∈ Finset.range q, ∑ k ∈ Finset.range d, (a / 2 ^ k) % 2)
    (hB : ∀ d q : ℕ, B d q = d * q - 2 * bitSum d q)
    (Cap Covered : ℝ → ℝ → ℝ → ℝ → Prop)
    (hCap : ∀ a h c M, Cap a h c M ↔
      ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
        (∀ r < T, 0 ≤ x r) → (∑ r ∈ Finset.range T, x r) ≤ h →
        (∀ r < T, m r ≤ 2 ^ d ∧ (m r : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (r + 1), x s) →
        (∀ ell : ℕ, 1 ≤ ell → ell ≤ 512 →
          (fun (coeff Ecut : ℕ → ℕ → ℝ) =>
            S ≤ ∑ r ∈ Finset.range T, (coeff ell (r + 1) * x r - Ecut ell (r + 1) *
              ((B d (m r) : ℝ) / (2 : ℝ) ^ d - 2 * ((m r : ℝ) / (2 : ℝ) ^ d))))
            (fun l q => (a + (1 - c * min 1 (max 0 (2 - (q : ℝ) / (l : ℝ)))) *
              (2 * (bitSum q q : ℝ) / (q : ℝ))) / (q : ℝ) - 2 / ((max q l : ℕ) : ℝ))
            (fun l q => if l ≤ q then 1 / ((q : ℝ) * ((q : ℝ) + 1)) else 0)) → S ≤ M)
    (hCovered : ∀ a hmax b0 M, Covered a hmax b0 M ↔
      ∀ u β : ℝ, 0 ≤ u → u ≤ hmax → u ≤ β → β ≤ 1 / 3 → b0 ≤ β →
        ∃ h c : ℝ, 0 < h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧ 0 ≤ c ∧ c ≤ 1 ∧
          (∀ d m : ℕ, (m : ℝ) ≤ (1 - β) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M)
    (hA : Covered (4 / 3) (1 / 3) 0 (67 / 2000))
    (hBrow : Covered (1 / 3) (1 / 3) 0 (1 / 100))
    (hC : Covered (7 / 3) (1 / 3) 0 (139 / 1000))
    (hDrow : Covered (1 / 3) (1 / 3) (7 / 24) (7 / 1000))
    (hErow : Covered (7 / 3) (3 / 10) 0 (63 / 500))
    (hG : Covered (4 / 3) (7 / 24) (3 / 10) (11 / 400))
(F : Finset (Finset α)) (s d : ℕ) (hUC : Frankl.UC F) (hGround : (F.biUnion id).Nonempty)
(hs : s = F.card) (hMax : ∀ i ∈ F.biUnion id, Frankl.freq F i ≤ d)
(hAttained : ∃ i ∈ F.biUnion id, Frankl.freq F i = d)
(hStrict : ∀ i ∈ F.biUnion id, 2 * Frankl.freq F i < s) :
  192000 * (s - d) < 5759 * 2 ^ (F.biUnion id).card := by
    have hLaw : ∀ (I : Finset α) (D : Finset (Finset α)) (K : Finset α → α → Finset (Finset α)),
      (∀ X ∈ D, X ⊆ I) → (∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D) → (∅ : Finset α) ∈ D →
      (∀ A j y, y ∈ K A j ↔ y ⊆ (I \ A).erase j ∧ ∃ X ∈ D, j ∉ X ∧ A ∪ y ⊆ X) →
      ∀ (A R : Finset α) (i j : α) (E' H : Finset (Finset α))
          (S : ℝ → ℝ) (u v : ℝ),
          A ⊆ I → R = (I \ A).erase i →
          (i ∈ I \ A ∧ 3 * (K A i).card < 2 ^ ((I \ A).erase i).card ∧
            ∀ x ∈ I \ A, (K A i).card ≤ (K A x).card) →
          j ∈ R →
          (j ∈ I \ insert i A ∧ 3 * (K (insert i A) j).card < 2 ^ ((I \ insert i A).erase j).card ∧
            ∀ x ∈ I \ insert i A, (K (insert i A) j).card ≤ (K (insert i A) x).card) →
          (∀ Y, Y ∈ E' ↔ Y ⊆ R ∧ A ∪ Y ∈ D) → (∅ : Finset α) ∈ E' →
          H.Nonempty → H ⊆ E' → (∀ X ∈ H, ∀ Y ∈ E', Y ⊆ X → Y ∈ H) →
          (∀ a : ℝ, S a = (a * (H.card : ℝ) +
            ∑ k ∈ R, ∑ X ∈ H, if k ∈ X then (1 : ℝ) else -1) / (2 : ℝ) ^ R.card) →
          u = ((K A i).card : ℝ) / (2 : ℝ) ^ R.card →
          v = ((K (insert i A) j).card : ℝ) / (2 : ℝ) ^ (R.erase j).card →
          S (4 / 3) ≤ 67 / 2000 ∧ S (1 / 3) ≤ 1 / 100 ∧ S (7 / 3) ≤ 139 / 1000 ∧
          (7 / 24 ≤ v → S (1 / 3) ≤ 7 / 1000) ∧ (u ≤ 3 / 10 → S (7 / 3) ≤ 63 / 500) ∧
          (u ≤ 7 / 24 → 3 / 10 ≤ v → S (4 / 3) ≤ 11 / 400) := by
      intro I D K hD hMeet _ hK
      exact long_six_covered_ranges_imply_local_score_law I D K hD hMeet hK bitSum B hF hB Cap Covered hCap hCovered hA hBrow hC hDrow hErow hG
    exact long_corollary_eight_from_local_six_row_law hLaw F s d hUC hGround hs hMax hAttained hStrict

end Frankl.Literature


#print axioms Frankl.Literature.long_both_strict_clauses_from_covered
#check Frankl.Literature.long_both_strict_clauses_from_covered

#print axioms Frankl.Literature.long_quantitative_conclusion_from_same_covered
#check Frankl.Literature.long_quantitative_conclusion_from_same_covered

#print axioms Frankl.Literature.long_padding_from_covered
#check Frankl.Literature.long_padding_from_covered

