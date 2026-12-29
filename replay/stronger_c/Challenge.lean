-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import LongMath
open Finset
namespace Frankl.Literature.LongAudit
def F (d q : ℕ) := ∑ a ∈ Finset.range q, ∑ k ∈ Finset.range d, (a / 2 ^ k) % 2
def B (d q : ℕ) := d * q - 2 * F d q
def Cap (a h c M : ℝ) : Prop := ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
        (∀ r < T, 0 ≤ x r) → (∑ r ∈ Finset.range T, x r) ≤ h →
        (∀ r < T, m r ≤ 2 ^ d ∧ (m r : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (r + 1), x s) →
        (∀ ell : ℕ, 1 ≤ ell → ell ≤ 512 →
          (fun (coeff Ecut : ℕ → ℕ → ℝ) =>
            S ≤ ∑ r ∈ Finset.range T, (coeff ell (r + 1) * x r - Ecut ell (r + 1) *
              ((B d (m r) : ℝ) / (2 : ℝ) ^ d - 2 * ((m r : ℝ) / (2 : ℝ) ^ d))))
            (fun l q => (a + (1 - c * min 1 (max 0 (2 - (q : ℝ) / (l : ℝ)))) *
              (2 * (F q q : ℝ) / (q : ℝ))) / (q : ℝ) - 2 / ((max q l : ℕ) : ℝ))
            (fun l q => if l ≤ q then 1 / ((q : ℝ) * ((q : ℝ) + 1)) else 0)) → S ≤ M
def Covered (a hmax b0 M : ℝ) : Prop := ∀ u β : ℝ, 0 ≤ u → u ≤ hmax → u ≤ β → β ≤ 1 / 3 → b0 ≤ β →
        ∃ h c : ℝ, 0 < h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧ 0 ≤ c ∧ c ≤ 1 ∧
          (∀ d m : ℕ, (m : ℝ) ≤ (1 - β) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M
theorem tableC_five_over_thirty_six : Covered (7 / 3) (1 / 3) 0 (5 / 36) := by
  sorry

theorem weighted_tableC
    {α : Type} [DecidableEq α] (I : Finset α) (D : Finset (Finset α))
    (K : Finset α → α → Finset (Finset α))
    (hD : ∀ X ∈ D, X ⊆ I) (hMeet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (hK : ∀ A k y, y ∈ K A k ↔ y ⊆ (I \ A).erase k ∧ ∃ X ∈ D, k ∉ X ∧ A ∪ y ⊆ X)
    (A R : Finset α) (i j : α) (E : Finset (Finset α)) (W : Finset α → ℝ)
    (S : ℝ → ℝ) (u v : ℝ)
    (hAI : A ⊆ I) (hR : R = (I \ A).erase i)
    (hi : i ∈ I \ A ∧ 3 * (K A i).card < 2 ^ ((I \ A).erase i).card ∧
        ∀ x ∈ I \ A, (K A i).card ≤ (K A x).card)
    (hNext : R.Nonempty → j ∈ R ∧
      (j ∈ I \ insert i A ∧ 3 * (K (insert i A) j).card < 2 ^ ((I \ insert i A).erase j).card ∧
        ∀ x ∈ I \ insert i A, (K (insert i A) j).card ≤ (K (insert i A) x).card))
    (hE : ∀ Y, Y ∈ E ↔ Y ⊆ R ∧ A ∪ Y ∈ D)
    (hp : ∀ X ∈ E, 0 < W X) (hw : ∀ X ∈ E, W X ≤ 1)
    (hd : ∀ X ∈ E, ∀ Y ∈ E, Y ⊆ X → W X ≤ W Y)
    (hs : ∀ a : ℝ, S a = (∑ X ∈ E, W X * (2 * (X.card : ℝ) - (R.card : ℝ) + a)) / (2 : ℝ) ^ R.card)
    (hu : u = ((K A i).card : ℝ) / (2 : ℝ) ^ R.card)
    (hv : v = ((K (insert i A) j).card : ℝ) / (2 : ℝ) ^ (R.erase j).card) :
    S (7 / 3) ≤ 5 / 36 := by
  sorry

theorem tableC_aggregation :
    let P := fun (x y z : ℚ) =>
      (67/2000/2 + x/4 + y/8 + z/16 + (4/3 + 1)/48) / (4/3)
    P (7/1000) (67/2000) (5/36) = 3839/64000 ∧
    P (1/100) (67/2000) (63/500) = 11509/192000 ∧
    P (1/100) (11/400) (5/36) = 3839/64000 ∧
    (5759/96000 : ℚ) - 3839/64000 = 1/192000 := by
  sorry
end Frankl.Literature.LongAudit
