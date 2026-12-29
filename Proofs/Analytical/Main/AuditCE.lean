import V3Frozen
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
def Tail (a l r M : ℝ) : Prop := ∀ u : ℝ, l < u → u ≤ r → ∃ h c : ℝ, u ≤ h ∧ h ≤ 1 / 3 ∧ 0 ≤ c ∧ c ≤ 1 ∧
        (∀ d m : ℕ, (m : ℝ) ≤ (1 - u) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M
theorem C : Covered (7 / 3) (1 / 3) 0 (139 / 1000) := by
  exact (long_analytic_table_c_full_cap_and_covered F B (fun _ _ => rfl) (fun _ _ => rfl)).2
theorem E : Covered (7 / 3) (3 / 10) 0 (63 / 500) := by
  exact (long_analytical_six_table_coverage_from_residual_ranges F B (fun _ _ => rfl)
    (fun _ _ => rfl) Cap Covered (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    Tail (fun _ _ _ _ => Iff.rfl)).1
end Frankl.Literature.LongAudit


#print axioms Frankl.Literature.LongAudit.C
#check Frankl.Literature.LongAudit.C

#print axioms Frankl.Literature.LongAudit.E
#check Frankl.Literature.LongAudit.E

