import SwarmBatch574
open Finset
namespace Frankl
variable {α : Type} [DecidableEq α]
namespace D05
theorem maximal_p_full_trace_unique_disjoint_preimage_dichotomy (F : Finset (Finset α)) (T W X A B0 : Finset α) (p : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hT : T ∈ F) (hTcard : T.card = 3) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (hW : W ∈ F) (hWtrace : W ∩ T = T) (hX : X ∈ F) (hXtrace : X ∩ T = T) (hXW : X ⊂ W) (hpX : p ∈ X) (hpW : p ∈ W) (hXmax : ∀ Y ∈ F, Y ∩ T = T → X ⊂ Y → Y ⊂ W → p ∉ Y) (hA : A ∈ F) (hAtrace : (A ∩ T).card = 2) (hB0 : B0 ∈ F) (hB0trace : B0 ∩ T = T \ (A ∩ T)) (hB0X : A ∪ B0 = X) : ((X \ A) ∈ F ∧ B0 = X \ A ∧ (∀ B ∈ F, B ∩ T = T \ (A ∩ T) → A ∪ B = X → B = X \ A) ∧ Disjoint ((X \ A) \ T) (A \ T)) ∨ (∃ D ∈ F, D ∩ T = T ∧ T ⊂ D ∧ D ⊂ A ∪ T) ∨ (∃ Q ∈ F, A ⊂ Q ∧ (Q ∩ T).card = 2) := by
    rcases Frankl.D05.complementary_overlap_dichotomy_at_maximal_p_full_trace F T W X A B0 p hc hbad hmin hT hTcard hno hW hWtrace hX hXtrace hXW hpX hpW hXmax hA hAtrace hB0 hB0trace hB0X with hdisj | hD | hQ
    · have hBeq : ∀ B ∈ F, B ∩ T = T \ (A ∩ T) → A ∪ B = X → B = X \ A := by
        intro B hBF hBtrace hABX
        apply Finset.Subset.antisymm
        · intro y hyB
          rw [Finset.mem_sdiff]
          refine ⟨?_, ?_⟩
          · rw [← hABX]
            exact Finset.mem_union.mpr (Or.inr hyB)
          · intro hyA
            have hdisjB : Disjoint (B \ T) (A \ T) := hdisj B hBF hBtrace hABX
            by_cases hyT : y ∈ T
            · have hyBI : y ∈ B ∩ T := Finset.mem_inter.mpr ⟨hyB, hyT⟩
              rw [hBtrace] at hyBI
              have hyNot : y ∉ A ∩ T := (Finset.mem_sdiff.mp hyBI).2
              exact hyNot (Finset.mem_inter.mpr ⟨hyA, hyT⟩)
            · have hyBdiff : y ∈ B \ T := Finset.mem_sdiff.mpr ⟨hyB, hyT⟩
              have hyAdiff : y ∈ A \ T := Finset.mem_sdiff.mpr ⟨hyA, hyT⟩
              exact (Finset.disjoint_left.mp hdisjB) hyBdiff hyAdiff
        · intro y hy
          rw [Finset.mem_sdiff] at hy
          rcases hy with ⟨hyX, hyNotA⟩
          rw [← hABX] at hyX
          rcases Finset.mem_union.mp hyX with hyA | hyB
          · exact False.elim (hyNotA hyA)
          · exact hyB
      have hB0eq : B0 = X \ A := hBeq B0 hB0 hB0trace hB0X
      have hXAsub : X \ A ∈ F := by
        rw [← hB0eq]
        exact hB0
      have hdisjXA : Disjoint ((X \ A) \ T) (A \ T) := by
        rw [← hB0eq]
        exact hdisj B0 hB0 hB0trace hB0X
      exact Or.inl ⟨hXAsub, hB0eq, hBeq, hdisjXA⟩
    · exact Or.inr (Or.inl hD)
    · exact Or.inr (Or.inr hQ)
end D05
end Frankl


#print axioms Frankl.D05.maximal_p_full_trace_unique_disjoint_preimage_dichotomy
#check Frankl.D05.maximal_p_full_trace_unique_disjoint_preimage_dichotomy
