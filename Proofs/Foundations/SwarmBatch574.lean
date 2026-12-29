import SwarmBatch573
open Finset
namespace Frankl
variable {α : Type} [DecidableEq α]
namespace D05
theorem complementary_overlap_dichotomy_at_maximal_p_full_trace (F : Finset (Finset α)) (T W X A B0 : Finset α) (p : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hT : T ∈ F) (hTcard : T.card = 3) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (hW : W ∈ F) (hWtrace : W ∩ T = T) (hX : X ∈ F) (hXtrace : X ∩ T = T) (hXW : X ⊂ W) (hpX : p ∈ X) (hpW : p ∈ W) (hXmax : ∀ Y ∈ F, Y ∩ T = T → X ⊂ Y → Y ⊂ W → p ∉ Y) (hA : A ∈ F) (hAtrace : (A ∩ T).card = 2) (hB0 : B0 ∈ F) (hB0trace : B0 ∩ T = T \ (A ∩ T)) (hB0X : A ∪ B0 = X) : (∀ B ∈ F, B ∩ T = T \ (A ∩ T) → A ∪ B = X → Disjoint (B \ T) (A \ T)) ∨ (∃ D ∈ F, D ∩ T = T ∧ T ⊂ D ∧ D ⊂ A ∪ T) ∨ (∃ Q ∈ F, A ⊂ Q ∧ (Q ∩ T).card = 2) := by
    rcases Finset.card_eq_two.mp hAtrace with ⟨a, b, hab, hP⟩
    have haP : a ∈ A ∩ T := by
      rw [hP]
      simp
    have hbP : b ∈ A ∩ T := by
      rw [hP]
      simp
    have haT : a ∈ T := (Finset.mem_inter.mp haP).2
    have hbT : b ∈ T := (Finset.mem_inter.mp hbP).2
    have hsupp : 2 ≤ (Frankl.Trace.traceSupport F T {a, b}).card :=
      Frankl.Native.every_pair_has_two_exteriors F T hc hbad hmin hT hTcard hno a b haT hbT hab
    by_cases hD : ∃ D ∈ F, D ∩ T = T ∧ T ⊂ D ∧ D ⊂ A ∪ T
    · exact Or.inr (Or.inl hD)
    by_cases hQ : ∃ Q ∈ F, A ⊂ Q ∧ (Q ∩ T).card = 2
    · exact Or.inr (Or.inr hQ)
    exfalso
    have hsub : Frankl.Trace.traceSupport F T {a, b} ⊆ {A \ T} := by
      intro U hU
      rw [Frankl.Trace.traceSupport] at hU
      rcases Finset.mem_image.mp hU with ⟨C, hCmem, hCout⟩
      rw [← hCout]
      simp only [Finset.mem_singleton]
      rcases Finset.mem_filter.mp hCmem with ⟨hCF, hCtrace⟩
      have hCsubA : C ⊆ A := by
        by_contra hnot
        have hACF : A ∪ C ∈ F := hc A hA C hCF
        have hACtrace : (A ∪ C) ∩ T = {a, b} := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_inter.mp hx with ⟨hxU, hxT⟩
            rcases Finset.mem_union.mp hxU with hxA | hxC
            · have hxI : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
              rw [hP] at hxI
              exact hxI
            · have hxI : x ∈ C ∩ T := Finset.mem_inter.mpr ⟨hxC, hxT⟩
              rw [hCtrace] at hxI
              exact hxI
          · intro hx
            have hxT : x ∈ T := by
              have hxI : x ∈ A ∩ T := by
                rw [hP]
                exact hx
              exact (Finset.mem_inter.mp hxI).2
            have hxUnion : x ∈ A ∪ C := by
              have hxI : x ∈ A ∩ T := by
                rw [hP]
                exact hx
              exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hxI).1)
            exact Finset.mem_inter.mpr ⟨hxUnion, hxT⟩
        have hAsub : A ⊂ A ∪ C := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_union_left, ?_⟩
          intro heq
          apply hnot
          intro x hx
          have hxUnion : x ∈ A ∪ C := Finset.mem_union.mpr (Or.inr hx)
          rw [← heq] at hxUnion
          exact hxUnion
        have hQcard : ((A ∪ C) ∩ T).card = 2 := by
          rw [hACtrace]
          simp [hab]
        exact hQ ⟨A ∪ C, hACF, hAsub, hQcard⟩
      by_cases hCempty : C \ T = ∅
      · have hCTsub : C ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hCempty
        have hCeq : C = {a, b} := by
          apply Finset.Subset.antisymm
          · intro x hx
            have hxI : x ∈ C ∩ T := Finset.mem_inter.mpr ⟨hx, hCTsub hx⟩
            rw [hCtrace] at hxI
            exact hxI
          · intro x hx
            have hxI : x ∈ C ∩ T := by
              rw [hCtrace]
              exact hx
            exact (Finset.mem_inter.mp hxI).1
        rcases Frankl.incidence_minimizer_no_exterior_pair_trace_split F hc hbad hmin T hT hTcard hno a b hab C hCF hCtrace with ⟨A1, hA1F, B1, hB1F, hA1trace, hB1trace, hA1B1⟩
        have hA1sub : A1 ⊆ {a} := by
          intro x hx
          have hxUnion : x ∈ A1 ∪ B1 := Finset.mem_union.mpr (Or.inl hx)
          rw [hA1B1, hCeq] at hxUnion
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxUnion
          rcases hxUnion with hxa | hxb
          · rw [hxa]
            simp
          · exfalso
            rw [hxb] at hx
            have hbI : b ∈ A1 ∩ T := Finset.mem_inter.mpr ⟨hx, hbT⟩
            rw [hA1trace] at hbI
            simp only [Finset.mem_singleton] at hbI
            exact hab hbI.symm
        have haA1 : a ∈ A1 := by
          have haI : a ∈ A1 ∩ T := by
            rw [hA1trace]
            simp
          exact (Finset.mem_inter.mp haI).1
        have hA1eq : A1 = {a} := by
          apply Finset.Subset.antisymm hA1sub
          intro x hx
          simp only [Finset.mem_singleton] at hx
          rw [hx]
          exact haA1
        have hsingF : ({a} : Finset α) ∈ F := by
          rw [← hA1eq]
          exact hA1F
        have habund : Abundant F a := singleton_abundant F hc a hsingF
        exfalso
        exact hbad ⟨a, habund⟩
      · have hCTF : C ∪ T ∈ F := hc C hCF T hT
        have hCTtrace : (C ∪ T) ∩ T = T := by
          apply Finset.Subset.antisymm
          · exact Finset.inter_subset_right
          · intro x hx
            exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hx), hx⟩
        have hTstrict : T ⊂ C ∪ T := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_union_right, ?_⟩
          intro heq
          apply hCempty
          apply Finset.sdiff_eq_empty_iff_subset.mpr
          intro x hx
          have hxUnion : x ∈ C ∪ T := Finset.mem_union.mpr (Or.inl hx)
          rw [← heq] at hxUnion
          exact hxUnion
        have hCTsubAT : C ∪ T ⊆ A ∪ T := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxC | hxT
          · exact Finset.mem_union.mpr (Or.inl (hCsubA hxC))
          · exact Finset.mem_union.mpr (Or.inr hxT)
        by_cases hEq : C ∪ T = A ∪ T
        · apply Finset.Subset.antisymm
          · intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxC, hxT⟩
            exact Finset.mem_sdiff.mpr ⟨hCsubA hxC, hxT⟩
          · intro x hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxT⟩
            have hxUnion : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hxA)
            rw [← hEq] at hxUnion
            rcases Finset.mem_union.mp hxUnion with hxC | hxT'
            · exact Finset.mem_sdiff.mpr ⟨hxC, hxT⟩
            · exact False.elim (hxT hxT')
        · exfalso
          have hstrict : C ∪ T ⊂ A ∪ T := by
            rw [Finset.ssubset_iff_subset_ne]
            exact ⟨hCTsubAT, hEq⟩
          exact hD ⟨C ∪ T, hCTF, hCTtrace, hTstrict, hstrict⟩
    have hle := Finset.card_le_card hsub
    have hle1 : (Frankl.Trace.traceSupport F T {a, b}).card ≤ 1 := by
      simpa using hle
    omega
end D05
end Frankl


#print axioms Frankl.D05.complementary_overlap_dichotomy_at_maximal_p_full_trace
#check Frankl.D05.complementary_overlap_dichotomy_at_maximal_p_full_trace
