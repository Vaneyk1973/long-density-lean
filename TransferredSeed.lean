import Definitions
import AstraSeed
open Finset
namespace Frankl
variable {α : Type} [DecidableEq α]

namespace Transferred
theorem q_residual_collision_yields_strict_boundary_extension (H : Finset (Finset α)) (Q D : Finset α) (b x : α) (hQ : Q ⊆ D ∪ {b}) (hc : UC H) (hcoll : ∃ A ∈ H, ∃ B ∈ H, x ∈ A ∧ x ∈ B ∧ A ≠ B ∧ A \ Q = B \ Q) : ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b} := by
    rcases hcoll with ⟨A, hA, B, hB, hxA, hxB, hABne, hres⟩
    have hunion : A ∪ B ∈ H := hc A hA B hB
    have hBdiffA : B \ A ⊆ Q := by
      intro y hy
      have hyB : y ∈ B := (Finset.mem_sdiff.mp hy).1
      have hyAnot : y ∉ A := (Finset.mem_sdiff.mp hy).2
      by_contra hyQ
      have hyBQ : y ∈ B \ Q := Finset.mem_sdiff.mpr ⟨hyB, hyQ⟩
      have hyAQ : y ∈ A \ Q := by
        rw [hres]
        exact hyBQ
      exact hyAnot (Finset.mem_sdiff.mp hyAQ).1
    have hAdiffB : A \ B ⊆ Q := by
      intro y hy
      have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
      have hyBnot : y ∉ B := (Finset.mem_sdiff.mp hy).2
      by_contra hyQ
      have hyAQ : y ∈ A \ Q := Finset.mem_sdiff.mpr ⟨hyA, hyQ⟩
      have hyBQ : y ∈ B \ Q := by
        rw [← hres]
        exact hyAQ
      exact hyBnot (Finset.mem_sdiff.mp hyBQ).1
    have hBdiffAD : B \ A ⊆ D ∪ {b} := fun y hy => hQ (hBdiffA hy)
    have hAdiffBD : A \ B ⊆ D ∪ {b} := fun y hy => hQ (hAdiffB hy)
    by_cases hEq : A ∪ B = A
    · have hBA : B ⊆ A := by
        intro y hy
        have hyU : y ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hy)
        rw [hEq] at hyU
        exact hyU
      have hBneA : B ≠ A := fun h => hABne h.symm
      have hBssubA : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hBneA⟩
      refine ⟨B, hB, A, hA, hxB, hBssubA, ?_⟩
      exact hAdiffBD
    · have hAneU : A ≠ A ∪ B := fun h => hEq h.symm
      have hAssubU : A ⊂ A ∪ B := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hAneU⟩
      refine ⟨A, hA, A ∪ B, hunion, hxA, hAssubU, ?_⟩
      intro y hy
      rw [Finset.mem_sdiff] at hy
      rcases hy with ⟨hyU, hyAnot⟩
      rw [Finset.mem_union] at hyU
      rcases hyU with hyInA | hyInB
      · exact absurd hyInA hyAnot
      · exact hBdiffAD (Finset.mem_sdiff.mpr ⟨hyInB, hyAnot⟩)
end Transferred

namespace Transferred
theorem q_residual_injective_on_x_bfree_rows (H : Finset (Finset α)) (Q D : Finset α) (b x : α) (hc : UC H) (hQ : Q ⊆ D ∪ {b}) (hno : ¬ ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) : Set.InjOn (fun A : Finset α => A \ Q) ↑(H.filter fun A => b ∉ A ∧ x ∈ A) := by
    intro A hA B hB hres
    rw [Finset.mem_coe, Finset.mem_filter] at hA hB
    rcases hA with ⟨hAH, hbA, hxA⟩
    rcases hB with ⟨hBH, hbB, hxB⟩
    by_contra hne
    apply hno
    exact q_residual_collision_yields_strict_boundary_extension H Q D b x hQ hc ⟨A, hAH, B, hBH, hxA, hxB, hne, hres⟩
end Transferred

namespace Transferred
theorem translated_cube_row_collision_classification (H : Finset (Finset α)) (V D : Finset α) (b x : α) (A A' I J : Finset α) (f : Finset α → Finset α) (hc : UC H) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hI : I ⊆ V) (hJ : J ⊆ V) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hA' : A' ∈ H) (hbA' : b ∉ A') (hxA' : x ∈ A') (hcoll : A ∪ f I = A' ∪ f J) : I = J ∧ (A = A' ∨ (∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) ∨ (∃ y ∈ f I, y ∉ D ∪ {b} ∧ ((y ∈ A ∧ y ∉ A') ∨ (y ∈ A' ∧ y ∉ A)))) := by
    have hAnon : ¬ (A ∩ V).Nonempty := by
      intro h
      exact hbA ((hcover A hA).mpr h)
    have hAV : A ∩ V = ∅ := by
      ext y
      constructor
      · intro hy
        exact False.elim (hAnon ⟨y, hy⟩)
      · intro hy
        have hfalse : False := by simpa using hy
        exact False.elim hfalse
    have hA'non : ¬ (A' ∩ V).Nonempty := by
      intro h
      exact hbA' ((hcover A' hA').mpr h)
    have hA'V : A' ∩ V = ∅ := by
      ext y
      constructor
      · intro hy
        exact False.elim (hA'non ⟨y, hy⟩)
      · intro hy
        have hfalse : False := by simpa using hy
        exact False.elim hfalse
    have hleft : (A ∪ f I) ∩ V = I := by
      rw [Finset.union_inter_distrib_right, hAV, Finset.empty_union, (hcube I hI).2.1]
    have hright : (A' ∪ f J) ∩ V = J := by
      rw [Finset.union_inter_distrib_right, hA'V, Finset.empty_union, (hcube J hJ).2.1]
    have hIJ : I = J := by
      calc
        I = (A ∪ f I) ∩ V := hleft.symm
        _ = (A' ∪ f J) ∩ V := by rw [hcoll]
        _ = J := hright
    refine ⟨hIJ, ?_⟩
    by_cases hAA' : A = A'
    · exact Or.inl hAA'
    · right
      have hcollI := hcoll
      rw [← hIJ] at hcollI
      by_cases hout : ∃ y ∈ f I, y ∉ D ∪ {b} ∧ ((y ∈ A ∧ y ∉ A') ∨ (y ∈ A' ∧ y ∉ A))
      · exact Or.inr hout
      · left
        have hboundary : ∀ y, ((y ∈ A ∧ y ∉ A') ∨ (y ∈ A' ∧ y ∉ A)) → y ∈ D ∪ {b} := by
          intro y hy
          by_contra hyD
          have hyK : y ∈ f I := by
            rcases hy with ⟨hyA, hyA'⟩ | ⟨hyA', hyA⟩
            · have hyU : y ∈ A ∪ f I := Finset.mem_union.mpr (Or.inl hyA)
              rw [hcollI] at hyU
              rcases Finset.mem_union.mp hyU with hyInA' | hyInK
              · exact absurd hyInA' hyA'
              · exact hyInK
            · have hyU : y ∈ A' ∪ f I := Finset.mem_union.mpr (Or.inl hyA')
              rw [← hcollI] at hyU
              rcases Finset.mem_union.mp hyU with hyInA | hyInK
              · exact absurd hyInA hyA
              · exact hyInK
          exact hout ⟨y, hyK, hyD, hy⟩
        by_cases hsub : A ⊆ A'
        · refine ⟨A, hA, A', hA', hxA, ?_, ?_⟩
          · exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hAA'⟩
          · intro y hy
            rw [Finset.mem_sdiff] at hy
            exact hboundary y (Or.inr ⟨hy.1, hy.2⟩)
        · have hex : ∃ z, z ∈ A ∧ z ∉ A' := by
            by_contra h
            apply hsub
            intro z hzA
            by_contra hzA'
            exact h ⟨z, hzA, hzA'⟩
          rcases hex with ⟨z, hzA, hzA'⟩
          have hU : A ∪ A' ∈ H := hc A hA A' hA'
          refine ⟨A', hA', A ∪ A', hU, hxA', ?_, ?_⟩
          · apply Finset.ssubset_iff_subset_ne.mpr
            constructor
            · intro y hy
              exact Finset.mem_union.mpr (Or.inr hy)
            · intro hEq
              have hzU : z ∈ A ∪ A' := Finset.mem_union.mpr (Or.inl hzA)
              rw [← hEq] at hzU
              exact hzA' hzU
          · intro y hy
            rw [Finset.mem_sdiff] at hy
            rcases hy with ⟨hyUnion, hyNotA'⟩
            rcases Finset.mem_union.mp hyUnion with hyInA | hyInA'
            · exact hboundary y (Or.inl ⟨hyInA, hyNotA'⟩)
            · exact absurd hyInA' hyNotA'
end Transferred

namespace Transferred
theorem translated_boundary_cube_union_injective_on_x_b_free_rows (H R : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (hc : UC H) (hcover : ∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hR : R ⊆ H.filter fun A => b ∉ A ∧ x ∈ A) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) (hfD : ∀ K ⊆ V, f K ⊆ D ∪ {b}) : Set.InjOn (fun p : Finset α × Finset α => p.1 ∪ f p.2) {p : Finset α × Finset α | p.1 ∈ R ∧ p.2 ⊆ V ∧ p.2.Nonempty} := by
    intro p hp q hq hEq
    rcases p with ⟨A, I⟩
    rcases q with ⟨A', J⟩
    change A ∪ f I = A' ∪ f J at hEq
    rcases hp with ⟨hpR, hIV, hIne⟩
    rcases hq with ⟨hqR, hJV, hJne⟩
    have hAinfo := Finset.mem_filter.mp (hR hpR)
    obtain ⟨hA, hbAand⟩ := hAinfo
    obtain ⟨hbA, hxA⟩ := hbAand
    have hA'info := Finset.mem_filter.mp (hR hqR)
    obtain ⟨hA', hbA'and⟩ := hA'info
    obtain ⟨hbA', hxA'⟩ := hbA'and
    have hclass := translated_cube_row_collision_classification H V D b x A A' I J f hc hcover hcube hIV hJV hA hbA hxA hA' hbA' hxA' hEq
    rcases hclass with ⟨hIJ, hcases⟩
    rcases hcases with hAA' | hstrict | hext
    · exact Prod.ext hAA' hIJ
    · exact False.elim (hno hstrict)
    · rcases hext with ⟨y, hyf, hyout, hdiff⟩
      exact False.elim (hyout (hfD I hIV hyf))
end Transferred

namespace Transferred
theorem translated_boundary_cube_union_injective_inside_v_augmented_boundary (H R : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (hc : UC H) (hcover : ∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hR : R ⊆ H.filter fun A => b ∉ A ∧ x ∈ A) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) (hfDV : ∀ K ⊆ V, f K ⊆ D ∪ {b} ∪ V) : Set.InjOn (fun p : Finset α × Finset α => p.1 ∪ f p.2) {p : Finset α × Finset α | p.1 ∈ R ∧ p.2 ⊆ V ∧ p.2.Nonempty} := by
    intro p hp q hq hEq
    rcases p with ⟨A, I⟩
    rcases q with ⟨A', J⟩
    change A ∪ f I = A' ∪ f J at hEq
    rcases hp with ⟨hpR, hIV, hIne⟩
    rcases hq with ⟨hqR, hJV, hJne⟩
    have hAinfo := Finset.mem_filter.mp (hR hpR)
    obtain ⟨hA, hbAand⟩ := hAinfo
    obtain ⟨hbA, hxA⟩ := hbAand
    have hA'info := Finset.mem_filter.mp (hR hqR)
    obtain ⟨hA', hbA'and⟩ := hA'info
    obtain ⟨hbA', hxA'⟩ := hbA'and
    have hclass := translated_cube_row_collision_classification H V D b x A A' I J f hc hcover hcube hIV hJV hA hbA hxA hA' hbA' hxA' hEq
    rcases hclass with ⟨hIJ, hcases⟩
    rcases hcases with hAA' | hstrict | hext
    · exact Prod.ext hAA' hIJ
    · exact False.elim (hno hstrict)
    · rcases hext with ⟨y, hyfI, hyout, hdiff⟩
      have hyUnion : y ∈ D ∪ {b} ∪ V := hfDV I hIV hyfI
      have hyV : y ∈ V := by
        rcases Finset.mem_union.mp hyUnion with hD | hV
        · exact False.elim (hyout hD)
        · exact hV
      rcases hdiff with ⟨hyA, hyA'not⟩ | ⟨hyA', hyAnot⟩
      · have hyInter : y ∈ A ∩ V := Finset.mem_inter.mpr ⟨hyA, hyV⟩
        have hnon : (A ∩ V).Nonempty := ⟨y, hyInter⟩
        exact False.elim (hbA ((hcover A hA).mpr hnon))
      · have hyInter : y ∈ A' ∩ V := Finset.mem_inter.mpr ⟨hyA', hyV⟩
        have hnon : (A' ∩ V).Nonempty := ⟨y, hyInter⟩
        exact False.elim (hbA' ((hcover A' hA').mpr hnon))
end Transferred

namespace Transferred
theorem full_cube_residual_injective_on_x_bfree_rows (H : Finset (Finset α)) (V D Q : Finset α) (b x : α) (f : Finset α → Finset α) (hc : UC H) (hV : V.Nonempty) (hcover : ∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) (hfDV : ∀ K ⊆ V, f K ⊆ D ∪ {b} ∪ V) (hQ : Q = f V) : Set.InjOn (fun A : Finset α => A \ Q) ↑(H.filter fun A => b ∉ A ∧ x ∈ A) ∧ ∀ I ⊆ V, f I ⊆ Q := by
    constructor
    · intro A hA A' hA' hres
      change A ∈ H.filter (fun A => b ∉ A ∧ x ∈ A) at hA
      change A' ∈ H.filter (fun A => b ∉ A ∧ x ∈ A) at hA'
      change A \ Q = A' \ Q at hres
      have hunionQ : A ∪ Q = A' ∪ Q := by
        ext y
        constructor
        · intro hy
          rcases Finset.mem_union.mp hy with hyA | hyQ
          · by_cases hyQ : y ∈ Q
            · exact Finset.mem_union.mpr (Or.inr hyQ)
            · have hy1 : y ∈ A \ Q := Finset.mem_sdiff.mpr ⟨hyA, hyQ⟩
              rw [hres] at hy1
              exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hy1).1)
          · exact Finset.mem_union.mpr (Or.inr hyQ)
        · intro hy
          rcases Finset.mem_union.mp hy with hyA' | hyQ
          · by_cases hyQ : y ∈ Q
            · exact Finset.mem_union.mpr (Or.inr hyQ)
            · have hy1 : y ∈ A' \ Q := Finset.mem_sdiff.mpr ⟨hyA', hyQ⟩
              rw [← hres] at hy1
              exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hy1).1)
          · exact Finset.mem_union.mpr (Or.inr hyQ)
      have hunion : A ∪ f V = A' ∪ f V := by
        rw [← hQ]
        exact hunionQ
      have hinj := translated_boundary_cube_union_injective_inside_v_augmented_boundary H (H.filter fun A => b ∉ A ∧ x ∈ A) V D b x f hc hcover hcube (by intro C hC; exact hC) hno hfDV
      have hp : (A, V) ∈ {p : Finset α × Finset α | p.1 ∈ H.filter (fun A => b ∉ A ∧ x ∈ A) ∧ p.2 ⊆ V ∧ p.2.Nonempty} := by
        exact ⟨hA, ⟨(by intro y hy; exact hy), hV⟩⟩
      have hq : (A', V) ∈ {p : Finset α × Finset α | p.1 ∈ H.filter (fun A => b ∉ A ∧ x ∈ A) ∧ p.2 ⊆ V ∧ p.2.Nonempty} := by
        exact ⟨hA', ⟨(by intro y hy; exact hy), hV⟩⟩
      have hpair := hinj hp hq hunion
      exact congrArg Prod.fst hpair
    · intro I hI
      have hIV : I ∪ V = V := by
        ext y
        constructor
        · intro hy
          rcases Finset.mem_union.mp hy with hyI | hyV
          · exact hI hyI
          · exact hyV
        · intro hyV
          exact Finset.mem_union.mpr (Or.inr hyV)
      have hEq := hadd I hI V (by intro y hy; exact hy)
      rw [hIV] at hEq
      have hsub : f I ⊆ f I ∪ f V := Finset.subset_union_left
      rw [← hEq] at hsub
      rw [hQ]
      exact hsub
end Transferred

namespace Transferred
theorem translated_cube_union_injective_of_exterior_avoids_rows (H R : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (hc : UC H) (hcover : ∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hR : R ⊆ H.filter fun A => b ∉ A ∧ x ∈ A) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) (havoid : ∀ I ⊆ V, ∀ y ∈ f I, y ∉ D ∪ {b} ∪ V → ∀ A ∈ R, y ∉ A) : Set.InjOn (fun p : Finset α × Finset α => p.1 ∪ f p.2) {p : Finset α × Finset α | p.1 ∈ R ∧ p.2 ⊆ V ∧ p.2.Nonempty} := by
    intro p hp q hq hpq
    rcases p with ⟨A, I⟩
    rcases q with ⟨A', J⟩
    change A ∪ f I = A' ∪ f J at hpq
    change A ∈ R ∧ I ⊆ V ∧ I.Nonempty at hp
    change A' ∈ R ∧ J ⊆ V ∧ J.Nonempty at hq
    rcases hp with ⟨hAR, hIV, hIne⟩
    rcases hq with ⟨hA'R, hJV, hJne⟩
    have hAfil : A ∈ H.filter (fun A => b ∉ A ∧ x ∈ A) := hR hAR
    have hA'fil : A' ∈ H.filter (fun A => b ∉ A ∧ x ∈ A) := hR hA'R
    rw [Finset.mem_filter] at hAfil hA'fil
    rcases hAfil with ⟨hAH, hbA, hxA⟩
    rcases hA'fil with ⟨hA'H, hbA', hxA'⟩
    have hclass := translated_cube_row_collision_classification H V D b x A A' I J f hc hcover hcube hIV hJV hAH hbA hxA hA'H hbA' hxA' hpq
    rcases hclass with ⟨hIJ, hAlt⟩
    have hAA' : A = A' := by
      rcases hAlt with hAeq | hrest
      · exact hAeq
      · rcases hrest with hExt | hSep
        · exact False.elim (hno hExt)
        · rcases hSep with ⟨y, hyfI, hyNotDB, hysym⟩
          have hyNotV : y ∉ V := by
            intro hyV
            rcases hysym with ⟨hyA, hyNotA'⟩ | ⟨hyA', hyNotA⟩
            · have hnon : (A ∩ V).Nonempty := ⟨y, Finset.mem_inter.mpr ⟨hyA, hyV⟩⟩
              have hbA2 : b ∈ A := (hcover A hAH).mpr hnon
              exact hbA hbA2
            · have hnon : (A' ∩ V).Nonempty := ⟨y, Finset.mem_inter.mpr ⟨hyA', hyV⟩⟩
              have hbA'2 : b ∈ A' := (hcover A' hA'H).mpr hnon
              exact hbA' hbA'2
          have hyExt : y ∉ D ∪ {b} ∪ V := by
            intro hy
            rcases Finset.mem_union.mp hy with hyDB | hyV
            · exact hyNotDB hyDB
            · exact hyNotV hyV
          have hAvoidA : y ∉ A := havoid I hIV y hyfI hyExt A hAR
          have hAvoidA' : y ∉ A' := havoid I hIV y hyfI hyExt A' hA'R
          rcases hysym with ⟨hyA, hyNotA'⟩ | ⟨hyA', hyNotA⟩
          · exact False.elim (hAvoidA hyA)
          · exact False.elim (hAvoidA' hyA')
    exact Prod.ext hAA' hIJ
end Transferred

namespace Transferred
theorem translated_cube_exterior_escape_under_no_boundary_extension (H : Finset (Finset α)) (V D K A : Finset α) (b x : α) (f : Finset α → Finset α) (hc : UC H) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hK : K ⊆ V) (hKA : K ⊆ A) (hKne : K.Nonempty) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) : ∃ z ∈ f K, z ∉ D ∪ {b} ∪ V ∧ z ∉ A := by
    by_contra h
    have hcover : ∀ z ∈ f K, z ∈ (D ∪ {b}) ∪ V ∨ z ∈ A := by
      intro z hz
      by_cases hzX : z ∈ (D ∪ {b}) ∪ V
      · exact Or.inl hzX
      · by_cases hzA : z ∈ A
        · exact Or.inr hzA
        · exact False.elim (h ⟨z, hz, hzX, hzA⟩)
    rcases hcube K hK with ⟨hfKH, hfKV, hbfK⟩
    have hbfKmem : b ∈ f K := hbfK.mpr hKne
    have hC'H : A ∪ f K ∈ H := hc A hA (f K) hfKH
    have hbUnion : b ∈ A ∪ f K := Finset.mem_union.mpr (Or.inr hbfKmem)
    have hsub : A ⊆ A ∪ f K := by
      intro z hz
      exact Finset.mem_union.mpr (Or.inl hz)
    have hne : A ≠ A ∪ f K := by
      intro hEq
      have hbA' : b ∈ A := by
        rw [hEq]
        exact hbUnion
      exact hbA hbA'
    have hss : A ⊂ A ∪ f K := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    have hdiff : (A ∪ f K) \ A ⊆ D ∪ {b} := by
      intro z hz
      rw [Finset.mem_sdiff] at hz
      rcases hz with ⟨hzUnion, hzNotA⟩
      rcases Finset.mem_union.mp hzUnion with hzA | hzK
      · exact False.elim (hzNotA hzA)
      · rcases hcover z hzK with hzX | hzA
        · rcases Finset.mem_union.mp hzX with hzDB | hzV
          · exact hzDB
          · have hzInter : z ∈ f K ∩ V := Finset.mem_inter.mpr ⟨hzK, hzV⟩
            have hzKmem : z ∈ K := by
              rw [hfKV] at hzInter
              exact hzInter
            exact False.elim (hzNotA (hKA hzKmem))
        · exact False.elim (hzNotA hzA)
    exact hno ⟨A, hA, A ∪ f K, hC'H, hxA, hss, hdiff⟩
end Transferred

namespace Transferred
theorem cube_exterior_point_of_maximal_free_row_enters_singleton_generator (H : Finset (Finset α)) (V : Finset α) (b x : α) (f : Finset α → Finset α) (hc : UC H) (hcover : ∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (A : Finset α) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hmax : ∀ A' ∈ H, b ∉ A' → x ∈ A' → A ⊆ A' → A' = A) (K : Finset α) (hK : K ⊆ V) (y : α) (hy : y ∈ f K) (hyA : y ∉ A) : f ∅ ⊆ A ∧ ∃ v ∈ K, y ∈ f {v} := by
    rcases hcube ∅ (Finset.empty_subset V) with ⟨hf0H, _, hbf0⟩
    have hbf0not : b ∉ f ∅ := by
      intro hb
      have hne : (∅ : Finset α).Nonempty := hbf0.mp hb
      rcases hne with ⟨z, hz⟩
      simpa using hz
    have hUnionH : A ∪ f ∅ ∈ H := hc A hA (f ∅) hf0H
    have hbUnion : b ∉ A ∪ f ∅ := by
      intro hb
      rcases Finset.mem_union.mp hb with hbA' | hbf
      · exact hbA hbA'
      · exact hbf0not hbf
    have hxUnion : x ∈ A ∪ f ∅ := Finset.mem_union.mpr (Or.inl hxA)
    have hsubA : A ⊆ A ∪ f ∅ := Finset.subset_union_left
    have hEq : A ∪ f ∅ = A := hmax (A ∪ f ∅) hUnionH hbUnion hxUnion hsubA
    have hf0sub : f ∅ ⊆ A := by
      intro z hz
      have hzU : z ∈ A ∪ f ∅ := Finset.mem_union.mpr (Or.inr hz)
      rw [hEq] at hzU
      exact hzU
    have hex : ∃ v ∈ K, y ∈ f {v} := by
      revert hK hy
      induction K using Finset.induction_on with
      | empty =>
          intro hK hy
          exact False.elim (hyA (hf0sub hy))
      | insert a S ha ih =>
          intro hsub hmem
          have hSV : S ⊆ V := by
            intro z hz
            exact hsub (Finset.mem_insert_of_mem hz)
          have haV : a ∈ V := hsub (Finset.mem_insert_self a S)
          have hsing : ({a} : Finset α) ⊆ V := by
            intro z hz
            rw [Finset.mem_singleton] at hz
            rw [hz]
            exact haV
          have hfIns : f (insert a S) = f {a} ∪ f S := by
            rw [← Finset.singleton_union]
            exact hadd {a} hsing S hSV
          rw [hfIns] at hmem
          rcases Finset.mem_union.mp hmem with hya | hyS
          · exact ⟨a, Finset.mem_insert_self a S, hya⟩
          · rcases ih hSV hyS with ⟨v, hvS, hyv⟩
            exact ⟨v, Finset.mem_insert_of_mem hvS, hyv⟩
    exact ⟨hf0sub, hex⟩
end Transferred

namespace Transferred
theorem maximal_free_row_exterior_escape_point_confined_to_b_rows (H : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (A : Finset α) (v : α) (hc : UC H) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hmax : ∀ A' ∈ H, b ∉ A' → x ∈ A' → A ⊆ A' → A' = A) (hvA : v ∈ A) (hvV : v ∈ V) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) : ∃ y ∈ f {v}, y ∉ D ∪ {b} ∪ V ∧ y ∉ A ∧ ∀ B ∈ H, b ∉ B → y ∉ B := by
    have hsingV : ({v} : Finset α) ⊆ V := by
      intro z hz
      rw [Finset.mem_singleton] at hz
      rw [hz]
      exact hvV
    have hsingA : ({v} : Finset α) ⊆ A := by
      intro z hz
      rw [Finset.mem_singleton] at hz
      rw [hz]
      exact hvA
    have hne : ({v} : Finset α).Nonempty := ⟨v, Finset.mem_singleton_self v⟩
    rcases translated_cube_exterior_escape_under_no_boundary_extension H V D {v} A b x f hc hcube hA hbA hxA hsingV hsingA hne hno with ⟨y, hyf, hyout, hyA⟩
    refine ⟨y, hyf, hyout, hyA, ?_⟩
    intro B hB hbB hyB
    have hUnionH : A ∪ B ∈ H := hc A hA B hB
    have hbUnion : b ∉ A ∪ B := by
      intro hb
      rcases Finset.mem_union.mp hb with hbA' | hbB'
      · exact hbA hbA'
      · exact hbB hbB'
    have hxUnion : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hxA)
    have hsub : A ⊆ A ∪ B := Finset.subset_union_left
    have heq : A ∪ B = A := hmax (A ∪ B) hUnionH hbUnion hxUnion hsub
    have hyUnion : y ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hyB)
    rw [heq] at hyUnion
    exact hyA hyUnion
end Transferred

namespace Transferred
theorem maximal_free_row_exterior_cube_point_dichotomy (H : Finset (Finset α)) (V K D : Finset α) (b x y : α) (f : Finset α → Finset α) (A : Finset α) (hc : UC H) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hmax : ∀ A' ∈ H, b ∉ A' → x ∈ A' → A ⊆ A' → A' = A) (hK : K ⊆ V) (hKne : K.Nonempty) (hy : y ∈ f K ∧ y ∉ (D ∪ {b} ∪ V)) : (∀ B ∈ H, b ∉ B → x ∈ B → y ∉ B) ∨ (∃ v ∈ K, y ∈ f {v} ∧ v ∉ A ∧ y ∈ A ∧ ∀ B ∈ H, b ∉ B → x ∈ B → y ∈ B → B ⊆ A) := by
    have hconf : ∀ B ∈ H, b ∉ B → x ∈ B → B ⊆ A := by
      intro B hBH hbB hxB
      have hUnionH : A ∪ B ∈ H := hc A hA B hBH
      have hbUnion : b ∉ A ∪ B := by
        intro hbmem
        rcases Finset.mem_union.mp hbmem with h | h
        · exact hbA h
        · exact hbB h
      have hxUnion : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hxA)
      have hsub : A ⊆ A ∪ B := Finset.subset_union_left
      have heq : A ∪ B = A := hmax (A ∪ B) hUnionH hbUnion hxUnion hsub
      intro z hzB
      have hzU : z ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hzB)
      rw [heq] at hzU
      exact hzU
    have hlocal_general : ∀ S : Finset α, S ⊆ V → S.Nonempty → y ∈ f S → ∃ v ∈ S, y ∈ f {v} := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro hsub hne hyS
          rcases hne with ⟨v, hv⟩
          simp at hv
      | insert a s ha ih =>
          intro hsub hne hyS
          have haV : a ∈ V := hsub (Finset.mem_insert_self a s)
          have hsV : s ⊆ V := by
            intro z hz
            exact hsub (Finset.mem_insert_of_mem hz)
          have hsingV : ({a} : Finset α) ⊆ V := by
            intro z hz
            rw [Finset.mem_singleton] at hz
            rw [hz]
            exact haV
          have hunion_eq : insert a s = ({a} : Finset α) ∪ s := by
            ext z
            simp
          rw [hunion_eq] at hyS
          rw [hadd ({a} : Finset α) hsingV s hsV] at hyS
          rcases Finset.mem_union.mp hyS with hya | hys
          · exact ⟨a, Finset.mem_insert_self a s, hya⟩
          · by_cases hsne : s.Nonempty
            · rcases ih hsV hsne hys with ⟨v, hvS, hyv⟩
              exact ⟨v, Finset.mem_insert_of_mem hvS, hyv⟩
            · have hse : s = ∅ := by
                apply Finset.ext
                intro z
                constructor
                · intro hz
                  exact False.elim (hsne ⟨z, hz⟩)
                · intro hz
                  simp at hz
              subst s
              have h0 : (∅ : Finset α) ⊆ V := by
                intro z hz
                simp at hz
              have hEq : f ({a} : Finset α) = f ∅ ∪ f {a} := by
                have h := hadd (∅ : Finset α) h0 ({a} : Finset α) hsingV
                rw [Finset.empty_union] at h
                exact h
              refine ⟨a, Finset.mem_insert_self a ∅, ?_⟩
              rw [hEq]
              exact Finset.mem_union.mpr (Or.inl hys)
    have hloc : ∃ v ∈ K, y ∈ f {v} := hlocal_general K hK hKne hy.1
    by_cases hExt : ∃ B ∈ H, b ∉ B ∧ x ∈ B ∧ y ∈ B
    · right
      rcases hExt with ⟨B, hBH, hbB, hxB, hyB⟩
      have hyA : y ∈ A := hconf B hBH hbB hxB hyB
      rcases hloc with ⟨v, hvK, hyv⟩
      have hvnotA : v ∉ A := by
        intro hvA
        have hmemInter : v ∈ A ∩ V := Finset.mem_inter.mpr ⟨hvA, hK hvK⟩
        have hnon : (A ∩ V).Nonempty := ⟨v, hmemInter⟩
        have hbInA : b ∈ A := (hcover A hA).mpr hnon
        exact hbA hbInA
      refine ⟨v, hvK, hyv, hvnotA, hyA, ?_⟩
      intro B' hB' hbB' hxB' hyB'
      exact hconf B' hB' hbB' hxB'
    · left
      intro B hBH hbB hxB hyB
      exact hExt ⟨B, hBH, hbB, hxB, hyB⟩
end Transferred

namespace Transferred
theorem maximal_bfree_row_contains_cube_empty_and_all_bfree_rows (H : Finset (Finset α)) (A : Finset α) (b x : α) (f : Finset α → Finset α) (V : Finset α) (hc : UC H) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hmax : ∀ A' ∈ H, b ∉ A' → x ∈ A' → A ⊆ A' → A' = A) : f ∅ ⊆ A ∧ ∀ B ∈ H, b ∉ B → B ⊆ A := by
    have h0sub : (∅ : Finset α) ⊆ V := Finset.empty_subset V
    have h0 := hcube ∅ h0sub
    have hf0H : f ∅ ∈ H := h0.1
    have hb0 : b ∉ f ∅ := by
      intro hb
      have hbne : (∅ : Finset α).Nonempty := (h0.2.2).mp hb
      rcases hbne with ⟨z, hz⟩
      simpa using hz
    have hUCH : A ∪ f ∅ ∈ H := hc A hA (f ∅) hf0H
    have hbU : b ∉ A ∪ f ∅ := by
      intro hbu
      rcases Finset.mem_union.mp hbu with h | h
      · exact hbA h
      · exact hb0 h
    have hxU : x ∈ A ∪ f ∅ := Finset.mem_union.mpr (Or.inl hxA)
    have hsubAU : A ⊆ A ∪ f ∅ := Finset.subset_union_left
    have heq : A ∪ f ∅ = A := hmax (A ∪ f ∅) hUCH hbU hxU hsubAU
    have hf0subA : f ∅ ⊆ A := by
      intro z hz
      have hzU : z ∈ A ∪ f ∅ := Finset.mem_union.mpr (Or.inr hz)
      rw [heq] at hzU
      exact hzU
    refine ⟨hf0subA, ?_⟩
    intro B hBH hbB
    have hUnionH : A ∪ B ∈ H := hc A hA B hBH
    have hbUnion : b ∉ A ∪ B := by
      intro hbu
      rcases Finset.mem_union.mp hbu with h | h
      · exact hbA h
      · exact hbB h
    have hxUnion : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hxA)
    have hsub : A ⊆ A ∪ B := Finset.subset_union_left
    have heqAB : A ∪ B = A := hmax (A ∪ B) hUnionH hbUnion hxUnion hsub
    intro z hzB
    have hzU : z ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hzB)
    rw [heqAB] at hzU
    exact hzU
end Transferred

namespace Transferred
theorem maximal_free_row_cube_exterior_singleton_dichotomy (H : Finset (Finset α)) (V D K A : Finset α) (b x y : α) (f : Finset α → Finset α) (hc : UC H) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hmax : ∀ A' ∈ H, b ∉ A' → x ∈ A' → A ⊆ A' → A' = A) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) (hK : K ⊆ V) (hKne : K.Nonempty) (hy : y ∈ f K ∧ y ∉ D ∪ {b} ∪ V) : (∀ B ∈ H, b ∉ B → y ∉ B) ∨ (∃ v ∈ K, v ∉ A ∧ y ∈ f {v} ∧ y ∈ A ∧ ∀ B ∈ H, b ∉ B → x ∈ B → y ∈ B → B ⊆ A) := by
    by_cases hyA : y ∈ A
    · have hd := maximal_free_row_exterior_cube_point_dichotomy H V K D b x y f A hc hcover hcube hadd hA hbA hxA hmax hK hKne hy
      rcases hd with hleft | hright
      · exact False.elim (hleft A hA hbA hxA hyA)
      · rcases hright with ⟨v, hvK, hyfv, hvA, hyA', hsub⟩
        exact Or.inr ⟨v, hvK, hvA, hyfv, hyA', hsub⟩
    · have hall := maximal_bfree_row_contains_cube_empty_and_all_bfree_rows H A b x f V hc hcube hA hbA hxA hmax
      have hdom : ∀ B ∈ H, b ∉ B → B ⊆ A := hall.2
      exact Or.inl (by
        intro B hBH hbB hyB
        exact hyA (hdom B hBH hbB hyB))
end Transferred

namespace Transferred
theorem residual_collision_forces_singleton_localization (H : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (A A' : Finset α) (hc : UC H) (hV : V.Nonempty) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hmax : ∀ B ∈ H, b ∉ B → x ∈ B → A ⊆ B → B = A) (hA' : A' ∈ H) (hbA' : b ∉ A') (hxA' : x ∈ A') (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) (hres : A \ f V = A' \ f V) : A = A' ∨ ∃ v ∈ V, ∃ y ∈ A, y ∉ A' ∧ y ∉ D ∪ {b} ∧ y ∈ f {v} := by
    by_cases hEq : A = A'
    · exact Or.inl hEq
    · right
      have hbase := maximal_bfree_row_contains_cube_empty_and_all_bfree_rows H A b x f V hc hcube hA hbA hxA hmax
      have hsub : A' ⊆ A := hbase.2 A' hA' hbA'
      have hex : ∃ y, y ∈ A ∧ y ∉ A' ∧ y ∉ D ∪ {b} := by
        by_contra h
        have hsubD : A \ A' ⊆ D ∪ {b} := by
          intro y hy
          rw [Finset.mem_sdiff] at hy
          by_contra hyNot
          exact h ⟨y, hy.1, hy.2, hyNot⟩
        have hlt : A' ⊂ A := lt_of_le_of_ne hsub (by
          intro h''
          exact hEq h''.symm)
        exact hno ⟨A', hA', A, hA, hxA', hlt, hsubD⟩
      rcases hex with ⟨y, hyA, hyA', hyNotDUnion⟩
      have hAnoV : ∀ z, z ∈ A → z ∉ V := by
        intro z hzA hzV
        have hne : (A ∩ V).Nonempty := ⟨z, Finset.mem_inter.mpr ⟨hzA, hzV⟩⟩
        exact hbA ((hcover A hA).mpr hne)
      have hyV : y ∉ V := hAnoV y hyA
      have hyQ : y ∈ f V := by
        by_contra hyQ
        have hyMem : y ∈ A \ f V := by
          rw [Finset.mem_sdiff]
          exact ⟨hyA, hyQ⟩
        rw [hres] at hyMem
        exact hyA' (Finset.mem_sdiff.mp hyMem).1
      have hyNotUnion : y ∉ D ∪ {b} ∪ V := by
        intro hyU
        rw [Finset.mem_union] at hyU
        rcases hyU with hDB | hV'
        · exact hyNotDUnion hDB
        · exact hyV hV'
      have hd := maximal_free_row_cube_exterior_singleton_dichotomy H V D V A b x y f hc hcover hcube hadd hA hbA hxA hmax hno (by
        intro z hz
        exact hz) hV ⟨hyQ, hyNotUnion⟩
      rcases hd with hleft | hright
      · exact False.elim (hleft A hA hbA hyA)
      · rcases hright with ⟨v, hvV, hvNotA, hyfv, hyA2, hsubAll⟩
        exact ⟨v, hvV, y, hyA, hyA', hyNotDUnion, hyfv⟩
end Transferred

namespace Transferred
theorem residual_collision_maximal_extension_unique (H : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (A A' : Finset α) (hc : UC H) (hV : V.Nonempty) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hmax : ∀ B ∈ H, b ∉ B → x ∈ B → A ⊆ B → B = A) (hA' : A' ∈ H) (hbA' : b ∉ A') (hxA' : x ∈ A') (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) (hres : A \ f V = A' \ f V) : ∀ B ∈ H, b ∉ B → x ∈ B → A' ⊆ B → (∀ B' ∈ H, b ∉ B' → x ∈ B' → B ⊆ B' → B' = B) → B = A := by
    intro B hB hbB hxB hA'B hBmax
    rcases residual_collision_forces_singleton_localization H V D b x f A A' hc hV hcover hcube hadd hA hbA hxA hmax hA' hbA' hxA' hno hres with hEq | hloc
    · have hAB : A ⊆ B := by
        rw [hEq]
        exact hA'B
      exact hmax B hB hbB hxB hAB
    · rcases hloc with ⟨v, hvV, y, hyA, hyA', hyNotD, hyfv⟩
      have hyV : y ∉ V := by
        intro hyv
        have hne : (A ∩ V).Nonempty := ⟨y, Finset.mem_inter.mpr ⟨hyA, hyv⟩⟩
        exact hbA ((hcover A hA).mpr hne)
      have hyOut : y ∉ D ∪ {b} ∪ V := by
        intro hyU
        rw [Finset.mem_union] at hyU
        rcases hyU with hDB | hV'
        · exact hyNotD hDB
        · exact hyV hV'
      have hsingV : ({v} : Finset α) ⊆ V := by
        intro z hz
        rw [Finset.mem_singleton] at hz
        rw [hz]
        exact hvV
      have hsingNe : ({v} : Finset α).Nonempty := by
        exact ⟨v, Finset.mem_singleton.mpr rfl⟩
      have hd := maximal_free_row_cube_exterior_singleton_dichotomy H V D {v} B b x y f hc hcover hcube hadd hB hbB hxB hBmax hno hsingV hsingNe ⟨hyfv, hyOut⟩
      rcases hd with havoid | hlocB
      · exact False.elim (havoid A hA hbA hyA)
      · rcases hlocB with ⟨v', hv'in, hv'B, hyfv', hyB, hconf⟩
        have hAB : A ⊆ B := hconf A hA hbA hxA hyA
        exact hmax B hB hbB hxB hAB
end Transferred

namespace Transferred
theorem residual_injective_on_maximal_bfree_x_rows (H : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (hc : UC H) (hV : V.Nonempty) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) : Set.InjOn (fun A : Finset α => A \ f V) ↑(H.filter (fun A => b ∉ A ∧ x ∈ A ∧ ∀ B ∈ H, b ∉ B → x ∈ B → A ⊆ B → B = A)) := by
    intro A hA A' hA' hres
    have hA_data := Finset.mem_filter.mp hA
    have hA'_data := Finset.mem_filter.mp hA'
    have hAH : A ∈ H := hA_data.1
    have hbA : b ∉ A := hA_data.2.1
    have hxA : x ∈ A := hA_data.2.2.1
    have hmaxA : ∀ B ∈ H, b ∉ B → x ∈ B → A ⊆ B → B = A := hA_data.2.2.2
    have hA'H : A' ∈ H := hA'_data.1
    have hbA' : b ∉ A' := hA'_data.2.1
    have hxA' : x ∈ A' := hA'_data.2.2.1
    have hmaxA' : ∀ B ∈ H, b ∉ B → x ∈ B → A' ⊆ B → B = A' := hA'_data.2.2.2
    have hsub : A' ⊆ A' := by
      intro z hz
      exact hz
    have hEq : A' = A := residual_collision_maximal_extension_unique H V D b x f A A' hc hV hcover hcube hadd hAH hbA hxA hmaxA hA'H hbA' hxA' hno hres A' hA'H hbA' hxA' hsub hmaxA'
    exact hEq.symm
end Transferred

namespace Transferred
theorem translated_cube_union_injective_on_maximal_bfree_x_rows (H : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (hc : UC H) (hV : V.Nonempty) (hcover : ∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) : Set.InjOn (fun p : Finset α × Finset α => p.1 ∪ f p.2) {p : Finset α × Finset α | p.1 ∈ H ∧ b ∉ p.1 ∧ x ∈ p.1 ∧ (∀ B ∈ H, b ∉ B → x ∈ B → p.1 ⊆ B → B = p.1) ∧ p.2 ⊆ V ∧ p.2.Nonempty} := by
    intro p hp q hq hEq
    rcases p with ⟨A, I⟩
    rcases q with ⟨A', J⟩
    dsimp only at hp hq hEq
    rcases hp with ⟨hAH, hbA, hxA, hmaxA, hIV, _⟩
    rcases hq with ⟨hA'H, hbA', hxA', hmaxA', hJV, _⟩
    have hcubeI := hcube I hIV
    have hcubeJ := hcube J hJV
    have hInterI : (A ∪ f I) ∩ V = I := by
      apply Finset.ext
      intro z
      constructor
      · intro hz
        have hzU : z ∈ A ∪ f I := (Finset.mem_inter.mp hz).1
        have hzV : z ∈ V := (Finset.mem_inter.mp hz).2
        rcases Finset.mem_union.mp hzU with hzA | hzFI
        · have hne : (A ∩ V).Nonempty := ⟨z, Finset.mem_inter.mpr ⟨hzA, hzV⟩⟩
          have hbAin : b ∈ A := (hcover A hAH).mpr hne
          exact False.elim (hbA hbAin)
        · have hzFV : z ∈ f I ∩ V := Finset.mem_inter.mpr ⟨hzFI, hzV⟩
          rw [hcubeI.2.1] at hzFV
          exact hzFV
      · intro hzI
        have hzV : z ∈ V := hIV hzI
        have hzFI : z ∈ f I := by
          have hzFV : z ∈ f I ∩ V := by
            rw [hcubeI.2.1]
            exact hzI
          exact (Finset.mem_inter.mp hzFV).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hzFI), hzV⟩
    have hInterJ : (A' ∪ f J) ∩ V = J := by
      apply Finset.ext
      intro z
      constructor
      · intro hz
        have hzU : z ∈ A' ∪ f J := (Finset.mem_inter.mp hz).1
        have hzV : z ∈ V := (Finset.mem_inter.mp hz).2
        rcases Finset.mem_union.mp hzU with hzA' | hzFJ
        · have hne : (A' ∩ V).Nonempty := ⟨z, Finset.mem_inter.mpr ⟨hzA', hzV⟩⟩
          have hbA'in : b ∈ A' := (hcover A' hA'H).mpr hne
          exact False.elim (hbA' hbA'in)
        · have hzFV : z ∈ f J ∩ V := Finset.mem_inter.mpr ⟨hzFJ, hzV⟩
          rw [hcubeJ.2.1] at hzFV
          exact hzFV
      · intro hzJ
        have hzV : z ∈ V := hJV hzJ
        have hzFJ : z ∈ f J := by
          have hzFV : z ∈ f J ∩ V := by
            rw [hcubeJ.2.1]
            exact hzJ
          exact (Finset.mem_inter.mp hzFV).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hzFJ), hzV⟩
    have hIeq : I = J := by
      calc
        I = (A ∪ f I) ∩ V := hInterI.symm
        _ = (A' ∪ f J) ∩ V := by rw [hEq]
        _ = J := hInterJ
    have hUnionA : A ∪ f I = A' ∪ f I := by
      rw [← hIeq] at hEq
      exact hEq
    have hIunionV : I ∪ V = V := by
      apply Finset.ext
      intro z
      constructor
      · intro hz
        rcases Finset.mem_union.mp hz with hzI | hzV
        · exact hIV hzI
        · exact hzV
      · intro hz
        exact Finset.mem_union.mpr (Or.inr hz)
    have hfVeq : f V = f I ∪ f V := by
      have h := hadd I hIV V (fun z hz => hz)
      rw [hIunionV] at h
      exact h
    have hfIsub : f I ⊆ f V := by
      intro z hz
      have hzU : z ∈ f I ∪ f V := Finset.mem_union.mpr (Or.inl hz)
      rw [← hfVeq] at hzU
      exact hzU
    have hres : A \ f V = A' \ f V := by
      apply Finset.ext
      intro z
      constructor
      · intro hz
        have hzA : z ∈ A := (Finset.mem_sdiff.mp hz).1
        have hzNot : z ∉ f V := (Finset.mem_sdiff.mp hz).2
        have hzU : z ∈ A ∪ f I := Finset.mem_union.mpr (Or.inl hzA)
        have hzU' : z ∈ A' ∪ f I := by
          rw [← hUnionA]
          exact hzU
        rcases Finset.mem_union.mp hzU' with hzA' | hzFI
        · exact Finset.mem_sdiff.mpr ⟨hzA', hzNot⟩
        · exact False.elim (hzNot (hfIsub hzFI))
      · intro hz
        have hzA' : z ∈ A' := (Finset.mem_sdiff.mp hz).1
        have hzNot : z ∉ f V := (Finset.mem_sdiff.mp hz).2
        have hzU' : z ∈ A' ∪ f I := Finset.mem_union.mpr (Or.inl hzA')
        have hzU : z ∈ A ∪ f I := by
          rw [hUnionA]
          exact hzU'
        rcases Finset.mem_union.mp hzU with hzA | hzFI
        · exact Finset.mem_sdiff.mpr ⟨hzA, hzNot⟩
        · exact False.elim (hzNot (hfIsub hzFI))
    have hAfilt : A ∈ H.filter (fun A => b ∉ A ∧ x ∈ A ∧ ∀ B ∈ H, b ∉ B → x ∈ B → A ⊆ B → B = A) :=
      Finset.mem_filter.mpr ⟨hAH, hbA, hxA, hmaxA⟩
    have hA'filt : A' ∈ H.filter (fun A => b ∉ A ∧ x ∈ A ∧ ∀ B ∈ H, b ∉ B → x ∈ B → A ⊆ B → B = A) :=
      Finset.mem_filter.mpr ⟨hA'H, hbA', hxA', hmaxA'⟩
    have hAeq : A = A' :=
      residual_injective_on_maximal_bfree_x_rows H V D b x f hc hV hcover hcube hadd hno hAfilt hA'filt hres
    cases hAeq
    cases hIeq
    rfl
end Transferred

namespace Transferred
theorem residual_collision_contained_in_cube_union_with_singleton_witness (H : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (A A' : Finset α) (hc : UC H) (hV : V.Nonempty) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hmax : ∀ B ∈ H, b ∉ B → x ∈ B → A ⊆ B → B = A) (hA' : A' ∈ H) (hbA' : b ∉ A') (hxA' : x ∈ A') (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) (hres : A \ f V = A' \ f V) (hne : A ≠ A') : ∃ v ∈ V, ∃ y ∈ A \ A', y ∉ D ∪ {b} ∧ y ∈ f {v} ∧ A' ⊂ A ∧ A \ A' ⊆ f V := by
    have hrow := maximal_bfree_row_contains_cube_empty_and_all_bfree_rows H A b x f V hc hcube hA hbA hxA hmax
    have hsub : A' ⊆ A := hrow.2 A' hA' hbA'
    have hssub : A' ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hne h.symm⟩
    have hdiff : A \ A' ⊆ f V := by
      intro y hy
      have hyA : y ∈ A := (Finset.mem_sdiff.mp hy).1
      have hyA' : y ∉ A' := (Finset.mem_sdiff.mp hy).2
      by_cases hyf : y ∈ f V
      · exact hyf
      · exfalso
        have hyResA : y ∈ A \ f V := Finset.mem_sdiff.mpr ⟨hyA, hyf⟩
        rw [hres] at hyResA
        exact hyA' (Finset.mem_sdiff.mp hyResA).1
    have hloc := residual_collision_forces_singleton_localization H V D b x f A A' hc hV hcover hcube hadd hA hbA hxA hmax hA' hbA' hxA' hno hres
    rcases hloc with heq | ⟨v, hvV, y, hyA, hyA', hyD, hyfv⟩
    · exact False.elim (hne heq)
    · refine ⟨v, hvV, y, Finset.mem_sdiff.mpr ⟨hyA, hyA'⟩, hyD, hyfv, hssub, hdiff⟩
end Transferred

namespace Transferred
theorem maximal_row_singleton_cube_cone_or_avoiding_point (H : Finset (Finset α)) (V D : Finset α) (b x v : α) (f : Finset α → Finset α) (A : Finset α) (hc : UC H) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hmax : ∀ A' ∈ H, b ∉ A' → x ∈ A' → A ⊆ A' → A' = A) (hv : v ∈ V) : (∃ G ∈ H, b ∈ G ∧ G \ (D ∪ {b}) ⊆ A) ∨ ∃ z ∈ f {v}, z ∉ D ∪ {b} ∧ z ∉ A ∧ ∀ B ∈ H, b ∉ B → x ∈ B → z ∉ B := by
    have hsingle : ({v} : Finset α) ⊆ V := by
      intro y hy
      rw [Finset.mem_singleton] at hy
      rw [hy]
      exact hv
    have hcubev := hcube {v} hsingle
    have hfmem : f {v} ∈ H := hcubev.1
    have hb : b ∈ f {v} := hcubev.2.2.mpr ⟨v, by rw [Finset.mem_singleton]⟩
    have hrow := maximal_bfree_row_contains_cube_empty_and_all_bfree_rows H A b x f V hc hcube hA hbA hxA hmax
    have hdom : ∀ B ∈ H, b ∉ B → B ⊆ A := hrow.2
    by_cases hsub : f {v} \ (D ∪ {b}) ⊆ A
    · left
      exact ⟨f {v}, hfmem, hb, hsub⟩
    · right
      rcases Finset.not_subset.mp hsub with ⟨z, hzS, hzA⟩
      have hzmem : z ∈ f {v} := (Finset.mem_sdiff.mp hzS).1
      have hznot : z ∉ D ∪ {b} := (Finset.mem_sdiff.mp hzS).2
      refine ⟨z, hzmem, hznot, hzA, ?_⟩
      intro B hBH hbB hxB
      intro hzB
      exact hzA (hdom B hBH hbB hzB)
end Transferred

namespace Transferred
theorem private_boundary_cover_residual_cube_coordinate (H S : Finset (Finset α)) (W D : Finset α) (b x : α) (hc : UC H) (hS : S ⊆ H) (hgen : ∀ A : Finset α, A ∈ H ↔ ∃ R ⊆ S, R.biUnion id = A) (hW : W ⊆ H.biUnion id) (hcover : ∀ A ∈ H, b ∈ A ↔ (A ∩ W).Nonempty) (hempty : (∅ : Finset α) ∈ H) (hbexists : ∃ A ∈ H, b ∈ A) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) : ∃ V Q : Finset α, ∃ f : Finset α → Finset α, V ⊆ W ∧ (∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) ∧ (∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) ∧ (∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) ∧ (∀ I ⊆ V, f I ⊆ Q) ∧ Set.InjOn (fun A : Finset α => A \ Q) ↑(H.filter fun A => b ∉ A ∧ x ∈ A ∧ ∀ B ∈ H, b ∉ B → x ∈ B → A ⊆ B → B = A) := by
    rcases private_boundary_cover_has_irredundant_generator_subcover H S W b hS hgen hW hcover with ⟨V, hVW, hVcover, hwit⟩
    rcases irredundant_boundary_cover_embeds_boolean_cube H S V b hc hS hempty hwit with ⟨f, hcube, hadd, hsing⟩
    have hVne : V.Nonempty := by
      rcases hbexists with ⟨A, hAH, hbA⟩
      have hAV : (A ∩ V).Nonempty := (hVcover A hAH).mp hbA
      rcases hAV with ⟨y, hy⟩
      exact ⟨y, (Finset.mem_inter.mp hy).2⟩
    have hQ : ∀ I ⊆ V, f I ⊆ f V := by
      intro I hI
      have hunion : I ∪ V = V := by
        ext y
        constructor
        · intro hy
          rcases Finset.mem_union.mp hy with hyI | hyV
          · exact hI hyI
          · exact hyV
        · intro hy
          exact Finset.mem_union.mpr (Or.inr hy)
      have hEq : f V = f I ∪ f V := by
        have hEq' := hadd I hI V (Finset.Subset.refl V)
        rw [hunion] at hEq'
        exact hEq'
      intro y hy
      rw [hEq]
      exact Finset.mem_union.mpr (Or.inl hy)
    refine ⟨V, f V, f, hVW, hVcover, hcube, hadd, hQ, ?_⟩
    exact residual_injective_on_maximal_bfree_x_rows H V D b x f hc hVne hVcover hcube hadd hno
end Transferred

namespace Transferred
theorem exists_greatest_bfree_x_row_with_cube_empty (H : Finset (Finset α)) (V : Finset α) (b x : α) (f : Finset α → Finset α) (hc : UC H) (hcover : ∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hne : ∃ A ∈ H, b ∉ A ∧ x ∈ A) : ∃ A ∈ H, b ∉ A ∧ x ∈ A ∧ A ∩ V = ∅ ∧ f ∅ ⊆ A ∧ ∀ B ∈ H, b ∉ B → B ⊆ A := by
    rcases hne with ⟨C, hCH, hbC, hxC⟩
    let S : Finset (Finset α) := H.filter (fun A => b ∉ A ∧ x ∈ A)
    have hSne : S.Nonempty :=
      ⟨C, Finset.mem_filter.mpr ⟨hCH, ⟨hbC, hxC⟩⟩⟩
    have hmaxex : ∀ T : Finset (Finset α), T.Nonempty →
        ∃ A ∈ T, ∀ B ∈ T, A ⊆ B → B = A := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
          intro hTne
          rcases hTne with ⟨y, hy⟩
          simp at hy
      | insert a T ha ih =>
          intro hTne
          by_cases hT : T.Nonempty
          · rcases ih hT with ⟨M, hMT, hMmax⟩
            by_cases haM : a ⊆ M
            · refine ⟨M, Finset.mem_insert_of_mem hMT, ?_⟩
              intro B hB hMB
              rcases Finset.mem_insert.mp hB with rfl | hBT
              · exact Finset.Subset.antisymm haM hMB
              · exact hMmax B hBT hMB
            · by_cases hMa : M ⊆ a
              · refine ⟨a, Finset.mem_insert_self a T, ?_⟩
                intro B hB haB
                rcases Finset.mem_insert.mp hB with rfl | hBT
                · rfl
                · exfalso
                  have hMB : M ⊆ B := Finset.Subset.trans hMa haB
                  have hBM : B = M := hMmax B hBT hMB
                  rw [hBM] at haB
                  exact haM haB
              · refine ⟨M, Finset.mem_insert_of_mem hMT, ?_⟩
                intro B hB hMB
                rcases Finset.mem_insert.mp hB with rfl | hBT
                · exfalso
                  exact hMa hMB
                · exact hMmax B hBT hMB
          · have hTempty : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
            refine ⟨a, Finset.mem_insert_self a T, ?_⟩
            intro B hB haB
            rcases Finset.mem_insert.mp hB with rfl | hBT
            · rfl
            · rw [hTempty] at hBT
              simp at hBT
    rcases hmaxex S hSne with ⟨A, hAS, hAmax⟩
    have hAH : A ∈ H := (Finset.mem_filter.mp hAS).1
    have hbA : b ∉ A := (Finset.mem_filter.mp hAS).2.1
    have hxA : x ∈ A := (Finset.mem_filter.mp hAS).2.2
    have hnot : ¬ (A ∩ V).Nonempty := by
      intro h
      exact hbA ((hcover A hAH).mpr h)
    have hAV : A ∩ V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
    have hf := hcube (∅ : Finset α) (Finset.empty_subset V)
    have hfH : f ∅ ∈ H := hf.1
    have hbf : b ∉ f ∅ := by
      intro hb
      have hnon : (∅ : Finset α).Nonempty := hf.2.2.mp hb
      rcases hnon with ⟨y, hy⟩
      simp at hy
    have hfUnionH : A ∪ f ∅ ∈ H := hc A hAH (f ∅) hfH
    have hbfUnion : b ∉ A ∪ f ∅ := by
      intro h
      rcases Finset.mem_union.mp h with hA | hf0
      · exact hbA hA
      · exact hbf hf0
    have hxfUnion : x ∈ A ∪ f ∅ := Finset.mem_union.mpr (Or.inl hxA)
    have hfUnionS : A ∪ f ∅ ∈ S :=
      Finset.mem_filter.mpr ⟨hfUnionH, ⟨hbfUnion, hxfUnion⟩⟩
    have hUnionEq : A ∪ f ∅ = A :=
      hAmax (A ∪ f ∅) hfUnionS (Finset.subset_union_left)
    have hfsub : f ∅ ⊆ A := Finset.union_eq_left.mp hUnionEq
    have hall : ∀ B ∈ H, b ∉ B → B ⊆ A := by
      intro B hBH hbB
      have hUnionH : A ∪ B ∈ H := hc A hAH B hBH
      have hbUnion : b ∉ A ∪ B := by
        intro h
        rcases Finset.mem_union.mp h with hA | hB
        · exact hbA hA
        · exact hbB hB
      have hxUnion : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hxA)
      have hUnionS : A ∪ B ∈ S :=
        Finset.mem_filter.mpr ⟨hUnionH, ⟨hbUnion, hxUnion⟩⟩
      have hUnionEq : A ∪ B = A :=
        hAmax (A ∪ B) hUnionS (Finset.subset_union_left)
      exact Finset.union_eq_left.mp hUnionEq
    exact ⟨A, hAH, hbA, hxA, hAV, hfsub, hall⟩
end Transferred

namespace Transferred
theorem retained_winner_boundary_cube_or_extension (F H C L S : Finset (Finset α)) (D U : Finset α) (b x : α) (hc : UC H) (hL : L ⊆ F) (hH : H = F \ L) (hbU : b ∉ U) (hbD : b ∉ D) (hsep : ∀ A ∈ H, Disjoint A U) (hDU : Disjoint D U) (hancestor : ∀ A ∈ H, b ∈ A → D ⊆ A) (hbij : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) {p | p.1.Nonempty ∧ ∃ R ⊆ C, R.biUnion id ∩ U = p.1 ∧ ∃ A ∈ H, p.2 = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))} (↑L : Set (Finset α))) (hwin : Abundant H x) (hS : S ⊆ H) (hgen : ∀ A : Finset α, A ∈ H ↔ ∃ R ⊆ S, R.biUnion id = A) (hempty : (∅ : Finset α) ∈ H) (hbexists : ∃ A ∈ H, b ∈ A) : Winner F ∨ (∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) ∨ (∃ V Q : Finset α, ∃ f : Finset α → Finset α, (∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) ∧ (∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) ∧ (∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) ∧ (∀ I ⊆ V, f I ⊆ Q) ∧ Set.InjOn (fun A : Finset α => A \ Q) ↑(H.filter (fun A => b ∉ A ∧ x ∈ A ∧ ∀ B ∈ H, b ∉ B → x ∈ B → A ⊆ B → B = A))) := by
    by_cases hwinF : Winner F
    · exact Or.inl hwinF
    · by_cases hcoll : ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}
      · exact Or.inr (Or.inl hcoll)
      · rcases collision_free_retained_winner_forces_private_boundary_cover F H C L D U b x hc hL hH hbU hbD hsep hDU hancestor hbij hwinF hwin hcoll with ⟨W, hWH, hWdisj, hWcover⟩
        rcases private_boundary_cover_residual_cube_coordinate H S W D b x hc hS hgen hWH hWcover hempty hbexists hcoll with ⟨V, Q, f, hVW, hVcover, hcube, hadd, hfQ, hinj⟩
        refine Or.inr (Or.inr ?_)
        exact ⟨V, Q, f, hVcover, hcube, hadd, hfQ, hinj⟩
end Transferred

namespace Transferred
theorem greatest_bfree_row_translated_cube_join_embedding (H : Finset (Finset α)) (V Q : Finset α) (b x : α) (f : Finset α → Finset α) (A I J : Finset α) (hc : UC H) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hQ : ∀ I ⊆ V, f I ⊆ Q) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hgreat : ∀ B ∈ H, b ∉ B → B ⊆ A) (hI : I ⊆ V) (hIne : I.Nonempty) (hJ : J ⊆ V) : (∀ B ∈ H, b ∉ B → B ⊆ (A ∪ f I)) ∧ (A ∪ f I) ∈ H ∧ b ∈ (A ∪ f I) ∧ x ∈ (A ∪ f I) ∧ ((A ∪ f I) ∩ V = I) ∧ ((A ∪ f I) \ Q = A \ Q) ∧ ((A ∪ f I) = (A ∪ f J) ↔ I = J) ∧ (((A ∪ f I) ∪ (A ∪ f J)) = (A ∪ f (I ∪ J))) := by
    have hAV : A ∩ V = ∅ := by
      ext y
      constructor
      · intro hy
        have hnon : (A ∩ V).Nonempty := ⟨y, hy⟩
        exact False.elim (hbA ((hcover A hA).mpr hnon))
      · intro hy
        exact False.elim ((Finset.notMem_empty y) hy)
    have hVK : ∀ K ⊆ V, (A ∪ f K) ∩ V = K := by
      intro K hK
      ext y
      constructor
      · intro hy
        have hy' : y ∈ (A ∪ f K) ∧ y ∈ V := Finset.mem_inter.mp hy
        rcases Finset.mem_union.mp hy'.1 with hyA | hyFK
        · have hmemA : y ∈ A ∩ V := Finset.mem_inter.mpr ⟨hyA, hy'.2⟩
          rw [hAV] at hmemA
          exact False.elim ((Finset.notMem_empty y) hmemA)
        · have hmemFK : y ∈ f K ∩ V := Finset.mem_inter.mpr ⟨hyFK, hy'.2⟩
          rw [(hcube K hK).2.1] at hmemFK
          exact hmemFK
      · intro hyK
        have hmemFK : y ∈ f K ∩ V := by
          rw [(hcube K hK).2.1]
          exact hyK
        have hparts := Finset.mem_inter.mp hmemFK
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hparts.1), hparts.2⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro B hB hbB y hyB
      exact Finset.mem_union.mpr (Or.inl (hgreat B hB hbB hyB))
    · exact hc A hA (f I) (hcube I hI).1
    · have hbfI : b ∈ f I := ((hcube I hI).2.2).mpr hIne
      exact Finset.mem_union.mpr (Or.inr hbfI)
    · exact Finset.mem_union.mpr (Or.inl hxA)
    · exact hVK I hI
    · ext y
      constructor
      · intro hy
        have hparts := Finset.mem_sdiff.mp hy
        rcases Finset.mem_union.mp hparts.1 with hyA | hyFI
        · exact Finset.mem_sdiff.mpr ⟨hyA, hparts.2⟩
        · exact False.elim (hparts.2 (hQ I hI hyFI))
      · intro hy
        have hparts := Finset.mem_sdiff.mp hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hparts.1), hparts.2⟩
    · constructor
      · intro hEq
        have hInt := congrArg (fun S : Finset α => S ∩ V) hEq
        rw [hVK I hI, hVK J hJ] at hInt
        exact hInt
      · intro hIJ
        rw [hIJ]
    · rw [hadd I hI J hJ]
      ext y
      simp only [Finset.mem_union]
      constructor
      · intro h
        rcases h with (hA1 | hI1) | (hA2 | hJ1)
        · exact Or.inl hA1
        · exact Or.inr (Or.inl hI1)
        · exact Or.inl hA2
        · exact Or.inr (Or.inr hJ1)
      · intro h
        rcases h with hA1 | (hI1 | hJ1)
        · exact Or.inl (Or.inl hA1)
        · exact Or.inl (Or.inr hI1)
        · exact Or.inr (Or.inr hJ1)
end Transferred

namespace Transferred
theorem maximal_row_singleton_cube_avoiding_point_location (H : Finset (Finset α)) (V D : Finset α) (b x v : α) (f : Finset α → Finset α) (A : Finset α) (hc : UC H) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hmax : ∀ A' ∈ H, b ∉ A' → x ∈ A' → A ⊆ A' → A' = A) (hv : v ∈ V) : (∃ G ∈ H, b ∈ G ∧ G \ (D ∪ {b}) ⊆ A) ∨ (∃ z ∈ f {v}, z ∉ D ∪ {b} ∧ z ∉ A ∧ (z ∉ V ∨ z = v) ∧ ∀ B ∈ H, b ∉ B → x ∈ B → z ∉ B) := by
    rcases maximal_row_singleton_cube_cone_or_avoiding_point H V D b x v f A hc hcover hcube hadd hA hbA hxA hmax hv with hcone | hfree
    · exact Or.inl hcone
    · rcases hfree with ⟨z, hz, hzD, hzA, hzavoid⟩
      refine Or.inr ⟨z, hz, hzD, hzA, ?_, hzavoid⟩
      by_cases hzV : z ∈ V
      · right
        have hsub : ({v} : Finset α) ⊆ V := by
          intro y hy
          rw [Finset.mem_singleton] at hy
          rw [hy]
          exact hv
        have hzInter : z ∈ f {v} ∩ V := Finset.mem_inter.mpr ⟨hz, hzV⟩
        have heq : f {v} ∩ V = {v} := (hcube {v} hsub).2.1
        rw [heq] at hzInter
        rw [Finset.mem_singleton] at hzInter
        exact hzInter
      · left
        exact hzV
end Transferred

namespace Transferred
theorem greatest_bfree_row_cube_translate_card (H : Finset (Finset α)) (V Q : Finset α) (b x : α) (f : Finset α → Finset α) (A : Finset α) (hc : UC H) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hQ : ∀ I ⊆ V, f I ⊆ Q) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hgreat : ∀ B ∈ H, b ∉ B → B ⊆ A) : 2 ^ V.card - 1 ≤ (H.filter fun B => b ∈ B ∧ x ∈ B).card := by
    have subset_family : ∀ W : Finset α, ∃ S : Finset (Finset α),
        (∀ I ∈ S, I ⊆ W ∧ I.Nonempty) ∧ S.card = 2 ^ W.card - 1 := by
      intro W
      induction W using Finset.induction_on with
      | empty =>
          refine ⟨(∅ : Finset (Finset α)), ?_, ?_⟩
          · intro I hI
            simp at hI
          · simp
      | insert v W hv ih =>
          rcases ih with ⟨S, hSsub, hScard⟩
          let B : Finset (Finset α) := S.image (fun J => insert v J)
          have hmapsErase : Set.MapsTo (fun I : Finset α => I.erase v) ↑B ↑S := by
            intro I hI
            rcases Finset.mem_image.mp hI with ⟨J, hJS, rfl⟩
            have hvJ : v ∉ J := fun hvJ => hv ((hSsub J hJS).1 hvJ)
            change (insert v J).erase v ∈ S
            rw [Finset.erase_insert hvJ]
            exact hJS
          have hinjErase : Set.InjOn (fun I : Finset α => I.erase v) ↑B := by
            intro I hI J hJ heq
            rcases Finset.mem_image.mp hI with ⟨I0, hI0, rfl⟩
            rcases Finset.mem_image.mp hJ with ⟨J0, hJ0, rfl⟩
            have hvI0 : v ∉ I0 := fun hvI0 => hv ((hSsub I0 hI0).1 hvI0)
            have hvJ0 : v ∉ J0 := fun hvJ0 => hv ((hSsub J0 hJ0).1 hvJ0)
            change (insert v I0).erase v = (insert v J0).erase v at heq
            rw [Finset.erase_insert hvI0, Finset.erase_insert hvJ0] at heq
            exact congrArg (fun X : Finset α => insert v X) heq
          have hBle : B.card ≤ S.card :=
            Finset.card_le_card_of_injOn (fun I : Finset α => I.erase v) hmapsErase hinjErase
          have hmapsInsert : Set.MapsTo (fun J : Finset α => insert v J) ↑S ↑B := by
            intro J hJ
            change insert v J ∈ B
            exact Finset.mem_image.mpr ⟨J, hJ, rfl⟩
          have hinjInsert : Set.InjOn (fun J : Finset α => insert v J) ↑S := by
            intro I hI J hJ heq
            have hvI : v ∉ I := fun hvI => hv ((hSsub I hI).1 hvI)
            have hvJ : v ∉ J := fun hvJ => hv ((hSsub J hJ).1 hvJ)
            have hErase := congrArg (fun Z : Finset α => Z.erase v) heq
            change (insert v I).erase v = (insert v J).erase v at hErase
            rw [Finset.erase_insert hvI, Finset.erase_insert hvJ] at hErase
            exact hErase
          have hSle : S.card ≤ B.card :=
            Finset.card_le_card_of_injOn (fun J : Finset α => insert v J) hmapsInsert hinjInsert
          have hBcard : B.card = S.card := le_antisymm hBle hSle
          have hSBdisj : Disjoint S B := by
            rw [Finset.disjoint_left]
            intro I hIS hIB
            rcases Finset.mem_image.mp hIB with ⟨J, hJS, rfl⟩
            have hvmem : v ∈ insert v J := Finset.mem_insert.mpr (Or.inl rfl)
            have hvW : v ∈ W := (hSsub (insert v J) hIS).1 hvmem
            exact hv hvW
          have hnot : ({v} : Finset α) ∉ S ∪ B := by
            intro hmem
            rcases Finset.mem_union.mp hmem with hIS | hIB
            · have hvmem : v ∈ ({v} : Finset α) := Finset.mem_singleton.mpr rfl
              have hvW : v ∈ W := (hSsub ({v} : Finset α) hIS).1 hvmem
              exact hv hvW
            · rcases Finset.mem_image.mp hIB with ⟨J, hJS, hEq⟩
              rcases (hSsub J hJS).2 with ⟨y, hyJ⟩
              have hyIns : y ∈ insert v J := Finset.mem_insert.mpr (Or.inr hyJ)
              rw [hEq] at hyIns
              have hyv : y = v := Finset.mem_singleton.mp hyIns
              rw [hyv] at hyJ
              exact hv ((hSsub J hJS).1 hyJ)
          let T : Finset (Finset α) := insert ({v} : Finset α) (S ∪ B)
          refine ⟨T, ?_, ?_⟩
          · intro I hI
            have hI' : I = ({v} : Finset α) ∨ I ∈ S ∪ B := by
              exact Finset.mem_insert.mp hI
            rcases hI' with rfl | hIu
            · constructor
              · intro y hy
                have hyv : y = v := Finset.mem_singleton.mp hy
                exact Finset.mem_insert.mpr (Or.inl hyv)
              · exact ⟨v, Finset.mem_singleton.mpr rfl⟩
            · rcases Finset.mem_union.mp hIu with hIS | hIB
              · rcases hSsub I hIS with ⟨hsub, hne⟩
                constructor
                · intro y hy
                  exact Finset.mem_insert.mpr (Or.inr (hsub hy))
                · exact hne
              · rcases Finset.mem_image.mp hIB with ⟨J, hJS, rfl⟩
                rcases hSsub J hJS with ⟨hJsub, hJne⟩
                constructor
                · intro y hy
                  rcases Finset.mem_insert.mp hy with hyv | hyJ
                  · exact Finset.mem_insert.mpr (Or.inl hyv)
                  · exact Finset.mem_insert.mpr (Or.inr (hJsub hyJ))
                · rcases hJne with ⟨y, hyJ⟩
                  exact ⟨y, Finset.mem_insert.mpr (Or.inr hyJ)⟩
          · have hTunion : T = ({({v} : Finset α)} : Finset (Finset α)) ∪ (S ∪ B) := by
              ext I
              simp [T]
            have hdisjT : Disjoint ({({v} : Finset α)} : Finset (Finset α)) (S ∪ B) := by
              rw [Finset.disjoint_left]
              intro I hI hIU
              have heq : I = ({v} : Finset α) := Finset.mem_singleton.mp hI
              rw [heq] at hIU
              exact hnot hIU
            have hSingle : ({({v} : Finset α)} : Finset (Finset α)).card = 1 := by
              simp
            have hUcard : (S ∪ B).card = S.card + B.card :=
              Finset.card_union_of_disjoint hSBdisj
            have hTcard : T.card = 1 + (S.card + S.card) := by
              calc
                T.card = (({({v} : Finset α)} : Finset (Finset α)) ∪ (S ∪ B)).card := by
                  rw [hTunion]
                _ = ({({v} : Finset α)} : Finset (Finset α)).card + (S ∪ B).card :=
                  Finset.card_union_of_disjoint hdisjT
                _ = 1 + (S ∪ B).card := by rw [hSingle]
                _ = 1 + (S.card + B.card) := by rw [hUcard]
                _ = 1 + (S.card + S.card) := by rw [hBcard]
            have hWunion : insert v W = ({v} : Finset α) ∪ W := by
              ext y
              simp
            have hdisjW : Disjoint ({v} : Finset α) W := by
              rw [Finset.disjoint_left]
              intro y hy hW
              have hyv : y = v := Finset.mem_singleton.mp hy
              rw [hyv] at hW
              exact hv hW
            have hWcard : (insert v W).card = W.card + 1 := by
              calc
                (insert v W).card = (({v} : Finset α) ∪ W).card := by
                  rw [hWunion]
                _ = ({v} : Finset α).card + W.card :=
                  Finset.card_union_of_disjoint hdisjW
                _ = 1 + W.card := by
                  have hs : ({v} : Finset α).card = 1 := by simp
                  rw [hs]
                _ = W.card + 1 := by omega
            have hp : 0 < 2 ^ W.card := pow_pos (by omega : (0 : ℕ) < 2) W.card
            rw [hTcard, hWcard, hScard]
            have hpow : 2 ^ (W.card + 1) = 2 ^ W.card * 2 := pow_succ 2 W.card
            rw [hpow]
            omega
    rcases subset_family V with ⟨S, hSsub, hScard⟩
    let target : Finset (Finset α) := H.filter (fun B => b ∈ B ∧ x ∈ B)
    have hmaps : Set.MapsTo (fun I : Finset α => A ∪ f I) ↑S ↑target := by
      intro I hI
      rcases hSsub I hI with ⟨hIV, hIne⟩
      rcases greatest_bfree_row_translated_cube_join_embedding H V Q b x f A I I hc hcover hcube hadd hQ hA hbA hxA hgreat hIV hIne hIV with ⟨_, hmem, hb, hx, _, _, _, _⟩
      change (A ∪ f I) ∈ target
      exact Finset.mem_filter.mpr ⟨hmem, ⟨hb, hx⟩⟩
    have hinj : Set.InjOn (fun I : Finset α => A ∪ f I) ↑S := by
      intro I hI J hJ heq
      rcases hSsub I hI with ⟨hIV, hIne⟩
      rcases hSsub J hJ with ⟨hJV, _⟩
      rcases greatest_bfree_row_translated_cube_join_embedding H V Q b x f A I J hc hcover hcube hadd hQ hA hbA hxA hgreat hIV hIne hJV with ⟨_, _, _, _, _, _, hiff, _⟩
      change A ∪ f I = A ∪ f J at heq
      exact hiff.mp heq
    have hcard := Finset.card_le_card_of_injOn (fun I : Finset α => A ∪ f I) hmaps hinj
    rw [hScard] at hcard
    dsimp [target] at hcard
    exact hcard
end Transferred

namespace Transferred
theorem greatest_bfree_row_singleton_cube_witness_avoided_by_all_bfree_rows (H : Finset (Finset α)) (V D : Finset α) (b x v : α) (f : Finset α → Finset α) (A : Finset α) (hc : UC H) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hgreat : ∀ B ∈ H, b ∉ B → B ⊆ A) (hv : v ∈ V) (hnocone : ¬ ∃ G ∈ H, b ∈ G ∧ G \ (D ∪ {b}) ⊆ A) : ∃ z ∈ f {v}, z ∉ D ∪ {b} ∧ z ∉ A ∧ (z ∉ V ∨ z = v) ∧ ∀ B ∈ H, b ∉ B → z ∉ B := by
    have hmax : ∀ A' ∈ H, b ∉ A' → x ∈ A' → A ⊆ A' → A' = A := by
      intro A' hA' hb' hx' hsub
      exact le_antisymm (hgreat A' hA' hb') hsub
    rcases maximal_row_singleton_cube_avoiding_point_location H V D b x v f A hc hcover hcube hadd hA hbA hxA hmax hv with hcone | hwit
    · exfalso
      exact hnocone hcone
    · rcases hwit with ⟨z, hzf, hzD, hzA, hzV, hzavoidx⟩
      refine ⟨z, hzf, hzD, hzA, hzV, ?_⟩
      intro B hB hbB hzB
      exact hzA (hgreat B hB hbB hzB)
end Transferred

namespace Transferred
theorem singleton_cube_generator_exterior_witness_or_localization (H : Finset (Finset α)) (V D : Finset α) (b x v : α) (f : Finset α → Finset α) (A : Finset α) (hc : UC H) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hgreat : ∀ B ∈ H, b ∉ B → B ⊆ A) (hv : v ∈ V) (hnocone : ¬ ∃ G ∈ H, b ∈ G ∧ G \ (D ∪ {b}) ⊆ A) : (∃ z ∈ f {v}, z ∉ D ∪ {b} ∧ z ∉ A ∧ z ∉ V ∧ ∀ B ∈ H, b ∉ B → z ∉ B) ∨ f {v} ⊆ A ∪ D ∪ ({b, v} : Finset α) := by
    by_cases h : ∃ z ∈ f {v}, z ∉ D ∪ {b} ∧ z ∉ A ∧ z ∉ V ∧ ∀ B ∈ H, b ∉ B → z ∉ B
    · exact Or.inl h
    · refine Or.inr ?_
      intro y hy
      by_contra hyU
      have hyA : y ∉ A := by
        intro hyA
        exact hyU (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hyA))))
      have hyD : y ∉ D := by
        intro hyD
        exact hyU (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hyD))))
      have hyb : y ≠ b := by
        intro hyb
        have hy_pair : y ∈ ({b, v} : Finset α) := by
          rw [Finset.mem_insert]
          exact Or.inl hyb
        exact hyU (Finset.mem_union.mpr (Or.inr hy_pair))
      have hyv : y ≠ v := by
        intro hyv
        have hy_pair : y ∈ ({b, v} : Finset α) := by
          rw [Finset.mem_insert]
          exact Or.inr (Finset.mem_singleton.mpr hyv)
        exact hyU (Finset.mem_union.mpr (Or.inr hy_pair))
      have hyDb : y ∉ D ∪ {b} := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hD | hb
        · exact hyD hD
        · exact hyb (Finset.mem_singleton.mp hb)
      have hsubv : ({v} : Finset α) ⊆ V := by
        intro z hz
        rw [Finset.mem_singleton] at hz
        subst z
        exact hv
      have hfV : f {v} ∩ V = {v} := (hcube {v} hsubv).2.1
      have hyV : y ∉ V := by
        intro hyV
        have hmem : y ∈ f {v} ∩ V := Finset.mem_inter.mpr ⟨hy, hyV⟩
        rw [hfV] at hmem
        exact hyv (Finset.mem_singleton.mp hmem)
      have hyAvoid : ∀ B ∈ H, b ∉ B → y ∉ B := by
        intro B hB hbB hyB
        exact hyA (hgreat B hB hbB hyB)
      exact h ⟨y, hy, hyDb, hyA, hyV, hyAvoid⟩
end Transferred

namespace Transferred
theorem singleton_cube_witness_exterior_or_unique_exceptional_extension (H : Finset (Finset α)) (V D : Finset α) (b x v : α) (f : Finset α → Finset α) (A : Finset α) (hc : UC H) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hgreat : ∀ B ∈ H, b ∉ B → B ⊆ A) (hv : v ∈ V) (hnocone : ¬ ∃ G ∈ H, b ∈ G ∧ G \ (D ∪ {b}) ⊆ A) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) : (∃ z ∈ f {v}, z ∉ D ∪ {b} ∧ z ∉ A ∧ z ∉ V ∧ ∀ B ∈ H, b ∉ B → z ∉ B) ∨ ((A ∪ f {v}) ∈ H ∧ A ⊂ A ∪ f {v} ∧ x ∈ A ∪ f {v} ∧ b ∈ A ∪ f {v} ∧ ((A ∪ f {v}) \ A) \ (D ∪ {b}) = {v}) := by
    have hloc := singleton_cube_generator_exterior_witness_or_localization H V D b x v f A hc hcover hcube hadd hA hbA hxA hgreat hv hnocone
    rcases hloc with hext | hsub
    · exact Or.inl hext
    · refine Or.inr ?_
      have hsubV : ({v} : Finset α) ⊆ V := by
        intro z hz
        have hzv : z = v := Finset.mem_singleton.mp hz
        rw [hzv]
        exact hv
      have hf_mem : f {v} ∈ H := (hcube {v} hsubV).1
      have hf_inter : f {v} ∩ V = {v} := (hcube {v} hsubV).2.1
      have hf_b : b ∈ f {v} := by
        have hne : ({v} : Finset α).Nonempty := ⟨v, Finset.mem_singleton.mpr rfl⟩
        exact (hcube {v} hsubV).2.2.mpr hne
      have hAv : v ∉ A := by
        intro hvA
        have hinter : (A ∩ V).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hvA, hv⟩⟩
        have hbA' : b ∈ A := (hcover A hA).mpr hinter
        exact hbA hbA'
      have hvf : v ∈ f {v} := by
        have hvmem : v ∈ f {v} ∩ V := by
          rw [hf_inter]
          exact Finset.mem_singleton.mpr rfl
        exact (Finset.mem_inter.mp hvmem).1
      have hnot_subset : ¬ f {v} ⊆ A := by
        intro hsubA
        exact hAv (hsubA hvf)
      have hunion_mem : A ∪ f {v} ∈ H := hc A hA (f {v}) hf_mem
      have hsub_union : A ⊆ A ∪ f {v} := by
        intro y hy
        exact Finset.mem_union.mpr (Or.inl hy)
      have hne_union : A ≠ A ∪ f {v} := by
        intro heq
        apply hnot_subset
        intro y hy
        have hyU : y ∈ A ∪ f {v} := Finset.mem_union.mpr (Or.inr hy)
        rw [← heq] at hyU
        exact hyU
      have hstrict : A ⊂ A ∪ f {v} := Finset.ssubset_iff_subset_ne.mpr ⟨hsub_union, hne_union⟩
      have hxU : x ∈ A ∪ f {v} := Finset.mem_union.mpr (Or.inl hxA)
      have hbU : b ∈ A ∪ f {v} := Finset.mem_union.mpr (Or.inr hf_b)
      have hv_not_Db : v ∉ D ∪ {b} := by
        intro hvDb
        have hsub2 : f {v} ⊆ A ∪ (D ∪ {b}) := by
          intro y hy
          have hy' := hsub hy
          rcases Finset.mem_union.mp hy' with hAD | hpair
          · rcases Finset.mem_union.mp hAD with hyA | hyD
            · exact Finset.mem_union.mpr (Or.inl hyA)
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hyD)))
          · rcases Finset.mem_insert.mp hpair with hyb | hyv
            · have hyDb : y ∈ D ∪ {b} := Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hyb))
              exact Finset.mem_union.mpr (Or.inr hyDb)
            · have hyv' : y = v := Finset.mem_singleton.mp hyv
              rw [hyv']
              exact Finset.mem_union.mpr (Or.inr hvDb)
        have hdiff : (A ∪ f {v}) \ A ⊆ D ∪ {b} := by
          intro y hy
          rcases Finset.mem_sdiff.mp hy with ⟨hyU, hyA⟩
          rcases Finset.mem_union.mp hyU with hyA' | hyf
          · exact False.elim (hyA hyA')
          · have hy2 := hsub2 hyf
            rcases Finset.mem_union.mp hy2 with hyA2 | hyDb
            · exact False.elim (hyA hyA2)
            · exact hyDb
        exact hno ⟨A, hA, A ∪ f {v}, hunion_mem, hxA, hstrict, hdiff⟩
      have hexact : ((A ∪ f {v}) \ A) \ (D ∪ {b}) = {v} := by
        apply Finset.ext
        intro y
        constructor
        · intro hy
          rcases Finset.mem_sdiff.mp hy with ⟨hyDiff, hyNotDb⟩
          rcases Finset.mem_sdiff.mp hyDiff with ⟨hyU, hyA⟩
          rcases Finset.mem_union.mp hyU with hyA' | hyf
          · exact False.elim (hyA hyA')
          · have hySub := hsub hyf
            rcases Finset.mem_union.mp hySub with hAD | hpair
            · rcases Finset.mem_union.mp hAD with hA2 | hD
              · exact False.elim (hyA hA2)
              · exact False.elim (hyNotDb (Finset.mem_union.mpr (Or.inl hD)))
            · rcases Finset.mem_insert.mp hpair with hyb | hyv
              · have hyDb : y ∈ D ∪ {b} := Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hyb))
                exact False.elim (hyNotDb hyDb)
              · exact hyv
        · intro hy
          have hyv : y = v := Finset.mem_singleton.mp hy
          rw [hyv]
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hvf), hAv⟩, hv_not_Db⟩
      exact ⟨hunion_mem, hstrict, hxU, hbU, hexact⟩
end Transferred

namespace Transferred
theorem greatest_bfree_row_singleton_cube_global_exterior_or_v_localization (H : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (A : Finset α) (hc : UC H) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hgreat : ∀ B ∈ H, b ∉ B → B ⊆ A) (hnocone : ¬ ∃ G ∈ H, b ∈ G ∧ G \ (D ∪ {b}) ⊆ A) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) : (∃ v ∈ V, ∃ z ∈ f {v}, z ∉ D ∪ {b} ∧ z ∉ A ∧ z ∉ V ∧ ∀ B ∈ H, b ∉ B → z ∉ B) ∨ (∀ v ∈ V, (A ∪ f {v}) ∈ H ∧ A ⊂ A ∪ f {v} ∧ x ∈ A ∪ f {v} ∧ b ∈ A ∪ f {v} ∧ ((A ∪ f {v}) \ A) \ (D ∪ {b}) = {v} ∧ ∀ w ∈ V, w ≠ v → A ∪ f {w} ≠ A ∪ f {v}) := by
    classical
    by_cases hout : ∃ v ∈ V, ∃ z ∈ f {v}, z ∉ D ∪ {b} ∧ z ∉ A ∧ z ∉ V ∧ ∀ B ∈ H, b ∉ B → z ∉ B
    · exact Or.inl hout
    · refine Or.inr ?_
      intro v hv
      have hpoint_v : (∃ z ∈ f {v}, z ∉ D ∪ {b} ∧ z ∉ A ∧ z ∉ V ∧ ∀ B ∈ H, b ∉ B → z ∉ B) ∨ ((A ∪ f {v}) ∈ H ∧ A ⊂ A ∪ f {v} ∧ x ∈ A ∪ f {v} ∧ b ∈ A ∪ f {v} ∧ ((A ∪ f {v}) \ A) \ (D ∪ {b}) = {v}) := singleton_cube_witness_exterior_or_unique_exceptional_extension H V D b x v f A hc hcover hcube hadd hA hbA hxA hgreat hv hnocone hno
      rcases hpoint_v with hExtV | hLocV
      · exact False.elim (hout ⟨v, hv, hExtV⟩)
      · rcases hLocV with ⟨hmemV, hstrictV, hxV, hbV, hdiffV⟩
        refine ⟨hmemV, hstrictV, hxV, hbV, hdiffV, ?_⟩
        intro w hw hne heq
        have hpoint_w : (∃ z ∈ f {w}, z ∉ D ∪ {b} ∧ z ∉ A ∧ z ∉ V ∧ ∀ B ∈ H, b ∉ B → z ∉ B) ∨ ((A ∪ f {w}) ∈ H ∧ A ⊂ A ∪ f {w} ∧ x ∈ A ∪ f {w} ∧ b ∈ A ∪ f {w} ∧ ((A ∪ f {w}) \ A) \ (D ∪ {b}) = {w}) := singleton_cube_witness_exterior_or_unique_exceptional_extension H V D b x w f A hc hcover hcube hadd hA hbA hxA hgreat hw hnocone hno
        rcases hpoint_w with hExtW | hLocW
        · exact False.elim (hout ⟨w, hw, hExtW⟩)
        · rcases hLocW with ⟨_, _, _, _, hdiffW⟩
          have hsing : ({w} : Finset α) = {v} := by
            rw [← hdiffW, heq, hdiffV]
          exact hne (Finset.singleton_inj.mp hsing)
end Transferred

namespace Transferred
theorem localized_cube_translates_exact_new_boundary_trace (H : Finset (Finset α)) (V D : Finset α) (b : α) (f : Finset α → Finset α) (A : Finset α) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hgreat : ∀ B ∈ H, b ∉ B → B ⊆ A) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hloc : ∀ v ∈ V, ((A ∪ f ({v} : Finset α)) \ A) \ (D ∪ {b}) = ({v} : Finset α)) : ∀ I ⊆ V, ((A ∪ f I) \ A) \ (D ∪ {b}) = I := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
        intro _
        have hcubeEmpty := hcube (∅ : Finset α) (Finset.empty_subset V)
        have hfH : f ∅ ∈ H := hcubeEmpty.1
        have hbiff : b ∈ f ∅ ↔ (∅ : Finset α).Nonempty := hcubeEmpty.2.2
        have hbnot : b ∉ f ∅ := by
          intro hb
          rcases hbiff.mp hb with ⟨z, hz⟩
          exact (Finset.notMem_empty z) hz
        have hfsubA : f ∅ ⊆ A := hgreat (f ∅) hfH hbnot
        have hUnionA : A ∪ f ∅ = A := by
          ext z
          constructor
          · intro hz
            rcases Finset.mem_union.mp hz with hzA | hzf
            · exact hzA
            · exact hfsubA hzf
          · intro hzA
            exact Finset.mem_union.mpr (Or.inl hzA)
        rw [hUnionA]
        ext z
        simp only [Finset.mem_sdiff]
        constructor
        · intro hz
          exact False.elim (hz.1.2 hz.1.1)
        · intro hz
          exact False.elim ((Finset.notMem_empty z) hz)
    | insert v s hv ih =>
        intro hIns
        have hsubS : s ⊆ V := by
          intro z hz
          exact hIns (Finset.mem_insert.mpr (Or.inr hz))
        have hvV : v ∈ V := hIns (Finset.mem_insert.mpr (Or.inl rfl))
        have hsing : ({v} : Finset α) ⊆ V := by
          intro z hz
          rw [Finset.mem_singleton] at hz
          rw [hz]
          exact hvV
        have hInsEq : insert v s = s ∪ {v} := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro hz
            rcases hz with hzv | hzs
            · exact Or.inr hzv
            · exact Or.inl hzs
          · intro hz
            rcases hz with hzs | hzv
            · exact Or.inr hzs
            · exact Or.inl hzv
        have hfUnion : f (insert v s) = f s ∪ f {v} := by
          rw [hInsEq]
          exact hadd s hsubS {v} hsing
        have hsplit :
            ((A ∪ (f s ∪ f {v})) \ A) \ (D ∪ {b}) =
            (((A ∪ f s) \ A) \ (D ∪ {b})) ∪ (((A ∪ f {v}) \ A) \ (D ∪ {b})) := by
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · intro hz
            rcases hz with ⟨hzLeft, hzE⟩
            rcases hzLeft with ⟨hzAor, hznotA⟩
            rcases hzAor with hzAin | hzXY
            · exact False.elim (hznotA hzAin)
            · rcases hzXY with hzX | hzY
              · exact Or.inl ⟨⟨Or.inr hzX, hznotA⟩, hzE⟩
              · exact Or.inr ⟨⟨Or.inr hzY, hznotA⟩, hzE⟩
          · intro hz
            rcases hz with hzX | hzY
            · rcases hzX with ⟨hzLeft, hzE⟩
              rcases hzLeft with ⟨hzAor, hznotA⟩
              rcases hzAor with hzAin | hzXin
              · exact False.elim (hznotA hzAin)
              · exact ⟨⟨Or.inr (Or.inl hzXin), hznotA⟩, hzE⟩
            · rcases hzY with ⟨hzLeft, hzE⟩
              rcases hzLeft with ⟨hzAor, hznotA⟩
              rcases hzAor with hzAin | hzYin
              · exact False.elim (hznotA hzAin)
              · exact ⟨⟨Or.inr (Or.inr hzYin), hznotA⟩, hzE⟩
        calc
          ((A ∪ f (insert v s)) \ A) \ (D ∪ {b})
              = ((A ∪ (f s ∪ f {v})) \ A) \ (D ∪ {b}) := by rw [hfUnion]
          _ = (((A ∪ f s) \ A) \ (D ∪ {b})) ∪ (((A ∪ f {v}) \ A) \ (D ∪ {b})) := hsplit
          _ = s ∪ {v} := by rw [ih hsubS, hloc v hvV]
          _ = insert v s := hInsEq.symm
end Transferred

namespace Transferred
theorem greatest_bfree_base_collision_localizes_to_empty_or_singleton_cube (H : Finset (Finset α)) (V : Finset α) (b x : α) (f : Finset α → Finset α) (A A' I J : Finset α) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hadd : ∀ K ⊆ V, ∀ L ⊆ V, f (K ∪ L) = f K ∪ f L) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hgreat : ∀ B ∈ H, b ∉ B → B ⊆ A) (hA' : A' ∈ H) (hbA' : b ∉ A') (hI : I ⊆ V) (hJ : J ⊆ V) (hcoll : A ∪ f I = A' ∪ f J) : I = J ∧ (A = A' ∨ (A \ A' ⊆ f I ∧ (x ∉ A' → x ∈ f ∅ ∨ ∃ v ∈ I, x ∈ f {v}))) := by
    have hIntI : (A ∪ f I) ∩ V = I := by
      have hfI : f I ∩ V = I := (hcube I hI).2.1
      ext z
      constructor
      · intro hz
        rcases Finset.mem_inter.mp hz with ⟨hzU, hzV⟩
        rcases Finset.mem_union.mp hzU with hzA | hzf
        · have hzInter : z ∈ A ∩ V := Finset.mem_inter.mpr ⟨hzA, hzV⟩
          have hne : (A ∩ V).Nonempty := ⟨z, hzInter⟩
          have hb : b ∈ A := (hcover A hA).mpr hne
          exact False.elim (hbA hb)
        · have hzFInter : z ∈ f I ∩ V := Finset.mem_inter.mpr ⟨hzf, hzV⟩
          rw [hfI] at hzFInter
          exact hzFInter
      · intro hzI
        have hzV : z ∈ V := hI hzI
        have hzFInter : z ∈ f I ∩ V := by
          rw [hfI]
          exact hzI
        have hzf : z ∈ f I := (Finset.mem_inter.mp hzFInter).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hzf), hzV⟩
    have hIntJ : (A' ∪ f J) ∩ V = J := by
      have hfJ : f J ∩ V = J := (hcube J hJ).2.1
      ext z
      constructor
      · intro hz
        rcases Finset.mem_inter.mp hz with ⟨hzU, hzV⟩
        rcases Finset.mem_union.mp hzU with hzA' | hzf
        · have hzInter : z ∈ A' ∩ V := Finset.mem_inter.mpr ⟨hzA', hzV⟩
          have hne : (A' ∩ V).Nonempty := ⟨z, hzInter⟩
          have hb : b ∈ A' := (hcover A' hA').mpr hne
          exact False.elim (hbA' hb)
        · have hzFInter : z ∈ f J ∩ V := Finset.mem_inter.mpr ⟨hzf, hzV⟩
          rw [hfJ] at hzFInter
          exact hzFInter
      · intro hzJ
        have hzV : z ∈ V := hJ hzJ
        have hzFInter : z ∈ f J ∩ V := by
          rw [hfJ]
          exact hzJ
        have hzf : z ∈ f J := (Finset.mem_inter.mp hzFInter).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hzf), hzV⟩
    have hIJ : I = J := by
      rw [← hIntI, ← hIntJ, hcoll]
    have hDiff : A \ A' ⊆ f I := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hzA, hzNotA'⟩
      have hzU : z ∈ A' ∪ f J := by
        rw [← hcoll]
        exact Finset.mem_union.mpr (Or.inl hzA)
      rcases Finset.mem_union.mp hzU with hzA' | hzFJ
      · exact False.elim (hzNotA' hzA')
      · rw [← hIJ] at hzFJ
        exact hzFJ
    have hdecomp : ∀ K : Finset α, K ⊆ V → x ∈ f K → x ∈ f ∅ ∨ ∃ v ∈ K, x ∈ f {v} := by
      intro K
      induction K using Finset.induction_on with
      | empty =>
          intro _ hxmem
          exact Or.inl hxmem
      | insert v s hvs ih =>
          intro hIns hxmem
          have hsV : s ⊆ V := by
            intro z hz
            exact hIns (Finset.mem_insert.mpr (Or.inr hz))
          have hvV : v ∈ V := hIns (Finset.mem_insert.mpr (Or.inl rfl))
          have hsingV : ({v} : Finset α) ⊆ V := by
            intro z hz
            rw [Finset.mem_singleton] at hz
            rw [hz]
            exact hvV
          have hEq : insert v s = s ∪ {v} := by
            ext z
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
            constructor
            · intro hz
              rcases hz with hzv | hzs
              · exact Or.inr hzv
              · exact Or.inl hzs
            · intro hz
              rcases hz with hzs | hzv
              · exact Or.inr hzs
              · exact Or.inl hzv
          have hfUnion : f (insert v s) = f s ∪ f {v} := by
            rw [hEq]
            exact hadd s hsV {v} hsingV
          rw [hfUnion] at hxmem
          rcases Finset.mem_union.mp hxmem with hxs | hxsing
          · rcases ih hsV hxs with hxempty | ⟨u, huS, hxu⟩
            · exact Or.inl hxempty
            · exact Or.inr ⟨u, Finset.mem_insert.mpr (Or.inr huS), hxu⟩
          · exact Or.inr ⟨v, Finset.mem_insert.mpr (Or.inl rfl), hxsing⟩
    have hImply : x ∉ A' → x ∈ f ∅ ∨ ∃ v ∈ I, x ∈ f {v} := by
      intro hxnotA'
      have hxDiff : x ∈ A \ A' := Finset.mem_sdiff.mpr ⟨hxA, hxnotA'⟩
      have hxFI : x ∈ f I := hDiff hxDiff
      exact hdecomp I hI hxFI
    have hSecond : A = A' ∨ (A \ A' ⊆ f I ∧ (x ∉ A' → x ∈ f ∅ ∨ ∃ v ∈ I, x ∈ f {v})) := by
      by_cases hEqAA' : A = A'
      · exact Or.inl hEqAA'
      · exact Or.inr ⟨hDiff, hImply⟩
    exact ⟨hIJ, hSecond⟩
end Transferred

namespace Transferred
theorem greatest_bfree_base_collision_forces_exterior_old_point (H : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (A A' I J : Finset α) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hadd : ∀ I ⊆ V, ∀ J ⊆ V, f (I ∪ J) = f I ∪ f J) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hgreat : ∀ B ∈ H, b ∉ B → B ⊆ A) (hA' : A' ∈ H) (hbA' : b ∉ A') (hxA' : x ∈ A') (hI : I ⊆ V) (hJ : J ⊆ V) (hcoll : A ∪ f I = A' ∪ f J) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) : I = J ∧ (A' = A ∨ ∃ y ∈ A, y ∉ A' ∧ y ∉ D ∪ {b} ∧ y ∈ f I) := by
    have hloc := greatest_bfree_base_collision_localizes_to_empty_or_singleton_cube H V b x f A A' I J hcover hcube hadd hA hbA hxA hgreat hA' hbA' hI hJ hcoll
    refine ⟨hloc.1, ?_⟩
    rcases hloc.2 with hEq | hData
    · exact Or.inl hEq.symm
    · by_cases hAeq : A' = A
      · exact Or.inl hAeq
      · have hsub : A' ⊆ A := hgreat A' hA' hbA'
        have hssub : A' ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hAeq⟩
        have hnotSub : ¬ A \ A' ⊆ D ∪ {b} := by
          intro hsubD
          exact hno ⟨A', hA', A, hA, hxA', hssub, hsubD⟩
        rcases Finset.not_subset.mp hnotSub with ⟨y, hyDiff, hyD⟩
        have hyA : y ∈ A := (Finset.mem_sdiff.mp hyDiff).1
        have hyNotA' : y ∉ A' := (Finset.mem_sdiff.mp hyDiff).2
        have hyf : y ∈ f I := hData.1 hyDiff
        exact Or.inr ⟨y, hyA, hyNotA', hyD, hyf⟩
end Transferred

namespace Transferred
theorem greatest_bfree_translate_collision_localizes_old_point_to_singleton (H : Finset (Finset α)) (V D : Finset α) (b x : α) (f : Finset α → Finset α) (A A' I J : Finset α) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hadd : ∀ K ⊆ V, ∀ L ⊆ V, f (K ∪ L) = f K ∪ f L) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hgreat : ∀ B ∈ H, b ∉ B → B ⊆ A) (hA' : A' ∈ H) (hbA' : b ∉ A') (hxA' : x ∈ A') (hI : I ⊆ V) (hJ : J ⊆ V) (hIne : I.Nonempty) (hcoll : A ∪ f I = A' ∪ f J) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) : I = J ∧ (A' = A ∨ (A' ⊂ A ∧ ∃ v ∈ I, ∃ y ∈ A, y ∉ A' ∧ y ∉ D ∪ {b} ∧ y ∈ f {v})) := by
    have hbase := greatest_bfree_base_collision_forces_exterior_old_point H V D b x f A A' I J hcover hcube hadd hA hbA hxA hgreat hA' hbA' hxA' hI hJ hcoll hno
    refine ⟨hbase.1, ?_⟩
    rcases hbase.2 with hEq | hex
    · exact Or.inl hEq
    · rcases hex with ⟨y, hyA, hyNotA', hyD, hyfI⟩
      have hsubA' : A' ⊆ A := hgreat A' hA' hbA'
      have hne : A' ≠ A := by
        intro h
        apply hyNotA'
        rw [h]
        exact hyA
      have hssub : A' ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hsubA', hne⟩
      have hdecompAll : ∀ K : Finset α, K ⊆ V → ∀ z : α, z ∈ f K → z ∈ f ∅ ∨ ∃ v ∈ K, z ∈ f {v} := by
        intro K
        refine Finset.induction_on K ?_ ?_
        · intro hK z hz
          exact Or.inl hz
        · intro a s ha ih hK z hz
          have haV : a ∈ V := hK (Finset.mem_insert_self a s)
          have hsV : s ⊆ V := by
            intro u hu
            exact hK (Finset.mem_insert_of_mem hu)
          have hsingV : ({a} : Finset α) ⊆ V := by
            intro u hu
            rw [Finset.mem_singleton] at hu
            subst u
            exact haV
          have hins : ({a} : Finset α) ∪ s = insert a s := by
            ext u
            simp
          have hfins : f (insert a s) = f {a} ∪ f s := by
            rw [← hins]
            exact hadd {a} hsingV s hsV
          rw [hfins] at hz
          rcases Finset.mem_union.mp hz with hza | hzs
          · exact Or.inr ⟨a, Finset.mem_insert_self a s, hza⟩
          · rcases ih hsV z hzs with hz0 | hzsingle
            · exact Or.inl hz0
            · rcases hzsingle with ⟨v, hvs, hzv⟩
              exact Or.inr ⟨v, Finset.mem_insert_of_mem hvs, hzv⟩
      have hdecomp := hdecompAll I hI y hyfI
      rcases hdecomp with hyEmpty | hsing
      · rcases hIne with ⟨v0, hv0I⟩
        have hv0V : v0 ∈ V := hI hv0I
        have hsingV0 : ({v0} : Finset α) ⊆ V := by
          intro u hu
          rw [Finset.mem_singleton] at hu
          subst u
          exact hv0V
        have hemptyV : (∅ : Finset α) ⊆ V := by
          intro u hu
          simp at hu
        have hEq0 := hadd ∅ hemptyV {v0} hsingV0
        have hEq : f {v0} = f ∅ ∪ f {v0} := by
          simpa using hEq0
        have hyfv0 : y ∈ f {v0} := by
          rw [hEq]
          exact Finset.mem_union.mpr (Or.inl hyEmpty)
        exact Or.inr ⟨hssub, v0, hv0I, y, hyA, hyNotA', hyD, hyfv0⟩
      · rcases hsing with ⟨v, hvI, hyfv⟩
        exact Or.inr ⟨hssub, v, hvI, y, hyA, hyNotA', hyD, hyfv⟩
end Transferred

namespace Transferred
theorem greatest_bfree_translate_collision_lands_in_same_q_residual (H : Finset (Finset α)) (V D Q : Finset α) (b x : α) (f : Finset α → Finset α) (A A' I J : Finset α) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hadd : ∀ K ⊆ V, ∀ L ⊆ V, f (K ∪ L) = f K ∪ f L) (hQ : ∀ K ⊆ V, f K ⊆ Q) (hA : A ∈ H) (hbA : b ∉ A) (hxA : x ∈ A) (hgreat : ∀ B ∈ H, b ∉ B → B ⊆ A) (hA' : A' ∈ H) (hbA' : b ∉ A') (hxA' : x ∈ A') (hI : I ⊆ V) (hJ : J ⊆ V) (hIne : I.Nonempty) (hcoll : A ∪ f I = A' ∪ f J) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) : I = J ∧ (A' = A ∨ (A' ⊂ A ∧ A \ Q = A' \ Q ∧ ∃ v ∈ I, ∃ y ∈ A, y ∉ A' ∧ y ∉ D ∪ {b} ∧ y ∈ f {v})) := by
    have hloc := greatest_bfree_translate_collision_localizes_old_point_to_singleton H V D b x f A A' I J hcover hcube hadd hA hbA hxA hgreat hA' hbA' hxA' hI hJ hIne hcoll hno
    refine ⟨hloc.1, ?_⟩
    rcases hloc.2 with hEq | hmore
    · exact Or.inl hEq
    · rcases hmore with ⟨hssub, v, hvI, y, hyA, hyNotA', hyD, hyfv⟩
      have hsubA' : A' ⊆ A := hgreat A' hA' hbA'
      have hcollI : A ∪ f I = A' ∪ f I := by
        rw [← hloc.1] at hcoll
        exact hcoll
      have hsubUnion : A ⊆ A' ∪ f I := by
        intro z hz
        have hz' : z ∈ A ∪ f I := Finset.mem_union.mpr (Or.inl hz)
        rw [hcollI] at hz'
        exact hz'
      have hres : A \ Q = A' \ Q := by
        ext z
        constructor
        · intro hz
          rw [Finset.mem_sdiff] at hz
          rcases hz with ⟨hzA, hzNotQ⟩
          rw [Finset.mem_sdiff]
          constructor
          · by_cases hzA' : z ∈ A'
            · exact hzA'
            · have hun := hsubUnion hzA
              rcases Finset.mem_union.mp hun with hmem | hf
              · exact False.elim (hzA' hmem)
              · exact False.elim (hzNotQ (hQ I hI hf))
          · exact hzNotQ
        · intro hz
          rw [Finset.mem_sdiff] at hz
          rcases hz with ⟨hzA', hzNotQ⟩
          rw [Finset.mem_sdiff]
          exact ⟨hsubA' hzA', hzNotQ⟩
      exact Or.inr ⟨hssub, hres, v, hvI, y, hyA, hyNotA', hyD, hyfv⟩
end Transferred

namespace Transferred
theorem greatest_bfree_translate_collision_rigidity_on_residual_injective_rows (H R : Finset (Finset α)) (V D Q : Finset α) (b x : α) (f : Finset α → Finset α) (A A' I J : Finset α) (hR : R ⊆ H.filter (fun B => b ∉ B ∧ x ∈ B)) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hadd : ∀ K ⊆ V, ∀ L ⊆ V, f (K ∪ L) = f K ∪ f L) (hQ : ∀ K ⊆ V, f K ⊆ Q) (hAR : A ∈ R) (hgre : ∀ B ∈ H, b ∉ B → B ⊆ A) (hA'R : A' ∈ R) (hI : I ⊆ V) (hJ : J ⊆ V) (hIne : I.Nonempty) (hcoll : A ∪ f I = A' ∪ f J) (hno : ¬ ∃ C ∈ H, ∃ C' ∈ H, x ∈ C ∧ C ⊂ C' ∧ C' \ C ⊆ D ∪ {b}) (hres : Set.InjOn (fun C : Finset α => C \ Q) ↑R) : I = J ∧ A = A' := by
    have hAf := Finset.mem_filter.mp (hR hAR)
    have hA'f := Finset.mem_filter.mp (hR hA'R)
    have hcls := greatest_bfree_translate_collision_lands_in_same_q_residual H V D Q b x f A A' I J hcover hcube hadd hQ hAf.1 hAf.2.1 hAf.2.2 hgre hA'f.1 hA'f.2.1 hA'f.2.2 hI hJ hIne hcoll hno
    rcases hcls with ⟨hIJ, hcase⟩
    refine ⟨hIJ, ?_⟩
    rcases hcase with hEq | hmore
    · exact hEq.symm
    · rcases hmore with ⟨hsub, hresEq, hrest⟩
      exact hres (Finset.mem_coe.mpr hAR) (Finset.mem_coe.mpr hA'R) hresEq
end Transferred

namespace Transferred
theorem residual_injective_translated_cube_collision_rigidity (H R : Finset (Finset α)) (V Q : Finset α) (b x : α) (f : Finset α → Finset α) (A A' I J : Finset α) (hR : R ⊆ H.filter (fun C => b ∉ C ∧ x ∈ C)) (hcover : ∀ C ∈ H, b ∈ C ↔ (C ∩ V).Nonempty) (hcube : ∀ K ⊆ V, f K ∈ H ∧ f K ∩ V = K ∧ (b ∈ f K ↔ K.Nonempty)) (hQ : ∀ K ⊆ V, f K ⊆ Q) (hA : A ∈ R) (hA' : A' ∈ R) (hI : I ⊆ V) (hJ : J ⊆ V) (hcoll : A ∪ f I = A' ∪ f J) (hres : Set.InjOn (fun C : Finset α => C \ Q) ↑R) : I = J ∧ A = A' := by
    have hAf := Finset.mem_filter.mp (hR hA)
    have hA'f := Finset.mem_filter.mp (hR hA')
    have hIQ : f I ⊆ Q := hQ I hI
    have hJQ : f J ⊆ Q := hQ J hJ
    have hleft : (A ∪ f I) \ Q = A \ Q := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        rw [Finset.mem_sdiff] at hy
        rcases hy with ⟨hyu, hyq⟩
        rw [Finset.mem_union] at hyu
        rcases hyu with hyA | hyf
        · exact Finset.mem_sdiff.mpr ⟨hyA, hyq⟩
        · exact False.elim (hyq (hIQ hyf))
      · intro hy
        rw [Finset.mem_sdiff] at hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hy.1), hy.2⟩
    have hright : (A' ∪ f J) \ Q = A' \ Q := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        rw [Finset.mem_sdiff] at hy
        rcases hy with ⟨hyu, hyq⟩
        rw [Finset.mem_union] at hyu
        rcases hyu with hyA' | hyf
        · exact Finset.mem_sdiff.mpr ⟨hyA', hyq⟩
        · exact False.elim (hyq (hJQ hyf))
      · intro hy
        rw [Finset.mem_sdiff] at hy
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hy.1), hy.2⟩
    have hresEq : A \ Q = A' \ Q := by
      calc
        A \ Q = (A ∪ f I) \ Q := hleft.symm
        _ = (A' ∪ f J) \ Q := by rw [hcoll]
        _ = A' \ Q := hright
    have hAeq : A = A' := hres (Finset.mem_coe.mpr hA) (Finset.mem_coe.mpr hA') hresEq
    have hAavoid : ∀ y, y ∈ V → y ∉ A := by
      intro y hyV hyA
      exact hAf.2.1 ((hcover A hAf.1).mpr ⟨y, Finset.mem_inter.mpr ⟨hyA, hyV⟩⟩)
    have hA'avoid : ∀ y, y ∈ V → y ∉ A' := by
      intro y hyV hyA'
      exact hA'f.2.1 ((hcover A' hA'f.1).mpr ⟨y, Finset.mem_inter.mpr ⟨hyA', hyV⟩⟩)
    have hIJ : I = J := by
      apply Finset.ext
      intro y
      constructor
      · intro hyI
        have hyV : y ∈ V := hI hyI
        have hfIinter : y ∈ f I ∩ V := by
          have hEqI : f I ∩ V = I := (hcube I hI).2.1
          rw [hEqI]
          exact hyI
        have hyfI : y ∈ f I := (Finset.mem_inter.mp hfIinter).1
        have hyu : y ∈ A ∪ f I := Finset.mem_union.mpr (Or.inr hyfI)
        rw [hcoll] at hyu
        rcases Finset.mem_union.mp hyu with hyA' | hyfJ
        · exact False.elim (hA'avoid y hyV hyA')
        · have hfJinter : y ∈ f J ∩ V := Finset.mem_inter.mpr ⟨hyfJ, hyV⟩
          have hEqJ : f J ∩ V = J := (hcube J hJ).2.1
          rw [hEqJ] at hfJinter
          exact hfJinter
      · intro hyJ
        have hyV : y ∈ V := hJ hyJ
        have hfJinter : y ∈ f J ∩ V := by
          have hEqJ : f J ∩ V = J := (hcube J hJ).2.1
          rw [hEqJ]
          exact hyJ
        have hyfJ : y ∈ f J := (Finset.mem_inter.mp hfJinter).1
        have hyu : y ∈ A' ∪ f J := Finset.mem_union.mpr (Or.inr hyfJ)
        rw [← hcoll] at hyu
        rcases Finset.mem_union.mp hyu with hyA | hyfI
        · exact False.elim (hAavoid y hyV hyA)
        · have hfIinter : y ∈ f I ∩ V := Finset.mem_inter.mpr ⟨hyfI, hyV⟩
          have hEqI : f I ∩ V = I := (hcube I hI).2.1
          rw [hEqI] at hfIinter
          exact hfIinter
    exact ⟨hIJ, hAeq⟩
end Transferred

namespace Transferred
theorem cycle_free_connected_block_terminal_trace_saturation (T : Finset α) (S R : Finset (Finset α)) (hT : T.card = 3) (hRsub : R ⊆ S) (hRne : R.Nonempty) (hRconn : ∀ A ∈ R, ∀ B ∈ R, Relation.ReflTransGen (fun X Y : Finset α => X ∈ R ∧ Y ∈ R ∧ ((X ∩ Y) \ T).Nonempty) A B) (hcycle : ¬ ∃ n : ℕ, 0 < n ∧ ∃ G : Fin (n + 2) → Finset α, ∃ x : Fin (n + 2) → α, Function.Injective G ∧ Function.Injective x ∧ G 0 = T ∧ (∀ i : Fin (n + 1), G i.succ ∈ S) ∧ ∀ i j : Fin (n + 2), x j ∈ G i ↔ j.val = i.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n + 1)) : ∃ n : ℕ, n ≤ 3 ∧ ∃ Rseq : ℕ → Finset (Finset α), ∃ Gseq : ℕ → Finset α, Rseq 0 = R ∧ (∀ k, k ≤ n → Rseq k ⊆ S ∧ (∀ A ∈ Rseq k, ∀ B ∈ Rseq k, Relation.ReflTransGen (fun X Y : Finset α => X ∈ Rseq k ∧ Y ∈ Rseq k ∧ ((X ∩ Y) \ T).Nonempty) A B) ∧ Gseq k ∈ Rseq k ∧ ∀ A ∈ Rseq k, A ∩ T ⊆ Gseq k ∩ T) ∧ (∀ k, k < n → Rseq (k + 1) ⊆ (Rseq k).filter (fun A => A ∩ T ≠ Gseq k ∩ T) ∧ (∀ A ∈ Rseq (k + 1), ∀ B ∈ (Rseq k).filter (fun A => A ∩ T ≠ Gseq k ∩ T), Relation.ReflTransGen (fun X Y : Finset α => X ∈ (Rseq k).filter (fun A => A ∩ T ≠ Gseq k ∩ T) ∧ Y ∈ (Rseq k).filter (fun A => A ∩ T ≠ Gseq k ∩ T) ∧ ((X ∩ Y) \ T).Nonempty) A B → B ∈ Rseq (k + 1)) ∧ Gseq (k + 1) ∩ T ⊂ Gseq k ∩ T) ∧ ∀ A ∈ Rseq n, A ∩ T = Gseq n ∩ T := by
    classical
    have hsepS : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ A ∈ S, ∀ B ∈ S,
        a ∈ A → b ∉ A → b ∈ B → a ∉ B →
        ¬ Relation.ReflTransGen (fun X Y : Finset α =>
          X ∈ S ∧ Y ∈ S ∧ ((X ∩ Y) \ T).Nonempty ∧
          (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) A B :=
      path_separation_of_induced_incidence_cycle_exclusion T S hcycle
    have build : ∀ m : ℕ, ∀ (R : Finset (Finset α)) (G : Finset α),
        R ⊆ S → R.Nonempty →
        (∀ A ∈ R, ∀ B ∈ R, Relation.ReflTransGen
          (fun X Y : Finset α => X ∈ R ∧ Y ∈ R ∧ ((X ∩ Y) \ T).Nonempty) A B) →
        G ∈ R → (∀ A ∈ R, A ∩ T ⊆ G ∩ T) → (G ∩ T).card = m →
        ∃ n : ℕ, n ≤ (G ∩ T).card ∧ ∃ Rseq : ℕ → Finset (Finset α),
          ∃ Gseq : ℕ → Finset α,
            Rseq 0 = R ∧ Gseq 0 = G ∧
            (∀ k, k ≤ n → Rseq k ⊆ S ∧
              (∀ A ∈ Rseq k, ∀ B ∈ Rseq k, Relation.ReflTransGen
                (fun X Y : Finset α => X ∈ Rseq k ∧ Y ∈ Rseq k ∧
                  ((X ∩ Y) \ T).Nonempty) A B) ∧
              Gseq k ∈ Rseq k ∧ ∀ A ∈ Rseq k, A ∩ T ⊆ Gseq k ∩ T) ∧
            (∀ k, k < n →
              Rseq (k + 1) ⊆ (Rseq k).filter (fun A => A ∩ T ≠ Gseq k ∩ T) ∧
              (∀ A ∈ Rseq (k + 1), ∀ B ∈ (Rseq k).filter
                (fun A => A ∩ T ≠ Gseq k ∩ T),
                Relation.ReflTransGen
                  (fun X Y : Finset α =>
                    X ∈ (Rseq k).filter (fun A => A ∩ T ≠ Gseq k ∩ T) ∧
                    Y ∈ (Rseq k).filter (fun A => A ∩ T ≠ Gseq k ∩ T) ∧
                    ((X ∩ Y) \ T).Nonempty) A B → B ∈ Rseq (k + 1)) ∧
              Gseq (k + 1) ∩ T ⊂ Gseq k ∩ T) ∧
            (∀ A ∈ Rseq n, A ∩ T = Gseq n ∩ T) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro R G hRsub hRne hRconn hG hgreat hcard
        have hsepR : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ A ∈ R, ∀ B ∈ R,
            a ∈ A → b ∉ A → b ∈ B → a ∉ B →
            ¬ Relation.ReflTransGen (fun X Y : Finset α =>
              X ∈ R ∧ Y ∈ R ∧ ((X ∩ Y) \ T).Nonempty ∧
              (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) A B := by
          intro a ha b hb hab A hA B hB haA hbA hbB haB hpath
          apply hsepS a ha b hb hab A (hRsub hA) B (hRsub hB) haA hbA hbB haB
          have hmono : ∀ {X Y : Finset α},
              Relation.ReflTransGen (fun X Y : Finset α =>
                X ∈ R ∧ Y ∈ R ∧ ((X ∩ Y) \ T).Nonempty ∧
                (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) X Y →
              Relation.ReflTransGen (fun X Y : Finset α =>
                X ∈ S ∧ Y ∈ S ∧ ((X ∩ Y) \ T).Nonempty ∧
                (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) X Y := by
            intro X Y h
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | tail hpath hstep ih =>
                exact Relation.ReflTransGen.tail ih
                  ⟨hRsub hstep.1, hRsub hstep.2.1, hstep.2.2.1,
                    hstep.2.2.2.1, hstep.2.2.2.2⟩
          exact hmono hpath
        let Q := R.filter (fun A => A ∩ T ≠ G ∩ T)
        by_cases hQne : Q.Nonempty
        · obtain ⟨A0, hA0Q⟩ := hQne
          have hQsub : Q ⊆ R := by
            intro A hA
            exact (Finset.mem_filter.mp hA).1
          let rQ : Finset α → Finset α → Prop :=
            fun X Y => X ∈ Q ∧ Y ∈ Q ∧ ((X ∩ Y) \ T).Nonempty
          let R1 : Finset (Finset α) :=
            Q.filter (fun B => Relation.ReflTransGen rQ A0 B)
          have hR1subQ : R1 ⊆ Q := by
            intro B hB
            exact (Finset.mem_filter.mp hB).1
          have hA0R1 : A0 ∈ R1 := by
            exact Finset.mem_filter.mpr ⟨hA0Q, Relation.ReflTransGen.refl⟩
          have hR1ne : R1.Nonempty := ⟨A0, hA0R1⟩
          have rQ_symm : ∀ {X Y : Finset α}, rQ X Y → rQ Y X := by
            intro X Y h
            refine ⟨h.2.1, h.1, ?_⟩
            simpa [Finset.inter_comm] using h.2.2
          have reverse_path : ∀ {X Y : Finset α},
              Relation.ReflTransGen rQ X Y → Relation.ReflTransGen rQ Y X := by
            intro X Y h
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | tail hpath hstep ih =>
                exact Relation.ReflTransGen.head (rQ_symm hstep) ih
          have trans_reach : ∀ {X Y : Finset α},
              Relation.ReflTransGen rQ X Y →
              Relation.ReflTransGen rQ A0 X →
              Relation.ReflTransGen rQ A0 Y := by
            intro X Y hpath hX
            induction hpath with
            | refl => exact hX
            | tail hpath hstep ih =>
                exact Relation.ReflTransGen.tail ih hstep
          have lift_path : ∀ {X Y : Finset α}, X ∈ R1 →
              Relation.ReflTransGen rQ X Y →
              Relation.ReflTransGen (fun X Y : Finset α =>
                X ∈ R1 ∧ Y ∈ R1 ∧ ((X ∩ Y) \ T).Nonempty) X Y := by
            intro X Y hX hpath
            have hXreach : Relation.ReflTransGen rQ A0 X :=
              (Finset.mem_filter.mp hX).2
            induction hpath with
            | refl => exact Relation.ReflTransGen.refl
            | tail hpath hstep ih =>
                rename_i Z W
                have hZreach : Relation.ReflTransGen rQ A0 Z :=
                  trans_reach hpath hXreach
                have hZR1 : Z ∈ R1 :=
                  Finset.mem_filter.mpr ⟨hstep.1, hZreach⟩
                have hWreach : Relation.ReflTransGen rQ A0 W :=
                  Relation.ReflTransGen.tail hZreach hstep
                have hWR1 : W ∈ R1 :=
                  Finset.mem_filter.mpr ⟨hstep.2.1, hWreach⟩
                exact Relation.ReflTransGen.tail ih
                  ⟨hZR1, hWR1, hstep.2.2⟩
          have hR1conn : ∀ A ∈ R1, ∀ B ∈ R1,
              Relation.ReflTransGen (fun X Y : Finset α =>
                X ∈ R1 ∧ Y ∈ R1 ∧ ((X ∩ Y) \ T).Nonempty) A B := by
            intro A hA B hB
            have hAreach : Relation.ReflTransGen rQ A0 A :=
              (Finset.mem_filter.mp hA).2
            have hBreach : Relation.ReflTransGen rQ A0 B :=
              (Finset.mem_filter.mp hB).2
            have hAtoA0 : Relation.ReflTransGen rQ A A0 :=
              reverse_path hAreach
            have hAtoA0R : Relation.ReflTransGen (fun X Y : Finset α =>
                X ∈ R1 ∧ Y ∈ R1 ∧ ((X ∩ Y) \ T).Nonempty) A A0 :=
              lift_path hA hAtoA0
            have hA0toBR : Relation.ReflTransGen (fun X Y : Finset α =>
                X ∈ R1 ∧ Y ∈ R1 ∧ ((X ∩ Y) \ T).Nonempty) A0 B :=
              lift_path hA0R1 hBreach
            exact Relation.ReflTransGen.trans hAtoA0R hA0toBR
          have hR1max : ∀ A ∈ R1, ∀ B ∈ Q,
              Relation.ReflTransGen rQ A B → B ∈ R1 := by
            intro A hA B hB hpath
            have hAreach : Relation.ReflTransGen rQ A0 A :=
              (Finset.mem_filter.mp hA).2
            have hBreach : Relation.ReflTransGen rQ A0 B :=
              trans_reach hpath hAreach
            exact Finset.mem_filter.mpr ⟨hB, hBreach⟩
          have hR1subFilter : R1 ⊆ R.filter (fun A => A ∩ T ≠ G ∩ T) := by
            intro A hA
            simpa [Q] using hR1subQ hA
          have hR1subR : R1 ⊆ R := by
            intro A hA
            exact hQsub (hR1subQ hA)
          have hR1subS : R1 ⊆ S := by
            intro A hA
            exact hRsub (hR1subR hA)
          obtain ⟨G1, hG1R1, hG1lt, hG1great⟩ :=
            strict_label_descent_after_greatest_deletion T R R1 hT hsepR
              G hG hgreat hR1subFilter hR1ne hR1conn
          have hG1cardlt : (G1 ∩ T).card < (G ∩ T).card :=
            Finset.card_lt_card hG1lt
          have hltm : (G1 ∩ T).card < m := by omega
          obtain ⟨n1, hn1card, Rtail, Gtail, hRtail0, hGtail0,
              hmainTail, hstepTail, htermTail⟩ :=
            ih (G1 ∩ T).card hltm R1 G1 hR1subS hR1ne hR1conn
              hG1R1 hG1great rfl
          let Rseq : ℕ → Finset (Finset α) := fun k =>
            match k with
            | 0 => R
            | j + 1 => Rtail j
          let Gseq : ℕ → Finset α := fun k =>
            match k with
            | 0 => G
            | j + 1 => Gtail j
          have hmain : ∀ k, k ≤ n1 + 1 → Rseq k ⊆ S ∧
              (∀ A ∈ Rseq k, ∀ B ∈ Rseq k, Relation.ReflTransGen
                (fun X Y : Finset α => X ∈ Rseq k ∧ Y ∈ Rseq k ∧
                  ((X ∩ Y) \ T).Nonempty) A B) ∧
              Gseq k ∈ Rseq k ∧ ∀ A ∈ Rseq k, A ∩ T ⊆ Gseq k ∩ T := by
            intro k hk
            cases k with
            | zero => exact ⟨hRsub, hRconn, hG, hgreat⟩
            | succ j =>
                have hj : j ≤ n1 := by omega
                simpa [Rseq, Gseq] using hmainTail j hj
          have hstep : ∀ k, k < n1 + 1 →
              Rseq (k + 1) ⊆ (Rseq k).filter (fun A => A ∩ T ≠ Gseq k ∩ T) ∧
              (∀ A ∈ Rseq (k + 1), ∀ B ∈ (Rseq k).filter
                (fun A => A ∩ T ≠ Gseq k ∩ T),
                Relation.ReflTransGen
                  (fun X Y : Finset α =>
                    X ∈ (Rseq k).filter (fun A => A ∩ T ≠ Gseq k ∩ T) ∧
                    Y ∈ (Rseq k).filter (fun A => A ∩ T ≠ Gseq k ∩ T) ∧
                    ((X ∩ Y) \ T).Nonempty) A B → B ∈ Rseq (k + 1)) ∧
              Gseq (k + 1) ∩ T ⊂ Gseq k ∩ T := by
            intro k hk
            cases k with
            | zero =>
                refine ⟨?_, ?_, ?_⟩
                · intro A hA
                  have hA1 : A ∈ R1 := by simpa [Rseq, hRtail0] using hA
                  exact hR1subFilter hA1
                · intro A hA B hB hpath
                  have hA1 : A ∈ R1 := by simpa [Rseq, hRtail0] using hA
                  have hBQ : B ∈ Q := by simpa [Q, Rseq, Gseq] using hB
                  have hpathQ : Relation.ReflTransGen rQ A B := by
                    simpa [rQ, Q, Rseq, Gseq] using hpath
                  have hB1 : B ∈ R1 := hR1max A hA1 B hBQ hpathQ
                  simpa [Rseq, hRtail0] using hB1
                · simpa [Gseq, hGtail0] using hG1lt
            | succ j =>
                have hj : j < n1 := by omega
                simpa [Rseq, Gseq] using hstepTail j hj
          have hterm : ∀ A ∈ Rseq (n1 + 1), A ∩ T = Gseq (n1 + 1) ∩ T := by
            intro A hA
            have hA' : A ∈ Rtail n1 := by simpa [Rseq] using hA
            have h := htermTail A hA'
            simpa [Gseq] using h
          have hncard : n1 + 1 ≤ (G ∩ T).card := by omega
          refine ⟨n1 + 1, hncard, Rseq, Gseq, rfl, rfl, ?_, ?_, ?_⟩
          · exact hmain
          · exact hstep
          · exact hterm
        · have hterm : ∀ A ∈ R, A ∩ T = G ∩ T := by
            intro A hA
            by_contra hne
            have hAQ : A ∈ Q := Finset.mem_filter.mpr ⟨hA, hne⟩
            exact hQne ⟨A, hAQ⟩
          refine ⟨0, Nat.zero_le (G ∩ T).card, fun _ => R, fun _ => G,
            rfl, rfl, ?_, ?_, ?_⟩
          · intro k hk
            have hk0 : k = 0 := by omega
            subst k
            exact ⟨hRsub, hRconn, hG, hgreat⟩
          · intro k hk
            exact (Nat.not_lt_zero k hk).elim
          · intro A hA
            exact hterm A hA
    obtain ⟨G0, hG0R, hG0great⟩ :=
      hereditary_greatest_triple_label_of_cycle_exclusion T S hT hcycle
        R hRsub hRne hRconn
    obtain ⟨n0, hn0card, Rseq, Gseq, hR0, hG0, hmain, hstep, hterm⟩ :=
      build (G0 ∩ T).card R G0 hRsub hRne hRconn hG0R hG0great rfl
    have hcardle : (G0 ∩ T).card ≤ 3 := by
      calc (G0 ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        _ = 3 := hT
    have hn3 : n0 ≤ 3 := by omega
    exact ⟨n0, hn3, Rseq, Gseq, hR0, hmain, hstep, hterm⟩
end Transferred

namespace Transferred
theorem nonwinner_triple_forces_outside_row_missing_point (F : Finset (Finset α)) (T : Finset α) (hc : UC F) (hT : T ∈ F) (hcard : T.card = 3) (hnowin : ¬ Winner F) : ∃ A ∈ F, (A \ T).Nonempty ∧ A ∩ T ≠ T := by
    classical
    by_contra hmissing
    let G : Finset (Finset α) := F.filter (fun A => A ⊆ T)
    let H : Finset (Finset α) := F.filter (fun A => ¬ A ⊆ T)
    have hTG : T ∈ G := Finset.mem_filter.mpr ⟨hT, by intro a ha; exact ha⟩
    have hGuc : UC G := by
      intro A hA B hB
      have hA' := Finset.mem_filter.mp hA
      have hB' := Finset.mem_filter.mp hB
      exact Finset.mem_filter.mpr ⟨hc A hA'.1 B hB'.1, Finset.union_subset hA'.2 hB'.2⟩
    have hsmall : ∃ x ∈ T, Abundant G x := by
      by_cases hsingle : ∃ x, ({x} : Finset α) ∈ G
      · obtain ⟨x, hx⟩ := hsingle
        have hsub : ({x} : Finset α) ⊆ T := (Finset.mem_filter.mp hx).2
        have hxT : x ∈ T := hsub (by simp)
        have hAb : Abundant G x := singleton_abundant G hGuc x hx
        exact ⟨x, hxT, hAb⟩
      · by_cases hpair : ∃ x y, x ≠ y ∧ ({x, y} : Finset α) ∈ G
        · obtain ⟨x, y, hxy, hmem⟩ := hpair
          have hsub : ({x, y} : Finset α) ⊆ T := (Finset.mem_filter.mp hmem).2
          have hxT : x ∈ T := hsub (by simp)
          have hyT : y ∈ T := hsub (by simp)
          have hAb := pair_abundant G hGuc x y hxy hmem
          cases hAb with
          | inl hAbx => exact ⟨x, hxT, hAbx⟩
          | inr hAby => exact ⟨y, hyT, hAby⟩
        · have hTpos : 0 < T.card := by omega
          obtain ⟨x, hxT⟩ := Finset.card_pos.mp hTpos
          have hfreqpos : 0 < freq G x := by
            show 0 < (G.filter fun A => x ∈ A).card
            exact Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTG, hxT⟩⟩
          have hGsub : G ⊆ ({∅, T} : Finset (Finset α)) := by
            intro A hA
            have hparts := Finset.mem_filter.mp hA
            have hAsubT : A ⊆ T := hparts.2
            by_cases hAempty : A = ∅
            · rw [hAempty]
              simp
            · have hAT : A = T := by
                by_contra hAT
                have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
                have hApos : 0 < A.card := Finset.card_pos.mpr hAne
                have hssub : A ⊂ T := lt_of_le_of_ne hAsubT hAT
                have hcardlt : A.card < T.card := Finset.card_lt_card hssub
                have hcases : A.card = 1 ∨ A.card = 2 := by omega
                rcases hcases with h1 | h2
                · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
                  exact hsingle ⟨a, ha ▸ hA⟩
                · obtain ⟨a, b, hab, habA⟩ := Finset.card_eq_two.mp h2
                  exact hpair ⟨a, b, hab, habA ▸ hA⟩
              rw [hAT]
              simp
          have hGcard : G.card ≤ 2 := by
            have hle : G.card ≤ ({∅, T} : Finset (Finset α)).card := Finset.card_le_card hGsub
            have hpaircard : ({∅, T} : Finset (Finset α)).card ≤ 2 := by
              have h := Finset.card_insert_le (∅ : Finset α) ({T} : Finset (Finset α))
              simpa using h
            omega
          have hAbG : Abundant G x := by
            show G.card ≤ 2 * freq G x
            omega
          exact ⟨x, hxT, hAbG⟩
    obtain ⟨x, hxT, hGAb⟩ := hsmall
    have hHx : ∀ A ∈ H, x ∈ A := by
      intro A hAH
      have hparts := Finset.mem_filter.mp hAH
      have hAF : A ∈ F := hparts.1
      have hAnot : ¬ A ⊆ T := hparts.2
      have hdiff : (A \ T).Nonempty := by
        by_contra hnd
        apply hAnot
        intro a haA
        by_contra haT
        exact hnd ⟨a, Finset.mem_sdiff.mpr ⟨haA, haT⟩⟩
      have hEq : A ∩ T = T := by
        by_contra hne
        exact hmissing ⟨A, hAF, hdiff, hne⟩
      have hxAT : x ∈ A ∩ T := by
        rw [hEq]
        exact hxT
      exact (Finset.mem_inter.mp hxAT).1
    have hGunionH : G ∪ H = F := by
      ext A
      constructor
      · intro hA
        rcases Finset.mem_union.mp hA with hAG | hAH
        · exact (Finset.mem_filter.mp hAG).1
        · exact (Finset.mem_filter.mp hAH).1
      · intro hAF
        by_cases hsub : A ⊆ T
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hAF, hsub⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hAF, hsub⟩))
    have hdisjGH : Disjoint G H := by
      rw [Finset.disjoint_left]
      intro A hAG hAH
      have hsub := (Finset.mem_filter.mp hAG).2
      have hnot := (Finset.mem_filter.mp hAH).2
      exact hnot hsub
    have hFcard : G.card + H.card = F.card := by
      have h := Finset.card_union_of_disjoint hdisjGH
      rw [hGunionH] at h
      exact h.symm
    let Pfun : Finset α → Prop := fun A => x ∈ A
    have hunionP : (G.filter Pfun) ∪ H = F.filter Pfun := by
      ext A
      constructor
      · intro hA
        rcases Finset.mem_union.mp hA with hAGP | hAH
        · have h1 := Finset.mem_filter.mp hAGP
          have hGmem := h1.1
          have hx := h1.2
          have hFmem := (Finset.mem_filter.mp hGmem).1
          exact Finset.mem_filter.mpr ⟨hFmem, hx⟩
        · have hFmem := (Finset.mem_filter.mp hAH).1
          exact Finset.mem_filter.mpr ⟨hFmem, hHx A hAH⟩
      · intro hA
        have hparts := Finset.mem_filter.mp hA
        have hAF := hparts.1
        have hx := hparts.2
        by_cases hsub : A ⊆ T
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAF, hsub⟩, hx⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hAF, hsub⟩))
    have hdisjP : Disjoint (G.filter Pfun) H := by
      rw [Finset.disjoint_left]
      intro A hAGP hAH
      have hAG : A ∈ G := (Finset.mem_filter.mp hAGP).1
      have hsub := (Finset.mem_filter.mp hAG).2
      have hnot := (Finset.mem_filter.mp hAH).2
      exact hnot hsub
    have hfreq_part : freq F x = freq G x + H.card := by
      have h := Finset.card_union_of_disjoint hdisjP
      rw [hunionP] at h
      simpa [freq, Pfun] using h
    have hFab : Abundant F x := by
      show F.card ≤ 2 * freq F x
      have hGbound : G.card ≤ 2 * freq G x := hGAb
      calc
        F.card = G.card + H.card := hFcard.symm
        _ ≤ 2 * freq G x + H.card := by omega
        _ ≤ 2 * freq G x + 2 * H.card := by omega
        _ = 2 * (freq G x + H.card) := by omega
        _ = 2 * freq F x := by rw [hfreq_part]
    exact hnowin ⟨x, hFab⟩
end Transferred

namespace Transferred
theorem cycle_free_outside_block_full_trace_max_and_nonfull_residual (F : Finset (Finset α)) (T : Finset α) (hc : UC F) (hT : T ∈ F) (hcard : T.card = 3) (hcycle : ¬ ∃ n : ℕ, 0 < n ∧ ∃ H : Fin (n + 2) → Finset α, ∃ x : Fin (n + 2) → α, Function.Injective H ∧ Function.Injective x ∧ H 0 = T ∧ (∀ i : Fin (n + 1), H i.succ ∈ F) ∧ ∀ i j : Fin (n + 2), x j ∈ H i ↔ j.val = i.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n + 1)) (hnowin : ¬ Winner F) : ∃ G ∈ F, (G \ T).Nonempty ∧ G ∩ T = T ∧ (∀ A ∈ F, (A \ T).Nonempty → A ∩ T ⊆ G ∩ T) ∧ (∃ A ∈ F, (A \ T).Nonempty ∧ A ∩ T ≠ G ∩ T) := by
    obtain ⟨A, hAF, hAout, hAne⟩ := nonwinner_triple_forces_outside_row_missing_point F T hc hT hcard hnowin
    let G := A ∪ T
    have hGF : G ∈ F := hc A hAF T hT
    have hGout : (G \ T).Nonempty := by
      obtain ⟨x, hx⟩ := hAout
      have hx' : x ∈ A ∧ x ∉ T := Finset.mem_sdiff.mp hx
      refine ⟨x, ?_⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hx'.1), hx'.2⟩
    have hGinter : G ∩ T = T := by
      ext x
      constructor
      · intro hx
        exact (Finset.mem_inter.mp hx).2
      · intro hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hx), hx⟩
    have hmax : ∀ B ∈ F, (B \ T).Nonempty → B ∩ T ⊆ G ∩ T := by
      intro B hBF hBout x hx
      rw [hGinter]
      exact (Finset.mem_inter.mp hx).2
    have hres : ∃ B ∈ F, (B \ T).Nonempty ∧ B ∩ T ≠ G ∩ T := by
      refine ⟨A, hAF, hAout, ?_⟩
      rw [hGinter]
      exact hAne
    exact ⟨G, hGF, hGout, hGinter, hmax, hres⟩
end Transferred

namespace Transferred
theorem residual_trace_class_has_maximal_neutral_component {α : Type} [DecidableEq α] (S : Finset (Finset α)) (T G A : Finset α) (hA : A ∈ S) (hAneq : A ∩ T ≠ G ∩ T) : ∃ R : Finset (Finset α), R ⊆ S.filter (fun B => B ∩ T ≠ G ∩ T) ∧ A ∈ R ∧ (∀ B ∈ R, ∀ C ∈ R, Relation.ReflTransGen (fun X Y : Finset α => X ∈ R ∧ Y ∈ R ∧ ((X ∩ Y) \ T).Nonempty) B C) ∧ (∀ B ∈ R, ∀ C ∈ S, C ∩ T ≠ G ∩ T → ((B ∩ C) \ T).Nonempty → C ∈ R) := by
    classical
    let U : Finset (Finset α) := S.filter (fun B => B ∩ T ≠ G ∩ T)
    let E : Finset α → Finset α → Prop := fun X Y => X ∈ U ∧ Y ∈ U ∧ ((X ∩ Y) \ T).Nonempty
    let R : Finset (Finset α) := U.filter (fun C => Relation.ReflTransGen E A C)
    let rR : Finset α → Finset α → Prop := fun X Y => X ∈ R ∧ Y ∈ R ∧ ((X ∩ Y) \ T).Nonempty
    have hAU : A ∈ U := Finset.mem_filter.mpr ⟨hA, hAneq⟩
    have hAR : A ∈ R := Finset.mem_filter.mpr ⟨hAU, Relation.ReflTransGen.refl⟩
    have hclosed : ∀ X Y : Finset α, X ∈ R → E X Y → Y ∈ R := by
      intro X Y hX hXY
      have hXR : Relation.ReflTransGen E A X := (Finset.mem_filter.mp hX).2
      have hYU : Y ∈ U := hXY.2.1
      have hYpath : Relation.ReflTransGen E A Y := hXR.trans (Relation.ReflTransGen.single hXY)
      exact Finset.mem_filter.mpr ⟨hYU, hYpath⟩
    have hlift : ∀ Y : Finset α, Relation.ReflTransGen E A Y → Relation.ReflTransGen rR A Y := by
      intro Y hY
      induction hY with
      | refl => exact Relation.ReflTransGen.refl
      | tail hpath hstep ih =>
          exact ih.trans (Relation.ReflTransGen.single
            ⟨Finset.mem_filter.mpr ⟨hstep.1, hpath⟩,
             Finset.mem_filter.mpr ⟨hstep.2.1, hpath.trans (Relation.ReflTransGen.single hstep)⟩,
             hstep.2.2⟩)
    have hsymm : ∀ {X Y : Finset α}, Relation.ReflTransGen rR X Y → Relation.ReflTransGen rR Y X := by
      intro X Y hXY
      induction hXY with
      | refl => exact Relation.ReflTransGen.refl
      | tail hpath hstep ih =>
          exact (Relation.ReflTransGen.single
            ⟨hstep.2.1, hstep.1, by
              rw [Finset.inter_comm]
              exact hstep.2.2⟩).trans ih
    have hRsub : R ⊆ S.filter (fun B => B ∩ T ≠ G ∩ T) := by
      intro X hX
      exact (Finset.mem_filter.mp hX).1
    have hconn : ∀ B ∈ R, ∀ C ∈ R, Relation.ReflTransGen rR B C := by
      intro B hB C hC
      have hBpath : Relation.ReflTransGen E A B := (Finset.mem_filter.mp hB).2
      have hCpath : Relation.ReflTransGen E A C := (Finset.mem_filter.mp hC).2
      have hAB : Relation.ReflTransGen rR A B := hlift B hBpath
      have hAC : Relation.ReflTransGen rR A C := hlift C hCpath
      have hBA : Relation.ReflTransGen rR B A := hsymm hAB
      exact hBA.trans hAC
    have hmax : ∀ B ∈ R, ∀ C ∈ S, C ∩ T ≠ G ∩ T → ((B ∩ C) \ T).Nonempty → C ∈ R := by
      intro B hB C hCS hCneq hoverlap
      have hBU : B ∈ U := (Finset.mem_filter.mp hB).1
      have hCU : C ∈ U := Finset.mem_filter.mpr ⟨hCS, hCneq⟩
      have hBC : E B C := ⟨hBU, hCU, hoverlap⟩
      exact hclosed B C hB hBC
    exact ⟨R, hRsub, hAR, hconn, hmax⟩
end Transferred

namespace Transferred
theorem maximal_avoiders_share_outside_triple_witness (F : Finset (Finset α)) (T Ma Mb : Finset α) (a b : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hno : ¬ Winner F) (hMa : Ma ∈ F) (haMa : a ∈ Ma) (hbMa : b ∉ Ma) (hmaxMa : ∀ C ∈ F, b ∉ C → C ⊆ Ma) (hMb : Mb ∈ F) (hbMb : b ∈ Mb) (haMb : a ∉ Mb) (hmaxMb : ∀ C ∈ F, a ∉ C → C ⊆ Mb) : ((Ma ∩ Mb) \ T).Nonempty := by
    by_contra h
    have hsub : Ma ∩ Mb ⊆ T := by
      intro x hx
      by_contra hxT
      apply h
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxT⟩⟩
    have hzero : ∀ C ∈ F, a ∉ C → b ∉ C → C = ∅ := by
      intro C hC haC hbC
      have hCma : C ⊆ Ma := hmaxMa C hC hbC
      have hCmb : C ⊆ Mb := hmaxMb C hC haC
      have hCinter : C ⊆ Ma ∩ Mb := by
        intro x hx
        exact Finset.mem_inter.mpr ⟨hCma hx, hCmb hx⟩
      have hCT : C ⊆ T := by
        intro x hx
        exact hsub (hCinter hx)
      have hbErase : b ∈ T.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
      have hcard1 : (T.erase a).card = 2 := by
        rw [Finset.card_erase_of_mem ha, hTcard]
      have hcard2 : ((T.erase a).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hbErase, hcard1]
      have hCsub : C ⊆ (T.erase a).erase b := by
        intro x hx
        have hxT : x ∈ T := hCT hx
        have hxa : x ≠ a := by
          intro hxa
          exact haC (hxa ▸ hx)
        have hxb : x ≠ b := by
          intro hxb
          exact hbC (hxb ▸ hx)
        exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hxT⟩⟩
      have hCcard : C.card ≤ 1 := by
        calc
          C.card ≤ ((T.erase a).erase b).card := Finset.card_le_card hCsub
          _ = 1 := hcard2
      by_contra hCne
      have hnon : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCne
      have hpos : 0 < C.card := Finset.card_pos.mpr hnon
      have hcardEq : C.card = 1 := by
        omega
      obtain ⟨x, hxEq⟩ := Finset.card_eq_one.mp hcardEq
      rw [hxEq] at hC
      have hxAb : Abundant F x := singleton_abundant F hc x hC
      exact hno ⟨x, hxAb⟩
    let A : Finset (Finset α) := F.filter (fun C => a ∈ C)
    let B : Finset (Finset α) := F.filter (fun C => b ∈ C)
    have hFsub : F ⊆ (A ∪ B) ∪ {∅} := by
      intro C hC
      by_cases haC : a ∈ C
      · have hCA : C ∈ A := Finset.mem_filter.mpr ⟨hC, haC⟩
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hCA)))
      · by_cases hbC : b ∈ C
        · have hCB : C ∈ B := Finset.mem_filter.mpr ⟨hC, hbC⟩
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hCB)))
        · have hC0 : C = ∅ := hzero C hC haC hbC
          have hCs : C ∈ ({∅} : Finset (Finset α)) := Finset.mem_singleton.mpr hC0
          exact Finset.mem_union.mpr (Or.inr hCs)
    have hdisj : Disjoint (A ∪ B) ({∅} : Finset (Finset α)) := by
      rw [Finset.disjoint_left]
      intro C hC hCs
      have hC0 : C = ∅ := Finset.mem_singleton.mp hCs
      subst C
      have hnotA : (∅ : Finset α) ∉ A := by
        simp [A]
      have hnotB : (∅ : Finset α) ∉ B := by
        simp [B]
      rcases Finset.mem_union.mp hC with hCA | hCB
      · exact hnotA hCA
      · exact hnotB hCB
    have hTinter : T ∈ A ∩ B := by
      refine Finset.mem_inter.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨hT, ha⟩
      · exact Finset.mem_filter.mpr ⟨hT, hb⟩
    have hinter_pos : 0 < (A ∩ B).card := Finset.card_pos.mpr ⟨T, hTinter⟩
    have hinter_le_A : (A ∩ B).card ≤ A.card := by
      apply Finset.card_le_card
      intro C hC
      exact (Finset.mem_inter.mp hC).1
    have hsum : F.card ≤ freq F a + freq F b := by
      have hle := Finset.card_le_card hFsub
      have hsingle : ({∅} : Finset (Finset α)).card = 1 := by
        simp
      have hcardOuter : ((A ∪ B) ∪ {∅}).card = (A ∪ B).card + 1 := by
        rw [Finset.card_union_of_disjoint hdisj, hsingle]
      have hcardAB : (A ∪ B).card = A.card + B.card - (A ∩ B).card := Finset.card_union A B
      have hA : A.card = freq F a := rfl
      have hB : B.card = freq F b := rfl
      omega
    have hna : ¬ Abundant F a := fun h => hno ⟨a, h⟩
    have hnb : ¬ Abundant F b := fun h => hno ⟨b, h⟩
    have haLt : 2 * freq F a < F.card := not_le.mp hna
    have hbLt : 2 * freq F b < F.card := not_le.mp hnb
    omega
end Transferred

namespace Transferred
theorem support_comparability_of_no_triple_anchor_cycle (F : Finset (Finset α)) (T : Finset α) (a b : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hno : ¬ Winner F) (hcycle : ¬ ∃ n : ℕ, 0 < n ∧ ∃ G : Fin (n + 2) → Finset α, ∃ x : Fin (n + 2) → α, Function.Injective G ∧ Function.Injective x ∧ G 0 = T ∧ (∀ i : Fin (n + 1), G i.succ ∈ F) ∧ ∀ i j : Fin (n + 2), x j ∈ G i ↔ j.val = i.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n + 1)) : (∀ A ∈ F, a ∈ A → b ∈ A) ∨ (∀ B ∈ F, b ∈ B → a ∈ B) := by
    by_contra hnot
    have hexA : ∃ A ∈ F, a ∈ A ∧ b ∉ A := by
      by_contra h
      apply hnot
      left
      intro A hA haA
      by_contra hbA
      exact h ⟨A, hA, haA, hbA⟩
    have hexB : ∃ B ∈ F, b ∈ B ∧ a ∉ B := by
      by_contra h
      apply hnot
      right
      intro B hB hbB
      by_contra haB
      exact h ⟨B, hB, hbB, haB⟩
    obtain ⟨A, hAF, haA, hbA⟩ := hexA
    obtain ⟨B, hBF, hbB, haB⟩ := hexB
    have union_avoiding : ∀ (s : Finset (Finset α)) (x : α), s ⊆ F → s.Nonempty → (∀ C ∈ s, x ∉ C) → ∃ M ∈ F, (∀ C ∈ s, C ⊆ M) ∧ x ∉ M := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro x hsub hne havoid
          rcases hne with ⟨C, hC⟩
          simp at hC
      | insert C s hCnot ih =>
          intro x hsub hne havoid
          have hCF : C ∈ F := hsub (Finset.mem_insert_self C s)
          have hCx : x ∉ C := havoid C (Finset.mem_insert_self C s)
          by_cases hs : s.Nonempty
          · have hsubs : s ⊆ F := by
              intro D hD
              exact hsub (Finset.mem_insert_of_mem hD)
            have havoids : ∀ D ∈ s, x ∉ D := by
              intro D hD
              exact havoid D (Finset.mem_insert_of_mem hD)
            obtain ⟨M, hMF, hMcover, hxM⟩ := ih x hsubs hs havoids
            refine ⟨M ∪ C, hc M hMF C hCF, ?_, ?_⟩
            · intro D hD
              rcases Finset.mem_insert.mp hD with rfl | hDs
              · intro y hy
                exact Finset.mem_union.mpr (Or.inr hy)
              · intro y hy
                exact Finset.mem_union.mpr (Or.inl (hMcover D hDs hy))
            · intro hx
              rcases Finset.mem_union.mp hx with hxM' | hxC
              · exact hxM hxM'
              · exact hCx hxC
          · refine ⟨C, hCF, ?_, hCx⟩
            intro D hD
            rcases Finset.mem_insert.mp hD with rfl | hDs
            · exact Finset.Subset.rfl
            · exact False.elim (hs ⟨D, hDs⟩)
    have hfilterA_ne : (F.filter (fun C => b ∉ C)).Nonempty :=
      ⟨A, Finset.mem_filter.mpr ⟨hAF, hbA⟩⟩
    obtain ⟨Ma, hMaF, hMaCover, hbMa⟩ :=
      union_avoiding (F.filter (fun C => b ∉ C)) b
        (by
          intro C hC
          exact (Finset.mem_filter.mp hC).1)
        hfilterA_ne
        (by
          intro C hC
          exact (Finset.mem_filter.mp hC).2)
    have haMa : a ∈ Ma := hMaCover A (Finset.mem_filter.mpr ⟨hAF, hbA⟩) haA
    have hmaxMa : ∀ C ∈ F, b ∉ C → C ⊆ Ma := by
      intro C hCF hbC
      exact hMaCover C (Finset.mem_filter.mpr ⟨hCF, hbC⟩)
    have hfilterB_ne : (F.filter (fun C => a ∉ C)).Nonempty :=
      ⟨B, Finset.mem_filter.mpr ⟨hBF, haB⟩⟩
    obtain ⟨Mb, hMbF, hMbCover, haMb⟩ :=
      union_avoiding (F.filter (fun C => a ∉ C)) a
        (by
          intro C hC
          exact (Finset.mem_filter.mp hC).1)
        hfilterB_ne
        (by
          intro C hC
          exact (Finset.mem_filter.mp hC).2)
    have hbMb : b ∈ Mb := hMbCover B (Finset.mem_filter.mpr ⟨hBF, haB⟩) hbB
    have hmaxMb : ∀ C ∈ F, a ∉ C → C ⊆ Mb := by
      intro C hCF haC
      exact hMbCover C (Finset.mem_filter.mpr ⟨hCF, haC⟩)
    have hshared : ((Ma ∩ Mb) \ T).Nonempty :=
      maximal_avoiders_share_outside_triple_witness F T Ma Mb a b hc hT hTcard ha hb hab hno hMaF haMa hbMa hmaxMa hMbF hbMb haMb hmaxMb
    let p : ℕ → Finset α := fun k => if k = 0 then Ma else Mb
    have hp0 : p 0 = Ma := by simp [p]
    have hp1 : p 1 = Mb := by simp [p]
    have ha0 : a ∈ p 0 := by
      rw [hp0]
      exact haMa
    have hb1 : b ∈ p 1 := by
      rw [hp1]
      exact hbMb
    have hedge : ∀ k < 1, p k ∈ F ∧ p (k + 1) ∈ F ∧ ((p k ∩ p (k + 1)) \ T).Nonempty ∧ b ∉ p k ∧ a ∉ p (k + 1) := by
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      have hp01 : p (0 + 1) = Mb := by
        simpa using hp1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hp0]
        exact hMaF
      · rw [hp01]
        exact hMbF
      · rw [hp0, hp01]
        exact hshared
      · rw [hp0]
        exact hbMa
      · rw [hp01]
        exact haMb
    have hchord : ∀ i j : ℕ, i + 1 < j → j ≤ 1 → ((p i ∩ p j) \ T) = ∅ := by
      intro i j hij hj
      omega
    obtain ⟨G, x, hGinj, hxinj, hG0, hx0, hxlast, hGrow, hinc⟩ :=
      induced_incidence_cycle_of_chordless_neutral_path T F a b ha hb hab p 1 (by omega) ha0 hb1 hedge hchord
    apply hcycle
    refine ⟨1, by omega, G, x, hGinj, hxinj, hG0, ?_, ?_⟩
    · intro i
      exact (hGrow i).2
    · exact hinc
end Transferred

namespace Transferred
theorem comparable_support_forces_b_containing_erasure_collision (F : Finset (Finset α)) (T : Finset α) (a b : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hno : ¬ Winner F) (hsupp : ∀ A ∈ F, a ∈ A → b ∈ A) : ∃ A ∈ F, a ∈ A ∧ b ∈ A ∧ A.erase a ∈ F := by
    by_contra hgoal
    let E : Finset (Finset α) := F.filter (fun A => a ∈ A)
    let G : Finset (Finset α) := (F \ E) ∪ E.image (fun A => A.erase a)
    have hnoColl : ∀ A ∈ E, A.erase a ∉ F := by
      intro A hAE hAerase
      have hAF : A ∈ F := (Finset.mem_filter.mp hAE).1
      have haA : a ∈ A := (Finset.mem_filter.mp hAE).2
      have hbA : b ∈ A := hsupp A hAF haA
      exact hgoal ⟨A, hAF, haA, hbA, hAerase⟩
    have hcG : UC G := by
      intro X hXG Y hYG
      dsimp [G] at hXG hYG ⊢
      have hcross : ∀ X Y : Finset α, X ∈ F \ E → Y ∈ E.image (fun A => A.erase a) → X ∪ Y ∈ (F \ E) ∪ E.image (fun A => A.erase a) := by
        intro X Y hXFE hYI
        have hXF : X ∈ F := (Finset.mem_sdiff.mp hXFE).1
        have hXa : a ∉ X := by
          intro haX
          exact (Finset.mem_sdiff.mp hXFE).2 (Finset.mem_filter.mpr ⟨hXF, haX⟩)
        rcases Finset.mem_image.mp hYI with ⟨B, hBE, hBeq⟩
        have hBF : B ∈ F := (Finset.mem_filter.mp hBE).1
        have haB : a ∈ B := (Finset.mem_filter.mp hBE).2
        have hUBF : X ∪ B ∈ F := hc X hXF B hBF
        have hUBE : X ∪ B ∈ E := Finset.mem_filter.mpr ⟨hUBF, Finset.mem_union.mpr (Or.inr haB)⟩
        have hEq : X ∪ Y = (X ∪ B).erase a := by
          rw [← hBeq]
          ext y
          constructor
          · intro hy
            rcases Finset.mem_union.mp hy with hyX | hyY
            · have hya : y ≠ a := by
                intro hya
                exact hXa (hya ▸ hyX)
              exact Finset.mem_erase.mpr ⟨hya, Finset.mem_union.mpr (Or.inl hyX)⟩
            · have hyEr := Finset.mem_erase.mp hyY
              exact Finset.mem_erase.mpr ⟨hyEr.1, Finset.mem_union.mpr (Or.inr hyEr.2)⟩
          · intro hy
            rcases Finset.mem_erase.mp hy with ⟨hya, hyUB⟩
            rcases Finset.mem_union.mp hyUB with hyX | hyB
            · exact Finset.mem_union.mpr (Or.inl hyX)
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hya, hyB⟩))
        have hmemI : (X ∪ B).erase a ∈ E.image (fun A => A.erase a) := Finset.mem_image.mpr ⟨X ∪ B, hUBE, rfl⟩
        rw [hEq]
        exact Finset.mem_union.mpr (Or.inr hmemI)
      have himage : ∀ X Y : Finset α, X ∈ E.image (fun A => A.erase a) → Y ∈ E.image (fun A => A.erase a) → X ∪ Y ∈ (F \ E) ∪ E.image (fun A => A.erase a) := by
        intro X Y hXI hYI
        rcases Finset.mem_image.mp hXI with ⟨A, hAE, hAeq⟩
        rcases Finset.mem_image.mp hYI with ⟨B, hBE, hBeq⟩
        have hAF : A ∈ F := (Finset.mem_filter.mp hAE).1
        have hBF : B ∈ F := (Finset.mem_filter.mp hBE).1
        have haA : a ∈ A := (Finset.mem_filter.mp hAE).2
        have hABF : A ∪ B ∈ F := hc A hAF B hBF
        have hABE : A ∪ B ∈ E := Finset.mem_filter.mpr ⟨hABF, Finset.mem_union.mpr (Or.inl haA)⟩
        have hEq : X ∪ Y = (A ∪ B).erase a := by
          rw [← hAeq, ← hBeq]
          ext y
          constructor
          · intro hy
            rcases Finset.mem_union.mp hy with hyA | hyB
            · have h := Finset.mem_erase.mp hyA
              exact Finset.mem_erase.mpr ⟨h.1, Finset.mem_union.mpr (Or.inl h.2)⟩
            · have h := Finset.mem_erase.mp hyB
              exact Finset.mem_erase.mpr ⟨h.1, Finset.mem_union.mpr (Or.inr h.2)⟩
          · intro hy
            rcases Finset.mem_erase.mp hy with ⟨hya, hyAB⟩
            rcases Finset.mem_union.mp hyAB with hyA | hyB
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hya, hyA⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hya, hyB⟩))
        have hmemI : (A ∪ B).erase a ∈ E.image (fun A => A.erase a) := Finset.mem_image.mpr ⟨A ∪ B, hABE, rfl⟩
        rw [hEq]
        exact Finset.mem_union.mpr (Or.inr hmemI)
      rcases Finset.mem_union.mp hXG with hXleft | hXright
      · rcases Finset.mem_union.mp hYG with hYleft | hYright
        · have hXF : X ∈ F := (Finset.mem_sdiff.mp hXleft).1
          have hYF : Y ∈ F := (Finset.mem_sdiff.mp hYleft).1
          have hUF : X ∪ Y ∈ F := hc X hXF Y hYF
          have hUnotE : X ∪ Y ∉ E := by
            intro hUE
            have haU : a ∈ X ∪ Y := (Finset.mem_filter.mp hUE).2
            rcases Finset.mem_union.mp haU with haX | haY
            · exact (Finset.mem_sdiff.mp hXleft).2 (Finset.mem_filter.mpr ⟨hXF, haX⟩)
            · exact (Finset.mem_sdiff.mp hYleft).2 (Finset.mem_filter.mpr ⟨hYF, haY⟩)
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hUF, hUnotE⟩))
        · exact hcross X Y hXleft hYright
      · rcases Finset.mem_union.mp hYG with hYleft | hYright
        · rw [Finset.union_comm X Y]
          exact hcross Y X hYleft hXright
        · exact himage X Y hXright hYright
    have hEsub : E ⊆ F.filter (fun A => a ∈ A) := by
      intro A hA
      exact hA
    have hcardG : G.card = F.card := by
      dsimp [G]
      exact (selective_erasure_card_iff_no_collision F E a hEsub).mpr hnoColl
    have hfreq : ∀ z : α, z ≠ a → freq G z = freq F z := by
      intro z hza
      have hdisj_filter : Disjoint ((F \ E).filter (fun A => z ∈ A)) ((E.image (fun A => A.erase a)).filter (fun A => z ∈ A)) := by
        rw [Finset.disjoint_left]
        intro X hX1 hX2
        have hXleft : X ∈ F \ E := (Finset.mem_filter.mp hX1).1
        have hXF : X ∈ F := (Finset.mem_sdiff.mp hXleft).1
        have hXright : X ∈ E.image (fun A => A.erase a) := (Finset.mem_filter.mp hX2).1
        rcases Finset.mem_image.mp hXright with ⟨A, hAE, hAeq⟩
        have hAeraseF : A.erase a ∈ F := by
          rw [hAeq]
          exact hXF
        exact hnoColl A hAE hAeraseF
      have hGfreq : (G.filter (fun A => z ∈ A)).card = ((F \ E).filter (fun A => z ∈ A)).card + ((E.image (fun A => A.erase a)).filter (fun A => z ∈ A)).card := by
        dsimp [G]
        rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj_filter]
      have hF_eq : F = (F \ E) ∪ E := by
        ext X
        constructor
        · intro hXF
          by_cases hXE : X ∈ E
          · exact Finset.mem_union.mpr (Or.inr hXE)
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hXF, hXE⟩))
        · intro hX
          rcases Finset.mem_union.mp hX with hXleft | hXE
          · exact (Finset.mem_sdiff.mp hXleft).1
          · exact (Finset.mem_filter.mp hXE).1
      have hdisjFE_filter : Disjoint ((F \ E).filter (fun A => z ∈ A)) (E.filter (fun A => z ∈ A)) := by
        rw [Finset.disjoint_left]
        intro X hX1 hX2
        have hXleft : X ∈ F \ E := (Finset.mem_filter.mp hX1).1
        have hXE : X ∈ E := (Finset.mem_filter.mp hX2).1
        exact (Finset.mem_sdiff.mp hXleft).2 hXE
      have hFfreq : (F.filter (fun A => z ∈ A)).card = ((F \ E).filter (fun A => z ∈ A)).card + (E.filter (fun A => z ∈ A)).card := by
        conv_lhs => rw [hF_eq]
        rw [Finset.filter_union, Finset.card_union_of_disjoint hdisjFE_filter]
      have hI_filter_eq : (E.image (fun A => A.erase a)).filter (fun A => z ∈ A) = (E.filter (fun A => z ∈ A)).image (fun A => A.erase a) := by
        ext X
        constructor
        · intro hX
          rcases Finset.mem_filter.mp hX with ⟨hXI, hzX⟩
          rcases Finset.mem_image.mp hXI with ⟨A, hAE, hAeq⟩
          have hzErase : z ∈ A.erase a := by
            rw [hAeq]
            exact hzX
          have hzA : z ∈ A := (Finset.mem_erase.mp hzErase).2
          exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hAE, hzA⟩, hAeq⟩
        · intro hX
          rcases Finset.mem_image.mp hX with ⟨A, hAf, hAeq⟩
          have hAE : A ∈ E := (Finset.mem_filter.mp hAf).1
          have hzA : z ∈ A := (Finset.mem_filter.mp hAf).2
          have hzErase : z ∈ A.erase a := Finset.mem_erase.mpr ⟨hza, hzA⟩
          refine Finset.mem_filter.mpr ⟨?_, ?_⟩
          · exact Finset.mem_image.mpr ⟨A, hAE, hAeq⟩
          · rw [← hAeq]
            exact hzErase
      have hinj : Set.InjOn (fun A : Finset α => A.erase a) ↑(E.filter (fun A => z ∈ A)) := by
        intro A hA B hB hAB
        have hAE : A ∈ E := (Finset.mem_filter.mp hA).1
        have hBE : B ∈ E := (Finset.mem_filter.mp hB).1
        have haA : a ∈ A := (Finset.mem_filter.mp hAE).2
        have haB : a ∈ B := (Finset.mem_filter.mp hBE).2
        change A.erase a = B.erase a at hAB
        calc
          A = insert a (A.erase a) := (Finset.insert_erase haA).symm
          _ = insert a (B.erase a) := by rw [hAB]
          _ = B := Finset.insert_erase haB
      have hIcard : ((E.image (fun A => A.erase a)).filter (fun A => z ∈ A)).card = (E.filter (fun A => z ∈ A)).card := by
        rw [hI_filter_eq]
        exact Finset.card_image_of_injOn hinj
      unfold freq
      rw [hGfreq, hFfreq, hIcard]
    have hTE : T ∈ E := Finset.mem_filter.mpr ⟨hT, ha⟩
    have hTeraseG : T.erase a ∈ G := by
      dsimp [G]
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨T, hTE, rfl⟩))
    have hcard2 : (T.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem ha, hTcard]
    obtain ⟨x, y, hxy, hxyEq⟩ := Finset.card_eq_two.mp hcard2
    have hpairG : ({x, y} : Finset α) ∈ G := by
      rw [← hxyEq]
      exact hTeraseG
    have hxmem : x ∈ T.erase a := by
      rw [hxyEq]
      simp
    have hymem : y ∈ T.erase a := by
      rw [hxyEq]
      simp
    have hxne : x ≠ a := (Finset.mem_erase.mp hxmem).1
    have hyne : y ≠ a := (Finset.mem_erase.mp hymem).1
    have hAb := pair_abundant G hcG x y hxy hpairG
    rcases hAb with hAbx | hAby
    · have hfx := hfreq x hxne
      unfold Abundant at hAbx
      rw [hcardG, hfx] at hAbx
      have hFx : Abundant F x := by
        unfold Abundant
        exact hAbx
      exact hno ⟨x, hFx⟩
    · have hfy := hfreq y hyne
      unfold Abundant at hAby
      rw [hcardG, hfy] at hAby
      have hFy : Abundant F y := by
        unfold Abundant
        exact hAby
      exact hno ⟨y, hFy⟩
end Transferred

namespace Transferred
theorem third_triple_point_in_both_maximal_avoiders (F : Finset (Finset α)) (T Ma Mb : Finset α) (a b : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hno : ¬ Winner F) (hMa : Ma ∈ F) (haMa : a ∈ Ma) (hbMa : b ∉ Ma) (hmaxMa : ∀ C ∈ F, b ∉ C → C ⊆ Ma) (hMb : Mb ∈ F) (hbMb : b ∈ Mb) (haMb : a ∉ Mb) (hmaxMb : ∀ C ∈ F, a ∉ C → C ⊆ Mb) : ∃ c ∈ T, c ≠ a ∧ c ≠ b ∧ c ∈ Ma ∧ c ∈ Mb := by
    have hpaircard : ({a, b} : Finset α).card = 2 := by
      have hna : a ∉ ({b} : Finset α) := by
        intro h
        have hab' : a = b := Finset.mem_singleton.mp h
        exact hab hab'
      rw [Finset.card_insert_of_notMem hna]
      rw [Finset.card_singleton]
    have hpair_lt : ({a, b} : Finset α).card < T.card := by
      rw [hpaircard, hTcard]
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hpair_lt with ⟨c, hcT, hcnotpair⟩
    have hca : c ≠ a := by
      intro h
      apply hcnotpair
      rw [h]
      exact Finset.mem_insert_self a {b}
    have hcb : c ≠ b := by
      intro h
      apply hcnotpair
      rw [h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have ha_not_bc : a ∉ ({b, c} : Finset α) := by
      intro h
      rcases Finset.mem_insert.mp h with h_ab | h_ac
      · exact hab h_ab
      · have h_ac' : a = c := Finset.mem_singleton.mp h_ac
        exact hca h_ac'.symm
    have hb_not_c : b ∉ ({c} : Finset α) := by
      intro h
      have h_bc : b = c := Finset.mem_singleton.mp h
      exact hcb h_bc.symm
    have htriplecard : ({a, b, c} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem ha_not_bc]
      rw [Finset.card_insert_of_notMem hb_not_c]
      rw [Finset.card_singleton]
    have hsub : ({a, b, c} : Finset α) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxbc
      · rw [hxa]
        exact ha
      · rcases Finset.mem_insert.mp hxbc with hxb | hxc
        · rw [hxb]
          exact hb
        · have hxc' : x = c := Finset.mem_singleton.mp hxc
          rw [hxc']
          exact hcT
    have htriple_eq_T : ({a, b, c} : Finset α) = T := by
      have hcardle : T.card ≤ ({a, b, c} : Finset α).card := by
        rw [hTcard, htriplecard]
      exact (Finset.subset_iff_eq_of_card_le hcardle).mp hsub
    have hTeq : T = ({a, b, c} : Finset α) := htriple_eq_T.symm
    let P : Finset (Finset α) := F.filter (fun A => a ∈ A ∧ b ∈ A)
    let Q : Finset (Finset α) := F.filter (fun A => a ∈ A ∧ b ∉ A)
    let R : Finset (Finset α) := F.filter (fun A => a ∉ A ∧ b ∈ A)
    let S : Finset (Finset α) := F.filter (fun A => a ∉ A ∧ b ∉ A)
    have hPQdisj : Disjoint P Q := by
      rw [Finset.disjoint_left]
      intro A hAP hAQ
      have hbP : b ∈ A := (Finset.mem_filter.mp hAP).2.2
      have hbQ : b ∉ A := (Finset.mem_filter.mp hAQ).2.2
      exact hbQ hbP
    have hPRdisj : Disjoint P R := by
      rw [Finset.disjoint_left]
      intro A hAP hAR
      have haP : a ∈ A := (Finset.mem_filter.mp hAP).2.1
      have haR : a ∉ A := (Finset.mem_filter.mp hAR).2.1
      exact haR haP
    have hRSdisj : Disjoint R S := by
      rw [Finset.disjoint_left]
      intro A hAR hAS
      have hbR : b ∈ A := (Finset.mem_filter.mp hAR).2.2
      have hbS : b ∉ A := (Finset.mem_filter.mp hAS).2.2
      exact hbS hbR
    have hfilter_a : F.filter (fun A => a ∈ A) = P ∪ Q := by
      ext A
      constructor
      · intro hA
        have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
        have haA : a ∈ A := (Finset.mem_filter.mp hA).2
        by_cases hbA : b ∈ A
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hAF, ⟨haA, hbA⟩⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hAF, ⟨haA, hbA⟩⟩))
      · intro hA
        rcases Finset.mem_union.mp hA with hAP | hAQ
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAP).1, (Finset.mem_filter.mp hAP).2.1⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAQ).1, (Finset.mem_filter.mp hAQ).2.1⟩
    have hfilter_b : F.filter (fun A => b ∈ A) = P ∪ R := by
      ext A
      constructor
      · intro hA
        have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
        have hbA : b ∈ A := (Finset.mem_filter.mp hA).2
        by_cases haA : a ∈ A
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hAF, ⟨haA, hbA⟩⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hAF, ⟨haA, hbA⟩⟩))
      · intro hA
        rcases Finset.mem_union.mp hA with hAP | hAR
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAP).1, (Finset.mem_filter.mp hAP).2.2⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAR).1, (Finset.mem_filter.mp hAR).2.2⟩
    have hfilter_anot : F.filter (fun A => a ∉ A) = R ∪ S := by
      ext A
      constructor
      · intro hA
        have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
        have haA : a ∉ A := (Finset.mem_filter.mp hA).2
        by_cases hbA : b ∈ A
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hAF, ⟨haA, hbA⟩⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hAF, ⟨haA, hbA⟩⟩))
      · intro hA
        rcases Finset.mem_union.mp hA with hAR | hAS
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAR).1, (Finset.mem_filter.mp hAR).2.1⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hAS).1, (Finset.mem_filter.mp hAS).2.1⟩
    have hFa_card : (F.filter (fun A => a ∈ A)).card = P.card + Q.card := by
      rw [hfilter_a, Finset.card_union_of_disjoint hPQdisj]
    have hFb_card : (F.filter (fun A => b ∈ A)).card = P.card + R.card := by
      rw [hfilter_b, Finset.card_union_of_disjoint hPRdisj]
    have hFanot_card : (F.filter (fun A => a ∉ A)).card = R.card + S.card := by
      rw [hfilter_anot, Finset.card_union_of_disjoint hRSdisj]
    have hfilter_split : F = (F.filter (fun A => a ∈ A)) ∪ (F.filter (fun A => a ∉ A)) := by
      ext A
      constructor
      · intro hAF
        by_cases haA : a ∈ A
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hAF, haA⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hAF, haA⟩))
      · intro hA
        rcases Finset.mem_union.mp hA with h1 | h2
        · exact (Finset.mem_filter.mp h1).1
        · exact (Finset.mem_filter.mp h2).1
    have hsplitdisj : Disjoint (F.filter (fun A => a ∈ A)) (F.filter (fun A => a ∉ A)) := by
      rw [Finset.disjoint_left]
      intro A h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hNsplit : F.card = (F.filter (fun A => a ∈ A)).card + (F.filter (fun A => a ∉ A)).card := by
      have h1 : F.card = ((F.filter (fun A => a ∈ A)) ∪ (F.filter (fun A => a ∉ A))).card := congrArg Finset.card hfilter_split
      rw [Finset.card_union_of_disjoint hsplitdisj] at h1
      exact h1
    have hN : F.card = P.card + Q.card + R.card + S.card := by
      have htmp : F.card = (P.card + Q.card) + (R.card + S.card) := by
        rw [hNsplit, hFa_card, hFanot_card]
      omega
    have hfa : freq F a = P.card + Q.card := by
      unfold freq
      exact hFa_card
    have hfb : freq F b = P.card + R.card := by
      unfold freq
      exact hFb_card
    have hna : ¬ Abundant F a := fun h => hno ⟨a, h⟩
    have hnb : ¬ Abundant F b := fun h => hno ⟨b, h⟩
    have hlt_a : 2 * freq F a < F.card := by
      unfold Abundant at hna
      omega
    have hlt_b : 2 * freq F b < F.card := by
      unfold Abundant at hnb
      omega
    have hsum_lt : freq F a + freq F b < F.card := by
      omega
    have hP_lt_S : P.card < S.card := by
      omega
    have impossible_of_missing :
        ∀ (x : α) (M : Finset α), (x = a ∨ x = b) → c ∉ M →
          (∀ C ∈ F, x ∉ C → C ⊆ M) → False := by
      intro x M hx hcM hmaxM
      have hc_not_A : ∀ A ∈ S, c ∉ A := by
        intro A hAS hcA
        have hAF : A ∈ F := (Finset.mem_filter.mp hAS).1
        have hnot : a ∉ A ∧ b ∉ A := (Finset.mem_filter.mp hAS).2
        have hxA : x ∉ A := by
          rcases hx with hxa | hxb
          · rw [hxa]
            exact hnot.1
          · rw [hxb]
            exact hnot.2
        have hsubAM : A ⊆ M := hmaxM A hAF hxA
        exact hcM (hsubAM hcA)
      have hmap : Set.MapsTo (fun A : Finset α => A ∪ T) (↑S : Set (Finset α)) (↑P : Set (Finset α)) := by
        intro A hAS
        have hAS' : A ∈ S := hAS
        have hAF : A ∈ F := (Finset.mem_filter.mp hAS').1
        have hunionF : A ∪ T ∈ F := hc A hAF T hT
        have haU : a ∈ A ∪ T := Finset.mem_union.mpr (Or.inr ha)
        have hbU : b ∈ A ∪ T := Finset.mem_union.mpr (Or.inr hb)
        exact Finset.mem_filter.mpr ⟨hunionF, ⟨haU, hbU⟩⟩
      have hinj : Set.InjOn (fun A : Finset α => A ∪ T) (↑S : Set (Finset α)) := by
        intro A hAS B hBS hEq
        have hAS' : A ∈ S := hAS
        have hBS' : B ∈ S := hBS
        have hAnot : a ∉ A ∧ b ∉ A := (Finset.mem_filter.mp hAS').2
        have hBnot : a ∉ B ∧ b ∉ B := (Finset.mem_filter.mp hBS').2
        have hAc : c ∉ A := hc_not_A A hAS'
        have hBc : c ∉ B := hc_not_A B hBS'
        have hEq' : A ∪ T = B ∪ T := hEq
        ext y
        constructor
        · intro hyA
          have hyU : y ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hyA)
          rw [hEq'] at hyU
          rcases Finset.mem_union.mp hyU with hyB | hyT
          · exact hyB
          · rw [hTeq] at hyT
            rcases Finset.mem_insert.mp hyT with hya | hyT2
            · rw [hya] at hyA
              exact False.elim (hAnot.1 hyA)
            · rcases Finset.mem_insert.mp hyT2 with hyb | hyc
              · rw [hyb] at hyA
                exact False.elim (hAnot.2 hyA)
              · have hyceq : y = c := Finset.mem_singleton.mp hyc
                rw [hyceq] at hyA
                exact False.elim (hAc hyA)
        · intro hyB
          have hyU : y ∈ B ∪ T := Finset.mem_union.mpr (Or.inl hyB)
          rw [← hEq'] at hyU
          rcases Finset.mem_union.mp hyU with hyA | hyT
          · exact hyA
          · rw [hTeq] at hyT
            rcases Finset.mem_insert.mp hyT with hya | hyT2
            · rw [hya] at hyB
              exact False.elim (hBnot.1 hyB)
            · rcases Finset.mem_insert.mp hyT2 with hyb | hyc
              · rw [hyb] at hyB
                exact False.elim (hBnot.2 hyB)
              · have hyceq : y = c := Finset.mem_singleton.mp hyc
                rw [hyceq] at hyB
                exact False.elim (hBc hyB)
      have hle : S.card ≤ P.card :=
        Finset.card_le_card_of_injOn (fun A : Finset α => A ∪ T) hmap hinj
      omega
    have hcMa : c ∈ Ma := by
      by_contra hcMa_not
      exact impossible_of_missing b Ma (Or.inr rfl) hcMa_not hmaxMa
    have hcMb : c ∈ Mb := by
      by_contra hcMb_not
      exact impossible_of_missing a Mb (Or.inl rfl) hcMb_not hmaxMb
    exact ⟨c, hcT, hca, hcb, hcMa, hcMb⟩
end Transferred

namespace Transferred
theorem minimal_nonwinner_exterior_witness_forces_erasure_collision (F : Finset (Finset α)) (T Ma : Finset α) (w : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hno : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hMa : Ma ∈ F) (hwMa : w ∈ Ma) (hwT : w ∉ T) : ∃ A ∈ F, w ∈ A ∧ A.erase w ∈ F := by
    by_contra hcol
    let G : Finset (Finset α) := F.image (fun A : Finset α => A.erase w)
    have hGdef : G = F.image (fun A : Finset α => A.erase w) := rfl
    have hinj : Set.InjOn (fun A : Finset α => A.erase w) (↑F : Set (Finset α)) := by
      intro A hAF B hBF hEq
      change A.erase w = B.erase w at hEq
      by_cases hwA : w ∈ A
      · by_cases hwB : w ∈ B
        · apply Finset.ext
          intro z
          by_cases hzw : z = w
          · subst z
            exact ⟨fun _ => hwB, fun _ => hwA⟩
          · constructor
            · intro hzA
              have hzAe : z ∈ A.erase w := Finset.mem_erase.mpr ⟨hzw, hzA⟩
              rw [hEq] at hzAe
              exact (Finset.mem_erase.mp hzAe).2
            · intro hzB
              have hzBe : z ∈ B.erase w := Finset.mem_erase.mpr ⟨hzw, hzB⟩
              have hzAe : z ∈ A.erase w := by
                rw [hEq]
                exact hzBe
              exact (Finset.mem_erase.mp hzAe).2
        · have hAeraseEqB : A.erase w = B := by
            rw [Finset.erase_eq_self.mpr hwB] at hEq
            exact hEq
          have hAeraseF : A.erase w ∈ F := by
            rw [hAeraseEqB]
            exact hBF
          exfalso
          exact hcol ⟨A, hAF, hwA, hAeraseF⟩
      · by_cases hwB : w ∈ B
        · have hAeqBErase : A = B.erase w := by
            have hAerase : A.erase w = A := Finset.erase_eq_self.mpr hwA
            rw [← hAerase]
            exact hEq
          have hBeraseEqA : B.erase w = A := hAeqBErase.symm
          have hBeraseF : B.erase w ∈ F := by
            rw [hBeraseEqA]
            exact hAF
          exfalso
          exact hcol ⟨B, hBF, hwB, hBeraseF⟩
        · rw [Finset.erase_eq_self.mpr hwA, Finset.erase_eq_self.mpr hwB] at hEq
          exact hEq
    have hUCG : UC G := by
      intro X hX Y hY
      rw [hGdef, Finset.mem_image] at hX hY
      rcases hX with ⟨A, hAF, hAX⟩
      rcases hY with ⟨B, hBF, hBY⟩
      rw [hGdef, Finset.mem_image]
      refine ⟨A ∪ B, hc A hAF B hBF, ?_⟩
      have herase_union : (A ∪ B).erase w = A.erase w ∪ B.erase w := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · intro h
          rcases h with ⟨hzw, hzAB⟩
          rcases hzAB with hzA | hzB
          · exact Or.inl ⟨hzw, hzA⟩
          · exact Or.inr ⟨hzw, hzB⟩
        · intro h
          rcases h with hA | hB
          · exact ⟨hA.1, Or.inl hA.2⟩
          · exact ⟨hB.1, Or.inr hB.2⟩
      rw [herase_union, hAX, hBY]
    have hTerase : T.erase w = T := Finset.erase_eq_self.mpr hwT
    have hTG : T ∈ G := by
      rw [hGdef, Finset.mem_image]
      exact ⟨T, hT, hTerase⟩
    have hTnonempty : T.Nonempty := by
      have hpos : 0 < T.card := by omega
      exact Finset.card_pos.mp hpos
    have hcard_eq : G.card = F.card := by
      rw [hGdef]
      have h := Finset.sum_image (s := F)
        (g := fun A : Finset α => A.erase w)
        (f := fun _ : Finset α => (1 : ℕ)) hinj
      simpa using h
    have hsumG : (∑ B ∈ G, B.card) = ∑ A ∈ F, (A.erase w).card := by
      rw [hGdef]
      exact Finset.sum_image (s := F)
        (g := fun A : Finset α => A.erase w)
        (f := fun B : Finset α => B.card) hinj
    have hle : ∀ A ∈ F, (A.erase w).card ≤ A.card := by
      intro A hAF
      by_cases hwA : w ∈ A
      · rw [Finset.card_erase_of_mem hwA]
        omega
      · rw [Finset.erase_eq_self.mpr hwA]
    have hstrictMa : (Ma.erase w).card < Ma.card := by
      rw [Finset.card_erase_of_mem hwMa]
      have hpos : 0 < Ma.card := Finset.card_pos.mpr ⟨w, hwMa⟩
      omega
    have sum_le_aux : ∀ s : Finset (Finset α),
        (∀ A ∈ s, (A.erase w).card ≤ A.card) →
        (∑ A ∈ s, (A.erase w).card) ≤ ∑ A ∈ s, A.card := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro hle_s
        simp only [Finset.sum_empty]
        omega
      · intro x s hx ih hle_s
        simp only [Finset.sum_insert hx]
        have hxle : (x.erase w).card ≤ x.card := hle_s x (Finset.mem_insert_self x s)
        have hsle : (∑ A ∈ s, (A.erase w).card) ≤ ∑ A ∈ s, A.card :=
          ih (fun A hA => hle_s A (Finset.mem_insert_of_mem hA))
        omega
    have sum_lt_aux : ∀ s : Finset (Finset α), ∀ m ∈ s,
        (∀ A ∈ s, (A.erase w).card ≤ A.card) →
        (m.erase w).card < m.card →
        (∑ A ∈ s, (A.erase w).card) < ∑ A ∈ s, A.card := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro m hm hle_s hlt_m
        exact absurd hm (Finset.notMem_empty m)
      · intro x s hx ih m hm hle_s hlt_m
        simp only [Finset.sum_insert hx]
        rcases Finset.mem_insert.mp hm with hmx | hms
        · subst m
          have hsle : (∑ A ∈ s, (A.erase w).card) ≤ ∑ A ∈ s, A.card :=
            sum_le_aux s (fun A hA => hle_s A (Finset.mem_insert_of_mem hA))
          calc
            (x.erase w).card + (∑ A ∈ s, (A.erase w).card)
                < x.card + (∑ A ∈ s, (A.erase w).card) :=
                  Nat.add_lt_add_right hlt_m _
            _ ≤ x.card + (∑ A ∈ s, A.card) :=
                  Nat.add_le_add_left hsle x.card
        · have hxle : (x.erase w).card ≤ x.card :=
            hle_s x (Finset.mem_insert_self x s)
          have hslt : (∑ A ∈ s, (A.erase w).card) < ∑ A ∈ s, A.card :=
            ih m hms (fun A hA => hle_s A (Finset.mem_insert_of_mem hA)) hlt_m
          calc
            (x.erase w).card + (∑ A ∈ s, (A.erase w).card)
                = (∑ A ∈ s, (A.erase w).card) + (x.erase w).card :=
                  Nat.add_comm _ _
            _ < (∑ A ∈ s, A.card) + (x.erase w).card :=
                  Nat.add_lt_add_right hslt (x.erase w).card
            _ ≤ (∑ A ∈ s, A.card) + x.card :=
                  Nat.add_le_add_left hxle _
            _ = x.card + (∑ A ∈ s, A.card) :=
                  Nat.add_comm _ _
    have hsum_lt : (∑ A ∈ F, (A.erase w).card) < ∑ A ∈ F, A.card :=
      sum_lt_aux F Ma hMa hle hstrictMa
    have hsum_lt_G : (∑ B ∈ G, B.card) < ∑ A ∈ F, A.card := by
      rw [hsumG]
      exact hsum_lt
    have hfreq_w : freq G w = 0 := by
      unfold freq
      have hempty : G.filter (fun B => w ∈ B) = ∅ := by
        ext B
        constructor
        · intro hB
          rcases Finset.mem_filter.mp hB with ⟨hBG, hwB⟩
          rw [hGdef, Finset.mem_image] at hBG
          rcases hBG with ⟨A, hAF, hAeq⟩
          have hwErase : w ∈ A.erase w := by
            rw [hAeq]
            exact hwB
          exfalso
          exact (Finset.mem_erase.mp hwErase).1 rfl
        · intro hB
          exfalso
          exact Finset.notMem_empty B hB
      rw [hempty]
      exact Finset.card_empty
    have hfreq : ∀ x : α, x ≠ w → freq G x = freq F x := by
      intro x hxw
      let Fx : Finset (Finset α) := F.filter (fun A => x ∈ A)
      have hfilter : G.filter (fun B => x ∈ B) =
          Fx.image (fun A : Finset α => A.erase w) := by
        ext B
        constructor
        · intro hB
          rcases Finset.mem_filter.mp hB with ⟨hBG, hxB⟩
          rw [hGdef, Finset.mem_image] at hBG
          rcases hBG with ⟨A, hAF, hAeq⟩
          have hxErase : x ∈ A.erase w := by
            rw [hAeq]
            exact hxB
          have hxA : x ∈ A := (Finset.mem_erase.mp hxErase).2
          exact Finset.mem_image.mpr
            ⟨A, Finset.mem_filter.mpr ⟨hAF, hxA⟩, hAeq⟩
        · intro hB
          rcases Finset.mem_image.mp hB with ⟨A, hAFx, hAeq⟩
          rcases Finset.mem_filter.mp hAFx with ⟨hAF, hxA⟩
          have hxErase : x ∈ A.erase w := Finset.mem_erase.mpr ⟨hxw, hxA⟩
          have hxB : x ∈ B := by
            rw [← hAeq]
            exact hxErase
          have hBG : B ∈ G := by
            rw [hGdef]
            exact Finset.mem_image.mpr ⟨A, hAF, hAeq⟩
          exact Finset.mem_filter.mpr ⟨hBG, hxB⟩
      unfold freq
      rw [hfilter]
      have hinjFx : Set.InjOn (fun A : Finset α => A.erase w) (↑Fx : Set (Finset α)) := by
        intro A hAFx B hBFx hEq
        exact hinj (Finset.mem_filter.mp hAFx).1 (Finset.mem_filter.mp hBFx).1 hEq
      have hcard := Finset.sum_image (s := Fx)
        (g := fun A : Finset α => A.erase w)
        (f := fun _ : Finset α => (1 : ℕ)) hinjFx
      simpa [Fx] using hcard
    have hnowinG : ¬ Winner G := by
      intro hwin
      rcases hwin with ⟨x, hx⟩
      unfold Abundant at hx
      by_cases hxw : x = w
      · subst x
        rw [hfreq_w] at hx
        have hposG : 0 < G.card := Finset.card_pos.mpr ⟨T, hTG⟩
        omega
      · have hfx : freq G x = freq F x := hfreq x hxw
        rw [hcard_eq, hfx] at hx
        exact hno ⟨x, hx⟩
    have hsmall : ∃ S ∈ G, S.Nonempty ∧ S.card ≤ 3 := by
      exact ⟨T, hTG, hTnonempty, by omega⟩
    have hbound := hmin G hUCG hsmall hnowinG
    exact (not_lt_of_ge hbound) hsum_lt_G
end Transferred

namespace Transferred
theorem dominated_collision_projection_nonabundance_forces_triple_trace_collision (F : Finset (Finset α)) (T : Finset α) (u x y z : α) (hc : UC F) (hT : T ∈ F) (ht : T = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hcoll : ∃ A ∈ F, u ∈ A ∧ A.erase u ∈ F) (hyexact : 2 * freq F y + 1 = F.card) (hzexact : 2 * freq F z + 1 = F.card) (hpy : ¬ Abundant (F.image (fun A : Finset α => A.erase u)) y) (hpz : ¬ Abundant (F.image (fun A : Finset α => A.erase u)) z) : ∃ B ∈ F, u ∈ B ∧ B.erase u ∈ F ∧ T ⊆ B := by
    let P : Finset (Finset α) := F.image (fun A : Finset α => A.erase u)
    have hmain : ∀ S : Finset (Finset α),
        (S.image (fun A : Finset α => A.erase u)).card +
          (S.filter (fun A : Finset α => u ∈ A ∧ A.erase u ∈ S)).card = S.card := by
      intro S
      have hEraseSelf : ∀ {A : Finset α}, u ∉ A → A.erase u = A := by
        intro A hAu
        ext v
        constructor
        · intro hv
          exact (Finset.mem_erase.mp hv).2
        · intro hv
          refine Finset.mem_erase.mpr ⟨?_, hv⟩
          intro hvu
          rw [hvu] at hv
          exact hAu hv
      let E : Finset (Finset α) :=
        S.filter (fun A : Finset α => u ∈ A ∧ A.erase u ∈ S)
      let R : Finset (Finset α) := S \ E
      have hES : E ⊆ S := by
        intro A hA
        exact (Finset.mem_filter.mp hA).1
      have hRunion : R ∪ E = S := by
        ext A
        constructor
        · intro hA
          rcases Finset.mem_union.mp hA with hAR | hAE
          · exact (Finset.mem_sdiff.mp hAR).1
          · exact hES hAE
        · intro hAS
          by_cases hAE : A ∈ E
          · exact Finset.mem_union.mpr (Or.inr hAE)
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hAS, hAE⟩))
      have hdisj : Disjoint R E := by
        rw [Finset.disjoint_left]
        intro A hAR hAE
        exact (Finset.mem_sdiff.mp hAR).2 hAE
      have hcardS : S.card = R.card + E.card := by
        rw [← hRunion, Finset.card_union_of_disjoint hdisj]
      have himage : S.image (fun A : Finset α => A.erase u) =
          R.image (fun A : Finset α => A.erase u) := by
        ext B
        constructor
        · intro hB
          rcases Finset.mem_image.mp hB with ⟨A, hAS, rfl⟩
          by_cases hAE : A ∈ E
          · have hAEparts := Finset.mem_filter.mp hAE
            have hAeraseS : A.erase u ∈ S := hAEparts.2.2
            have hnot : u ∉ A.erase u := by
              intro hu
              exact (Finset.mem_erase.mp hu).1 rfl
            have hnotE : A.erase u ∉ E := by
              intro hE'
              exact hnot (Finset.mem_filter.mp hE').2.1
            have hR : A.erase u ∈ R := Finset.mem_sdiff.mpr ⟨hAeraseS, hnotE⟩
            refine Finset.mem_image.mpr ⟨A.erase u, hR, ?_⟩
            exact hEraseSelf (A := A.erase u) hnot
          · have hAR : A ∈ R := Finset.mem_sdiff.mpr ⟨hAS, hAE⟩
            exact Finset.mem_image.mpr ⟨A, hAR, rfl⟩
        · intro hB
          rcases Finset.mem_image.mp hB with ⟨A, hAR, rfl⟩
          exact Finset.mem_image.mpr ⟨A, (Finset.mem_sdiff.mp hAR).1, rfl⟩
      have hinj : ∀ A ∈ R, ∀ B ∈ R,
          A.erase u = B.erase u → A = B := by
        intro A hAR B hBR hAB
        have hAR' := Finset.mem_sdiff.mp hAR
        have hBR' := Finset.mem_sdiff.mp hBR
        by_cases hAu : u ∈ A
        · by_cases hBu : u ∈ B
          · rw [← Finset.insert_erase hAu, ← Finset.insert_erase hBu, hAB]
          · have hBself := hEraseSelf (A := B) hBu
            have hAeraseB : A.erase u = B := by rw [hAB, hBself]
            have hAE : A ∈ E :=
              Finset.mem_filter.mpr ⟨hAR'.1, hAu, by rw [hAeraseB]; exact hBR'.1⟩
            exact False.elim (hAR'.2 hAE)
        · by_cases hBu : u ∈ B
          · have hAself := hEraseSelf (A := A) hAu
            have hBA : B.erase u = A := by rw [← hAB, hAself]
            have hBE : B ∈ E :=
              Finset.mem_filter.mpr ⟨hBR'.1, hBu, by rw [hBA]; exact hAR'.1⟩
            exact False.elim (hBR'.2 hBE)
          · have hAself := hEraseSelf (A := A) hAu
            have hBself := hEraseSelf (A := B) hBu
            rw [← hAself, ← hBself]
            exact hAB
      have hle : (R.image (fun A : Finset α => A.erase u)).card ≤ R.card :=
        Finset.card_image_le
      have hnotlt : ¬ (R.image (fun A : Finset α => A.erase u)).card < R.card := by
        intro hlt
        have hmap : Set.MapsTo (fun A : Finset α => A.erase u) ↑R
            ↑(R.image (fun A : Finset α => A.erase u)) := by
          intro A hA
          exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
        rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmap with
          ⟨A, hAR, B, hBR, hne, hEq⟩
        exact hne (hinj A hAR B hBR hEq)
      have hcardImage : (R.image (fun A : Finset α => A.erase u)).card = R.card := by
        omega
      have hmainCalc : (S.image (fun A : Finset α => A.erase u)).card + E.card =
          S.card := by
        rw [himage, hcardImage, hcardS]
      exact hmainCalc
    let C : Finset (Finset α) :=
      F.filter (fun A : Finset α => u ∈ A ∧ A.erase u ∈ F)
    have hFreq : ∀ w : α, w ≠ u →
        freq P w + (C.filter (fun A : Finset α => w ∈ A)).card = freq F w := by
      intro w hwu
      let S : Finset (Finset α) := F.filter (fun A : Finset α => w ∈ A)
      have hS := hmain S
      have hImg : S.image (fun A : Finset α => A.erase u) =
          P.filter (fun B : Finset α => w ∈ B) := by
        ext B
        constructor
        · intro hB
          rcases Finset.mem_image.mp hB with ⟨A, hAS, rfl⟩
          rcases Finset.mem_filter.mp hAS with ⟨hAF, hAw⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨A, hAF, rfl⟩,
              Finset.mem_erase.mpr ⟨hwu, hAw⟩⟩
        · intro hB
          rcases Finset.mem_filter.mp hB with ⟨hBP, hBw⟩
          rcases Finset.mem_image.mp hBP with ⟨A, hAF, rfl⟩
          have hAw : w ∈ A := (Finset.mem_erase.mp hBw).2
          exact Finset.mem_image.mpr
            ⟨A, Finset.mem_filter.mpr ⟨hAF, hAw⟩, rfl⟩
      have hColl : S.filter (fun A : Finset α => u ∈ A ∧ A.erase u ∈ S) =
          C.filter (fun A : Finset α => w ∈ A) := by
        ext A
        constructor
        · intro hA
          rcases Finset.mem_filter.mp hA with ⟨hAS, hAu, hAEraseS⟩
          rcases Finset.mem_filter.mp hAS with ⟨hAF, hAw⟩
          have hAEraseF : A.erase u ∈ F := (Finset.mem_filter.mp hAEraseS).1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hAF, hAu, hAEraseF⟩, hAw⟩
        · intro hA
          rcases Finset.mem_filter.mp hA with ⟨hAC, hAw⟩
          rcases Finset.mem_filter.mp hAC with ⟨hAF, hAu, hAEraseF⟩
          have hAS : A ∈ S := Finset.mem_filter.mpr ⟨hAF, hAw⟩
          have hAEraseS : A.erase u ∈ S :=
            Finset.mem_filter.mpr
              ⟨hAEraseF, Finset.mem_erase.mpr ⟨hwu, hAw⟩⟩
          exact Finset.mem_filter.mpr ⟨hAS, hAu, hAEraseS⟩
      rw [hImg, hColl] at hS
      have hScard : S.card = freq F w := rfl
      rw [hScard] at hS
      change freq P w + (C.filter (fun A : Finset α => w ∈ A)).card = freq F w
      exact hS
    have hyT : y ∈ T := by
      rw [ht]
      simp
    have hzT : z ∈ T := by
      rw [ht]
      simp
    have hyu : y ≠ u := by
      intro h
      apply huT
      rw [← h]
      exact hyT
    have hzu : z ≠ u := by
      intro h
      apply huT
      rw [← h]
      exact hzT
    have hcardF : P.card + C.card = F.card := hmain F
    have hCpos : 0 < C.card := by
      rcases hcoll with ⟨A, hAF, huA, hAeraseF⟩
      have hAC : A ∈ C := Finset.mem_filter.mpr ⟨hAF, huA, hAeraseF⟩
      exact Finset.card_pos.mpr ⟨A, hAC⟩
    have hPyNon : ¬ P.card ≤ 2 * freq P y := by
      change ¬ Abundant P y
      exact hpy
    have hPzNon : ¬ P.card ≤ 2 * freq P z := by
      change ¬ Abundant P z
      exact hpz
    have hPyLt : 2 * freq P y < P.card := by
      omega
    have hPzLt : 2 * freq P z < P.card := by
      omega
    let Cy : Finset (Finset α) := C.filter (fun A : Finset α => y ∈ A)
    have hyFreqCy : freq P y + Cy.card = freq F y := hFreq y hyu
    have hyCyPos : 0 < Cy.card := by
      omega
    let Cz : Finset (Finset α) := C.filter (fun A : Finset α => z ∈ A)
    have hzFreqCz : freq P z + Cz.card = freq F z := hFreq z hzu
    have hzCzPos : 0 < Cz.card := by
      omega
    rcases Finset.card_pos.mp hyCyPos with ⟨Ay, hAyCy⟩
    rcases Finset.card_pos.mp hzCzPos with ⟨Az, hAzCz⟩
    have hAyC : Ay ∈ C := (Finset.mem_filter.mp hAyCy).1
    have hAyy : y ∈ Ay := (Finset.mem_filter.mp hAyCy).2
    have hAyParts := Finset.mem_filter.mp hAyC
    have hAyF : Ay ∈ F := hAyParts.1
    have hAyu : u ∈ Ay := hAyParts.2.1
    have hAyEraseF : Ay.erase u ∈ F := hAyParts.2.2
    have hAzC : Az ∈ C := (Finset.mem_filter.mp hAzCz).1
    have hAzz : z ∈ Az := (Finset.mem_filter.mp hAzCz).2
    have hAzParts := Finset.mem_filter.mp hAzC
    have hAzF : Az ∈ F := hAzParts.1
    have hAzu : u ∈ Az := hAzParts.2.1
    have hAzEraseF : Az.erase u ∈ F := hAzParts.2.2
    let B : Finset α := Ay ∪ Az
    have hBF : B ∈ F := hc Ay hAyF Az hAzF
    have hBu : u ∈ B := Finset.mem_union.mpr (Or.inl hAyu)
    have hBEraseUnionF : (Ay.erase u) ∪ (Az.erase u) ∈ F :=
      hc (Ay.erase u) hAyEraseF (Az.erase u) hAzEraseF
    have hBEraseEq : B.erase u = (Ay.erase u) ∪ (Az.erase u) := by
      ext t
      constructor
      · intro ht
        rcases Finset.mem_erase.mp ht with ⟨htu, htUnion⟩
        rcases Finset.mem_union.mp htUnion with htAy | htAz
        · exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_erase.mpr ⟨htu, htAy⟩))
        · exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_erase.mpr ⟨htu, htAz⟩))
      · intro ht
        rcases Finset.mem_union.mp ht with htAy | htAz
        · have h1 := Finset.mem_erase.mp htAy
          exact Finset.mem_erase.mpr
            ⟨h1.1, Finset.mem_union.mpr (Or.inl h1.2)⟩
        · have h1 := Finset.mem_erase.mp htAz
          exact Finset.mem_erase.mpr
            ⟨h1.1, Finset.mem_union.mpr (Or.inr h1.2)⟩
    have hBEraseF : B.erase u ∈ F := by
      rw [hBEraseEq]
      exact hBEraseUnionF
    have hxAy : x ∈ Ay := hdom Ay hAyF hAyu
    have hxB : x ∈ B := Finset.mem_union.mpr (Or.inl hxAy)
    have hyB : y ∈ B := Finset.mem_union.mpr (Or.inl hAyy)
    have hzB : z ∈ B := Finset.mem_union.mpr (Or.inr hAzz)
    have hTB : T ⊆ B := by
      intro t htT
      rw [ht] at htT
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at htT
      rcases htT with rfl | rfl | rfl
      · exact hxB
      · exact hyB
      · exact hzB
    exact ⟨B, hBF, hBu, hBEraseF, hTB⟩
end Transferred

namespace Transferred
theorem full_trace_collision_contains_dominated_singleton_generator (F : Finset (Finset α)) (T : Finset α) (u x : α) (B : Finset α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hT : T ∈ F) (ht : T.card = 3) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (hxT : x ∈ T) (huT : u ∉ T) (hB : B ∈ F) (huB : u ∈ B) (hTB : T ⊆ B) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) : ∃ P ∈ F, u ∈ P ∧ P ∩ T = {x} ∧ P ⊂ B ∧ (∀ A ∈ F, ∀ C ∈ F, A ∪ C = P → A = P ∨ C = P) := by
    classical
    let S : Finset (Finset α) := F.filter (fun A => u ∈ A ∧ A ⊆ B)
    have hBB : B ⊆ B := by
      intro v hv
      exact hv
    have hBmemS : B ∈ S := by
      exact Finset.mem_filter.mpr ⟨hB, ⟨huB, hBB⟩⟩
    let prop : ℕ → Prop := fun n => ∃ A ∈ S, A.card = n
    have hprop : ∃ n, prop n := ⟨B.card, B, hBmemS, rfl⟩
    let n : ℕ := Nat.find hprop
    have hspec : prop n := Nat.find_spec hprop
    rcases hspec with ⟨P, hPS, hPcard⟩
    have hPSparts := Finset.mem_filter.mp hPS
    have hPF : P ∈ F := hPSparts.1
    have huP : u ∈ P := hPSparts.2.1
    have hPBsub : P ⊆ B := hPSparts.2.2
    have hmincard : ∀ A ∈ S, n ≤ A.card := by
      intro A hA
      have hAprop : prop A.card := ⟨A, hA, rfl⟩
      exact Nat.find_min' hprop hAprop
    have hirrP : ∀ A ∈ F, ∀ C ∈ F, A ∪ C = P → A = P ∨ C = P := by
      intro A hAF C hCF hAC
      have hASubP : A ⊆ P := by
        intro v hv
        rw [← hAC]
        exact Finset.mem_union.mpr (Or.inl hv)
      have hCSubP : C ⊆ P := by
        intro v hv
        rw [← hAC]
        exact Finset.mem_union.mpr (Or.inr hv)
      have huUnion : u ∈ A ∪ C := by
        rw [hAC]
        exact huP
      rcases Finset.mem_union.mp huUnion with huA | huC
      · have hAtoB : A ⊆ B := by
          intro v hv
          exact hPBsub (hASubP hv)
        have hAS : A ∈ S := Finset.mem_filter.mpr ⟨hAF, ⟨huA, hAtoB⟩⟩
        have hleN : n ≤ A.card := hmincard A hAS
        have hle1 : P.card ≤ A.card := by
          rw [hPcard]
          exact hleN
        have hle2 : A.card ≤ P.card := Finset.card_le_card hASubP
        have hcardEq : A.card = P.card := le_antisymm hle2 hle1
        have hAP : A = P := by
          by_contra hne
          have hss : A ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hASubP, hne⟩
          have hlt : A.card < P.card := Finset.card_lt_card hss
          omega
        exact Or.inl hAP
      · have hCtoB : C ⊆ B := by
          intro v hv
          exact hPBsub (hCSubP hv)
        have hCS : C ∈ S := Finset.mem_filter.mpr ⟨hCF, ⟨huC, hCtoB⟩⟩
        have hleN : n ≤ C.card := hmincard C hCS
        have hle1 : P.card ≤ C.card := by
          rw [hPcard]
          exact hleN
        have hle2 : C.card ≤ P.card := Finset.card_le_card hCSubP
        have hcardEq : C.card = P.card := le_antisymm hle2 hle1
        have hCP : C = P := by
          by_contra hne
          have hss : C ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hCSubP, hne⟩
          have hlt : C.card < P.card := Finset.card_lt_card hss
          omega
        exact Or.inr hCP
    have htrace := Frankl.incidence_minimizer_triple_exact_and_irreducible_trace_bound F hc hbad hmin T hT ht hno
    have hPne : P.Nonempty := ⟨u, huP⟩
    have hPneT : P ≠ T := by
      intro hPT
      have huT' : u ∈ T := by
        rw [← hPT]
        exact huP
      exact huT huT'
    have hIntcard : (P ∩ T).card ≤ 1 := htrace.2 P hPF hPne hPneT hirrP
    have hxP : x ∈ P := hdom P hPF huP
    have hxInt : x ∈ P ∩ T := Finset.mem_inter.mpr ⟨hxP, hxT⟩
    have hIntEq : P ∩ T = {x} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hxInt, ?_⟩
      intro v hv
      have hxv : x = v := (Finset.card_le_one.mp hIntcard) x hxInt v hv
      exact hxv.symm
    have hPneB : P ≠ B := by
      intro hPBeq
      have hTsubP : T ⊆ P := by
        intro v hv
        rw [hPBeq]
        exact hTB hv
      have hTsubInt : T ⊆ P ∩ T := by
        intro v hv
        exact Finset.mem_inter.mpr ⟨hTsubP hv, hv⟩
      have hcardle : T.card ≤ (P ∩ T).card := Finset.card_le_card hTsubInt
      rw [ht, hIntEq, Finset.card_singleton] at hcardle
      omega
    have hPssubB : P ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hPBsub, hPneB⟩
    exact ⟨P, hPF, huP, hIntEq, hPssubB, hirrP⟩
end Transferred

namespace Transferred
theorem minimal_full_trace_collision_union_dichotomy (F : Finset (Finset α)) (T B P : Finset α) (u : α) (hc : UC F) (hT : T ∈ F) (hB : B ∈ F) (hBdel : B.erase u ∈ F) (hP : P ∈ F) (huP : u ∈ P) (huT : u ∉ T) (hTB : T ⊆ B) (hPB : P ⊂ B) (hminB : ∀ C ∈ F, u ∈ C → T ⊆ C → C.erase u ∈ F → ¬ C ⊂ B) : (¬ (∀ A ∈ F, ∀ C ∈ F, A ∪ C = B → A = B ∨ C = B)) ∨ ((P ∪ T) ⊂ B ∧ (P ∪ T).erase u ∉ F) := by
    have hX : P ∪ T ∈ F := hc P hP T hT
    have hPsubB : P ⊆ B := (Finset.ssubset_iff_subset_ne.mp hPB).1
    have hXsubB : P ∪ T ⊆ B := Finset.union_subset hPsubB hTB
    by_cases hXB : P ∪ T = B
    · apply Or.inl
      intro hirr
      rcases hirr P hP T hT hXB with hPBeq | hTBeq
      · exact (Finset.ssubset_iff_subset_ne.mp hPB).2 hPBeq
      · have huB : u ∈ B := hPsubB huP
        have huT' : u ∈ T := by
          rw [hTBeq]
          exact huB
        exact huT huT'
    · apply Or.inr
      have hXss : P ∪ T ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hXsubB, hXB⟩
      have huX : u ∈ P ∪ T := Finset.mem_union.mpr (Or.inl huP)
      have hTX : T ⊆ P ∪ T := Finset.subset_union_right
      have hXdel : (P ∪ T).erase u ∉ F := by
        intro hdel
        exact (hminB (P ∪ T) hX huX hTX hdel) hXss
      exact ⟨hXss, hXdel⟩
end Transferred

namespace Transferred
theorem full_trace_collision_union_erasure_reducible_or_two_point (F : Finset (Finset α)) (T P : Finset α) (u x : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hT : T ∈ F) (ht : T.card = 3) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (huP : u ∈ P) (huT : u ∉ T) (hPx : P ∩ T = {x}) (hdel : (P ∪ T).erase u ∈ F) : ((P ∪ T).erase u = T ∧ P = {u, x}) ∨ ∃ A ∈ F, ∃ B ∈ F, A ∪ B = (P ∪ T).erase u ∧ A ≠ (P ∪ T).erase u ∧ B ≠ (P ∪ T).erase u := by
    let E : Finset α := (P ∪ T).erase u
    have hdelE : E ∈ F := hdel
    have hTsubE : T ⊆ E := by
      intro a ha
      change a ∈ (P ∪ T).erase u
      rw [Finset.mem_erase]
      exact ⟨fun h => huT (h ▸ ha), Finset.mem_union.mpr (Or.inr ha)⟩
    have hTne : T.Nonempty := by
      rw [← Finset.card_pos]
      omega
    have hEne : E.Nonempty := by
      rcases hTne with ⟨a, ha⟩
      exact ⟨a, hTsubE ha⟩
    by_cases hET : E = T
    · left
      refine ⟨hET, ?_⟩
      ext a
      constructor
      · intro ha
        by_cases hau : a = u
        · rw [hau]
          simp
        · have haE : a ∈ E := by
            change a ∈ (P ∪ T).erase u
            rw [Finset.mem_erase]
            exact ⟨hau, Finset.mem_union.mpr (Or.inl ha)⟩
          have haT : a ∈ T := by
            rw [hET] at haE
            exact haE
          have haPx : a ∈ P ∩ T := Finset.mem_inter.mpr ⟨ha, haT⟩
          rw [hPx] at haPx
          have hax : a = x := Finset.mem_singleton.mp haPx
          rw [hax]
          simp
      · intro ha
        rw [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with hau | hax
        · rw [hau]
          exact huP
        · rw [hax]
          have hxPx : x ∈ P ∩ T := by
            rw [hPx]
            exact Finset.mem_singleton.mpr rfl
          exact (Finset.mem_inter.mp hxPx).1
    · right
      have hbound := incidence_minimizer_triple_exact_and_irreducible_trace_bound F hc hbad hmin T hT ht hno
      by_cases hirr : ∀ A ∈ F, ∀ B ∈ F, A ∪ B = E → A = E ∨ B = E
      · exfalso
        have hcard := hbound.2 E hdelE hEne hET hirr
        have hETinter : E ∩ T = T := by
          ext a
          constructor
          · intro ha
            exact (Finset.mem_inter.mp ha).2
          · intro ha
            exact Finset.mem_inter.mpr ⟨hTsubE ha, ha⟩
        have hcard3 : (E ∩ T).card = 3 := by
          rw [hETinter, ht]
        omega
      · push_neg at hirr
        rcases hirr with ⟨A, hA, B, hB, hAB, hAne, hBne⟩
        exact ⟨A, hA, B, hB, hAB, hAne, hBne⟩
end Transferred

namespace Transferred
theorem reducible_erased_full_trace_factor_trichotomy (F : Finset (Finset α)) (T E A B : Finset α) (u x y z : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ C ∈ F, C.card) ≤ ∑ C ∈ K, C.card) (hT : T ∈ F) (ht : T = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (hE : E = A ∪ B) (hA : A ∈ F) (hB : B ∈ F) (hAne : A ≠ E) (hBne : B ≠ E) (huE : u ∉ E) (hTE : T ⊆ E) (hET : E ≠ T) : (∃ C ∈ F, T ⊂ C ∧ C ⊂ E ∧ u ∉ C) ∨ (∃ Q ∈ F, Q ∩ T = {y} ∧ u ∉ Q ∧ ∃ R ∈ F, R ∩ T = {z} ∧ u ∉ R) ∨ (∃ D ∈ F, D ⊂ E ∧ u ∉ D ∧ E = T ∪ D) := by
    have hmemT : ∀ a : α, a ∈ T ↔ a = x ∨ a = y ∨ a = z := by
      intro a
      rw [ht]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hxT : x ∈ T := (hmemT x).mpr (Or.inl rfl)
    have hyT : y ∈ T := (hmemT y).mpr (Or.inr (Or.inl rfl))
    have hzT : z ∈ T := (hmemT z).mpr (Or.inr (Or.inr rfl))
    have hcardT : T.card = 3 := by
      rw [ht]
      have hxnot : x ∉ ({y, z} : Finset α) := by
        rw [Finset.mem_insert, Finset.mem_singleton]
        rintro (hxy' | hxz')
        · exact hxy hxy'
        · exact hxz hxz'
      have hynot : y ∉ ({z} : Finset α) := by
        rw [Finset.mem_singleton]
        exact hyz
      rw [Finset.card_insert_of_notMem hxnot, Finset.card_insert_of_notMem hynot]
      simp
    have hAE : A ⊆ E := by
      rw [hE]
      exact Finset.subset_union_left
    have hBE : B ⊆ E := by
      rw [hE]
      exact Finset.subset_union_right
    have huA : u ∉ A := fun h => huE (hAE h)
    have huB : u ∉ B := fun h => huE (hBE h)
    have hAss : A ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hAE, hAne⟩
    have hBss : B ⊂ E := Finset.ssubset_iff_subset_ne.mpr ⟨hBE, hBne⟩
    have split_pair : ∀ (P : Finset α) (a b : α), P ∈ F → u ∉ P → a ≠ b →
        P ∩ T = {a, b} → ∃ Q ∈ F, Q ∩ T = {a} ∧ u ∉ Q ∧
          ∃ R ∈ F, R ∩ T = {b} ∧ u ∉ R := by
      intro P a b hP huP hab hPair
      have hsp := incidence_minimizer_no_exterior_pair_trace_split F hc hbad hmin T hT hcardT hno a b hab P hP hPair
      rcases hsp with ⟨Q, hQ, R, hR, hQa, hRb, hQR⟩
      have hQP : Q ⊆ P := by
        rw [← hQR]
        exact Finset.subset_union_left
      have hRP : R ⊆ P := by
        rw [← hQR]
        exact Finset.subset_union_right
      have huQ : u ∉ Q := fun huQmem => huP (hQP huQmem)
      have huR : u ∉ R := fun huRmem => huP (hRP huRmem)
      exact ⟨Q, hQ, hQa, huQ, R, hR, hRb, huR⟩
    have extract_y : ∀ P : Finset α, P ∈ F → u ∉ P → y ∈ P → ¬ T ⊆ P →
        ∃ Q ∈ F, Q ∩ T = {y} ∧ u ∉ Q := by
      intro P hP huP hyP hnot
      by_cases hxP : x ∈ P
      · have hzP : z ∉ P := by
          intro hzPmem
          apply hnot
          intro a ha
          rcases (hmemT a).mp ha with rfl | rfl | rfl
          · exact hxP
          · exact hyP
          · exact hzPmem
        have hPair : P ∩ T = {x, y} := by
          ext a
          constructor
          · intro ha
            have haP : a ∈ P := (Finset.mem_inter.mp ha).1
            have haT : a ∈ T := (Finset.mem_inter.mp ha).2
            rcases (hmemT a).mp haT with rfl | rfl | rfl
            · exact Finset.mem_insert.mpr (Or.inl rfl)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
            · exact False.elim (hzP haP)
          · intro ha
            rcases Finset.mem_insert.mp ha with hax | hay
            · subst a
              exact Finset.mem_inter.mpr ⟨hxP, hxT⟩
            · have hay' : a = y := Finset.mem_singleton.mp hay
              subst a
              exact Finset.mem_inter.mpr ⟨hyP, hyT⟩
        have hsp := split_pair P x y hP huP hxy hPair
        rcases hsp with ⟨Q, hQ, hQx, huQ, R, hR, hRy, huR⟩
        exact ⟨R, hR, hRy, huR⟩
      · by_cases hzP : z ∈ P
        · have hPair : P ∩ T = {y, z} := by
            ext a
            constructor
            · intro ha
              have haP : a ∈ P := (Finset.mem_inter.mp ha).1
              have haT : a ∈ T := (Finset.mem_inter.mp ha).2
              rcases (hmemT a).mp haT with rfl | rfl | rfl
              · exact False.elim (hxP haP)
              · exact Finset.mem_insert.mpr (Or.inl rfl)
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
            · intro ha
              rcases Finset.mem_insert.mp ha with hay | haz
              · subst a
                exact Finset.mem_inter.mpr ⟨hyP, hyT⟩
              · have haz' : a = z := Finset.mem_singleton.mp haz
                subst a
                exact Finset.mem_inter.mpr ⟨hzP, hzT⟩
          have hsp := split_pair P y z hP huP hyz hPair
          rcases hsp with ⟨Q, hQ, hQy, huQ, R, hR, hRz, huR⟩
          exact ⟨Q, hQ, hQy, huQ⟩
        · have hPair : P ∩ T = {y} := by
            ext a
            constructor
            · intro ha
              have haP : a ∈ P := (Finset.mem_inter.mp ha).1
              have haT : a ∈ T := (Finset.mem_inter.mp ha).2
              rcases (hmemT a).mp haT with rfl | rfl | rfl
              · exact False.elim (hxP haP)
              · exact Finset.mem_singleton.mpr rfl
              · exact False.elim (hzP haP)
            · intro ha
              have hay : a = y := Finset.mem_singleton.mp ha
              subst a
              exact Finset.mem_inter.mpr ⟨hyP, hyT⟩
          exact ⟨P, hP, hPair, huP⟩
    have extract_z : ∀ P : Finset α, P ∈ F → u ∉ P → z ∈ P → ¬ T ⊆ P →
        ∃ R ∈ F, R ∩ T = {z} ∧ u ∉ R := by
      intro P hP huP hzP hnot
      by_cases hxP : x ∈ P
      · have hyNot : y ∉ P := by
          intro hyP
          apply hnot
          intro a ha
          rcases (hmemT a).mp ha with rfl | rfl | rfl
          · exact hxP
          · exact hyP
          · exact hzP
        have hPair : P ∩ T = {x, z} := by
          ext a
          constructor
          · intro ha
            have haP : a ∈ P := (Finset.mem_inter.mp ha).1
            have haT : a ∈ T := (Finset.mem_inter.mp ha).2
            rcases (hmemT a).mp haT with rfl | rfl | rfl
            · exact Finset.mem_insert.mpr (Or.inl rfl)
            · exact False.elim (hyNot haP)
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          · intro ha
            rcases Finset.mem_insert.mp ha with hax | haz
            · subst a
              exact Finset.mem_inter.mpr ⟨hxP, hxT⟩
            · have haz' : a = z := Finset.mem_singleton.mp haz
              subst a
              exact Finset.mem_inter.mpr ⟨hzP, hzT⟩
        have hsp := split_pair P x z hP huP hxz hPair
        rcases hsp with ⟨Q, hQ, hQx, huQ, R, hR, hRz, huR⟩
        exact ⟨R, hR, hRz, huR⟩
      · by_cases hyP : y ∈ P
        · have hPair : P ∩ T = {y, z} := by
            ext a
            constructor
            · intro ha
              have haP : a ∈ P := (Finset.mem_inter.mp ha).1
              have haT : a ∈ T := (Finset.mem_inter.mp ha).2
              rcases (hmemT a).mp haT with rfl | rfl | rfl
              · exact False.elim (hxP haP)
              · exact Finset.mem_insert.mpr (Or.inl rfl)
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
            · intro ha
              rcases Finset.mem_insert.mp ha with hay | haz
              · subst a
                exact Finset.mem_inter.mpr ⟨hyP, hyT⟩
              · have haz' : a = z := Finset.mem_singleton.mp haz
                subst a
                exact Finset.mem_inter.mpr ⟨hzP, hzT⟩
          have hsp := split_pair P y z hP huP hyz hPair
          rcases hsp with ⟨Q, hQ, hQy, huQ, R, hR, hRz, huR⟩
          exact ⟨R, hR, hRz, huR⟩
        · have hPair : P ∩ T = {z} := by
            ext a
            constructor
            · intro ha
              have haP : a ∈ P := (Finset.mem_inter.mp ha).1
              have haT : a ∈ T := (Finset.mem_inter.mp ha).2
              rcases (hmemT a).mp haT with rfl | rfl | rfl
              · exact False.elim (hxP haP)
              · exact False.elim (hyP haP)
              · exact Finset.mem_singleton.mpr rfl
            · intro ha
              have haz : a = z := Finset.mem_singleton.mp ha
              subst a
              exact Finset.mem_inter.mpr ⟨hzP, hzT⟩
          exact ⟨P, hP, hPair, huP⟩
    by_cases hTA : T ⊆ A
    · by_cases hAT : A = T
      · exact Or.inr (Or.inr ⟨B, hB, hBss, huB, by rw [hE, hAT]⟩)
      · have hTAss : T ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hTA, fun hEq => hAT hEq.symm⟩
        exact Or.inl ⟨A, hA, hTAss, hAss, huA⟩
    · by_cases hTB : T ⊆ B
      · by_cases hBT : B = T
        · have hEeq : E = T ∪ A := by
            rw [hE, hBT]
            exact Finset.union_comm A T
          exact Or.inr (Or.inr ⟨A, hA, hAss, huA, hEeq⟩)
        · have hTBss : T ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hTB, fun hEq => hBT hEq.symm⟩
          exact Or.inl ⟨B, hB, hTBss, hBss, huB⟩
      · have hyE : y ∈ E := hTE hyT
        rw [hE] at hyE
        have hzE : z ∈ E := hTE hzT
        rw [hE] at hzE
        rw [Finset.mem_union] at hyE hzE
        have hYexists : ∃ Q ∈ F, Q ∩ T = {y} ∧ u ∉ Q := by
          rcases hyE with hyA | hyB
          · exact extract_y A hA huA hyA hTA
          · exact extract_y B hB huB hyB hTB
        have hZexists : ∃ R ∈ F, R ∩ T = {z} ∧ u ∉ R := by
          rcases hzE with hzA | hzB
          · exact extract_z A hA huA hzA hTA
          · exact extract_z B hB huB hzB hTB
        rcases hYexists with ⟨Q, hQ, hQT, huQ⟩
        rcases hZexists with ⟨R, hR, hRT, huR⟩
        exact Or.inr (Or.inl ⟨Q, hQ, hQT, huQ, R, hR, hRT, huR⟩)
end Transferred

namespace Transferred
theorem strict_u_free_full_trace_reduces_to_factor_or_singletons (F : Finset (Finset α)) (T C : Finset α) (u : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hT : T ∈ F) (ht : T.card = 3) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (huT : u ∉ T) (hC : C ∈ F) (hTC : T ⊂ C) (huC : u ∉ C) : (∃ C' ∈ F, T ⊂ C' ∧ C' ⊆ C ∧ u ∉ C' ∧ ∃ D ∈ F, D ⊂ C' ∧ u ∉ D ∧ T ∪ D = C') ∨ (∀ x ∈ T, ∃ Q ∈ F, Q ∩ T = {x} ∧ u ∉ Q) := by
    have hex : ∃ k : ℕ, ∃ D ∈ F, T ⊂ D ∧ D ⊆ C ∧ u ∉ D ∧ D.card = k := by
      exact ⟨C.card, C, hC, hTC, by intro a ha; exact ha, huC, rfl⟩
    let k := Nat.find hex
    rcases Nat.find_spec hex with ⟨C', hC'F, hTC', hC'C, huC', hcard'⟩
    have hk_le : ∀ E ∈ F, T ⊂ E → E ⊆ C → u ∉ E → k ≤ E.card := by
      intro E hEF hTE hEC huE
      exact Nat.find_min' hex ⟨E, hEF, hTE, hEC, huE, rfl⟩
    have hsubTC' : T ⊆ C' := (Finset.ssubset_iff_subset_ne.mp hTC').1
    have hneTC' : T ≠ C' := (Finset.ssubset_iff_subset_ne.mp hTC').2
    have hC'ne : C'.Nonempty := by
      have hTpos : 0 < T.card := by omega
      rcases Finset.card_pos.mp hTpos with ⟨a, haT⟩
      exact ⟨a, hsubTC' haT⟩
    have hnotirr : ¬ (∀ A ∈ F, ∀ B ∈ F, A ∪ B = C' → A = C' ∨ B = C') := by
      intro hirr
      have hres := incidence_minimizer_triple_exact_and_irreducible_trace_bound F hc hbad hmin T hT ht hno
      have hbound : (C' ∩ T).card ≤ 1 :=
        hres.2 C' hC'F hC'ne (Ne.symm hneTC') hirr
      have hinter : C' ∩ T = T := by
        ext a
        constructor
        · intro h
          exact (Finset.mem_inter.mp h).2
        · intro h
          exact Finset.mem_inter.mpr ⟨hsubTC' h, h⟩
      have hcard : (C' ∩ T).card = 3 := by
        rw [hinter, ht]
      omega
    push_neg at hnotirr
    rcases hnotirr with ⟨A, hAF, B, hBF, hAB, hAne, hBne⟩
    have hAC' : A ⊆ C' := by
      rw [← hAB]
      exact Finset.subset_union_left
    have hBC' : B ⊆ C' := by
      rw [← hAB]
      exact Finset.subset_union_right
    have hAss : A ⊂ C' := Finset.ssubset_iff_subset_ne.mpr ⟨hAC', hAne⟩
    have hBss : B ⊂ C' := Finset.ssubset_iff_subset_ne.mpr ⟨hBC', hBne⟩
    have huA : u ∉ A := fun h => huC' (hAC' h)
    have huB : u ∉ B := fun h => huC' (hBC' h)
    have singleton_from_member : ∀ (P : Finset α) (t : α), P ∈ F → u ∉ P → ¬ T ⊆ P → t ∈ P → t ∈ T → ∃ Q ∈ F, Q ∩ T = {t} ∧ u ∉ Q := by
      intro P t hPF huP hnotsub htP htT
      by_cases hsing : P ∩ T = {t}
      · exact ⟨P, hPF, hsing, huP⟩
      · have htInter : t ∈ P ∩ T := Finset.mem_inter.mpr ⟨htP, htT⟩
        have hother : ∃ s ∈ P ∩ T, s ≠ t := by
          by_contra hno
          push_neg at hno
          apply hsing
          ext a
          constructor
          · intro ha
            exact Finset.mem_singleton.mpr (hno a ha)
          · intro ha
            have hat : a = t := Finset.mem_singleton.mp ha
            subst a
            exact htInter
        rcases hother with ⟨s, hsInter, hst⟩
        have hts : t ≠ s := fun h => hst h.symm
        have htsub : ({t, s} : Finset α) ⊆ P ∩ T := by
          intro a ha
          rcases Finset.mem_insert.mp ha with hat | has
          · subst a
            exact htInter
          · have has' : a = s := Finset.mem_singleton.mp has
            subst a
            exact hsInter
        have hcard_pair : ({t, s} : Finset α).card = 2 := by
          have hnotmem : t ∉ ({s} : Finset α) := by
            intro h
            exact hts (Finset.mem_singleton.mp h)
          rw [Finset.card_insert_of_notMem hnotmem]
          simp
        have hge2 : 2 ≤ (P ∩ T).card := by
          have hc := Finset.card_le_card htsub
          omega
        have hle3 : (P ∩ T).card ≤ 3 := by
          have hc := Finset.card_le_card (Finset.inter_subset_right : P ∩ T ⊆ T)
          omega
        have hne3 : (P ∩ T).card ≠ 3 := by
          intro hc3
          have hinterT : P ∩ T = T := by
            exact Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : P ∩ T ⊆ T) (by omega)
          apply hnotsub
          intro a haT
          have haInter : a ∈ P ∩ T := by
            rw [hinterT]
            exact haT
          exact (Finset.mem_inter.mp haInter).1
        have hinter_card : (P ∩ T).card = 2 := by omega
        have hinter_pair : P ∩ T = {t, s} := by
          have heq : ({t, s} : Finset α) = P ∩ T :=
            Finset.eq_of_subset_of_card_le htsub (by rw [hinter_card, hcard_pair])
          exact heq.symm
        have hsplit := incidence_minimizer_no_exterior_pair_trace_split F hc hbad hmin T hT ht hno t s hts P hPF hinter_pair
        rcases hsplit with ⟨Q, hQF, R, hRF, hQt, hRs, hQR⟩
        have hQP : Q ⊆ P := by
          rw [← hQR]
          exact Finset.subset_union_left
        have huQ : u ∉ Q := fun h => huP (hQP h)
        exact ⟨Q, hQF, hQt, huQ⟩
    by_cases hAT : T ⊆ A
    · have hAeqT : A = T := by
        by_contra hATne
        have hTA : T ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hAT, fun h => hATne h.symm⟩
        have hkA : k ≤ A.card := hk_le A hAF hTA (Finset.Subset.trans hAC' hC'C) huA
        have hlt : A.card < C'.card := Finset.card_lt_card hAss
        have hC'card : C'.card = k := hcard'
        omega
      left
      refine ⟨C', hC'F, hTC', by intro a ha; exact hC'C ha, huC', B, hBF, hBss, huB, ?_⟩
      rw [hAeqT] at hAB
      exact hAB
    · by_cases hBT : T ⊆ B
      · have hBeqT : B = T := by
          by_contra hBTne
          have hTB : T ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hBT, fun h => hBTne h.symm⟩
          have hkB : k ≤ B.card := hk_le B hBF hTB (Finset.Subset.trans hBC' hC'C) huB
          have hlt : B.card < C'.card := Finset.card_lt_card hBss
          have hC'card : C'.card = k := hcard'
          omega
        left
        refine ⟨C', hC'F, hTC', by intro a ha; exact hC'C ha, huC', A, hAF, hAss, huA, ?_⟩
        rw [hBeqT] at hAB
        rw [Finset.union_comm] at hAB
        exact hAB
      · right
        intro x hxT
        have hxC' : x ∈ C' := hsubTC' hxT
        have hxAB : x ∈ A ∪ B := by
          rw [hAB]
          exact hxC'
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · exact singleton_from_member A x hAF huA hAT hxA hxT
        · exact singleton_from_member B x hBF huB hBT hxB hxT
end Transferred

namespace Transferred
theorem erase_projection_card_collision_identity (F : Finset (Finset α)) (u : α) :
        (F.image (fun A : Finset α => A.erase u)).card =
          F.card - (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F)).card := by
    let P : Finset (Finset α) :=
      F.filter (fun A => u ∈ A ∧ A.erase u ∈ F)
    let G : Finset (Finset α) := F \ P
    have herase_self : ∀ {S : Finset α}, u ∉ S → S.erase u = S := by
      intro S hS
      ext x
      constructor
      · intro hx
        exact (Finset.mem_erase.mp hx).2
      · intro hx
        exact Finset.mem_erase.mpr ⟨fun hxu => hS (hxu ▸ hx), hx⟩
    have hPsub : P ⊆ F := by
      intro A hA
      exact (Finset.mem_filter.mp hA).1
    have hGcard : G.card = F.card - P.card :=
      Finset.card_sdiff_of_subset hPsub
    have himg :
        Finset.image (fun A : Finset α => A.erase u) F =
          Finset.image (fun A : Finset α => A.erase u) G := by
      ext S
      constructor
      · intro hS
        rcases Finset.mem_image.mp hS with ⟨A, hAF, rfl⟩
        by_cases hAP : A ∈ P
        · have hAin : u ∈ A ∧ A.erase u ∈ F :=
            (Finset.mem_filter.mp hAP).2
          let A' : Finset α := A.erase u
          have hA'F : A' ∈ F := hAin.2
          have huA' : u ∉ A' := by
            intro hmem
            exact (Finset.mem_erase.mp hmem).1 rfl
          have hA'notP : A' ∉ P := by
            intro h
            exact huA' (Finset.mem_filter.mp h).2.1
          have hA'G : A' ∈ G :=
            Finset.mem_sdiff.mpr ⟨hA'F, hA'notP⟩
          refine Finset.mem_image.mpr ⟨A', hA'G, ?_⟩
          exact herase_self huA'
        · have hAG : A ∈ G :=
            Finset.mem_sdiff.mpr ⟨hAF, hAP⟩
          exact Finset.mem_image.mpr ⟨A, hAG, rfl⟩
      · intro hS
        rcases Finset.mem_image.mp hS with ⟨A, hAG, rfl⟩
        have hAF : A ∈ F := (Finset.mem_sdiff.mp hAG).1
        exact Finset.mem_image.mpr ⟨A, hAF, rfl⟩
    have hinj :
        Set.InjOn (fun A : Finset α => A.erase u) (↑G : Set (Finset α)) := by
      intro A hA B hB hEq
      have hAG : A ∈ G := hA
      have hBG : B ∈ G := hB
      have hAF : A ∈ F := (Finset.mem_sdiff.mp hAG).1
      have hBF : B ∈ F := (Finset.mem_sdiff.mp hBG).1
      have hAnotP : A ∉ P := (Finset.mem_sdiff.mp hAG).2
      have hBnotP : B ∉ P := (Finset.mem_sdiff.mp hBG).2
      have hEq' : A.erase u = B.erase u := hEq
      by_cases hAu : u ∈ A
      · by_cases hBu : u ∈ B
        · ext x
          by_cases hxu : x = u
          · subst x
            exact iff_of_true hAu hBu
          · constructor
            · intro hxA
              have hxEA : x ∈ A.erase u :=
                Finset.mem_erase.mpr ⟨hxu, hxA⟩
              rw [hEq'] at hxEA
              exact (Finset.mem_erase.mp hxEA).2
            · intro hxB
              have hxEB : x ∈ B.erase u :=
                Finset.mem_erase.mpr ⟨hxu, hxB⟩
              rw [← hEq'] at hxEB
              exact (Finset.mem_erase.mp hxEB).2
        · have hBerase : B.erase u = B := herase_self hBu
          have hAeraseF : A.erase u ∈ F := by
            have hEqF : A.erase u = B := hEq'.trans hBerase
            rw [hEqF]
            exact hBF
          have hAP : A ∈ P :=
            Finset.mem_filter.mpr ⟨hAF, hAu, hAeraseF⟩
          exact False.elim (hAnotP hAP)
      · by_cases hBu : u ∈ B
        · have hAerase : A.erase u = A := herase_self hAu
          have hAeraseF : A.erase u ∈ F := by
            rw [hAerase]
            exact hAF
          have hBeraseF : B.erase u ∈ F := by
            have hEqB : B.erase u = A.erase u := hEq'.symm
            rw [hEqB]
            exact hAeraseF
          have hBP : B ∈ P :=
            Finset.mem_filter.mpr ⟨hBF, hBu, hBeraseF⟩
          exact False.elim (hBnotP hBP)
        · have hAerase : A.erase u = A := herase_self hAu
          have hBerase : B.erase u = B := herase_self hBu
          calc
            A = A.erase u := hAerase.symm
            _ = B.erase u := hEq'
            _ = B := hBerase
    have hcardG :
        (Finset.image (fun A : Finset α => A.erase u) G).card = G.card :=
      Finset.card_image_of_injOn hinj
    have hcard :
        (Finset.image (fun A : Finset α => A.erase u) F).card =
          F.card - P.card := by
      rw [himg, hcardG, hGcard]
    simpa [P] using hcard
end Transferred

namespace Transferred
theorem erase_projection_weighted_frequency_identity (F : Finset (Finset α)) (u w : α) (huw : u ≠ w) : 2 * freq (F.image (fun A : Finset α => A.erase u)) w = 2 * freq F w - 2 * (F.filter (fun A : Finset α => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card := by
    let Fw : Finset (Finset α) := F.filter (fun A => w ∈ A)
    let Cw : Finset (Finset α) := F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)
    have hImage :
        (F.image (fun A : Finset α => A.erase u)).filter (fun S => w ∈ S) =
          Fw.image (fun A : Finset α => A.erase u) := by
      ext S
      constructor
      · intro hS
        have hS' := Finset.mem_filter.mp hS
        rcases Finset.mem_image.mp hS'.1 with ⟨A, hAF, rfl⟩
        have hwErase : w ∈ A.erase u := hS'.2
        have hwA : w ∈ A := (Finset.mem_erase.mp hwErase).2
        have hA : A ∈ Fw := Finset.mem_filter.mpr ⟨hAF, hwA⟩
        exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
      · intro hS
        rcases Finset.mem_image.mp hS with ⟨A, hA, rfl⟩
        have hA' := Finset.mem_filter.mp hA
        have hAF : A ∈ F := hA'.1
        have hwA : w ∈ A := hA'.2
        have hwErase : w ∈ A.erase u :=
          Finset.mem_erase.mpr ⟨Ne.symm huw, hwA⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨A, hAF, rfl⟩, hwErase⟩
    have hCollision :
        Fw.filter (fun A => u ∈ A ∧ A.erase u ∈ Fw) = Cw := by
      ext A
      constructor
      · intro hA
        have hA' := Finset.mem_filter.mp hA
        have hAinFw : A ∈ Fw := hA'.1
        have huA : u ∈ A := hA'.2.1
        have hdelFw : A.erase u ∈ Fw := hA'.2.2
        have hAF : A ∈ F := (Finset.mem_filter.mp hAinFw).1
        have hwA : w ∈ A := (Finset.mem_filter.mp hAinFw).2
        have hdelF : A.erase u ∈ F :=
          (Finset.mem_filter.mp hdelFw).1
        exact Finset.mem_filter.mpr
          ⟨hAF, ⟨huA, hdelF, hwA⟩⟩
      · intro hA
        have hA' := Finset.mem_filter.mp hA
        have hAF : A ∈ F := hA'.1
        have huA : u ∈ A := hA'.2.1
        have hdelF : A.erase u ∈ F := hA'.2.2.1
        have hwA : w ∈ A := hA'.2.2.2
        have hAinFw : A ∈ Fw :=
          Finset.mem_filter.mpr ⟨hAF, hwA⟩
        have hdelFw : A.erase u ∈ Fw := by
          refine Finset.mem_filter.mpr ⟨hdelF, ?_⟩
          exact Finset.mem_erase.mpr ⟨Ne.symm huw, hwA⟩
        exact Finset.mem_filter.mpr
          ⟨hAinFw, ⟨huA, hdelFw⟩⟩
    have hFreq :
        freq (F.image (fun A : Finset α => A.erase u)) w =
          (Fw.image (fun A : Finset α => A.erase u)).card := by
      unfold freq
      rw [hImage]
    have hbase := erase_projection_card_collision_identity Fw u
    rw [hCollision] at hbase
    have hfreq :
        freq (F.image (fun A : Finset α => A.erase u)) w =
          freq F w - Cw.card := by
      rw [hFreq, hbase]
      rfl
    have hCsub : Cw ⊆ Fw := by
      intro A hA
      have hA' := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨hA'.1, hA'.2.2.2⟩
    have hle : Cw.card ≤ freq F w := by
      exact Finset.card_le_card hCsub
    rw [hfreq]
    change 2 * (freq F w - Cw.card) =
      2 * freq F w - 2 * Cw.card
    omega
end Transferred

namespace Transferred
theorem projected_abundance_collision_budget (F : Finset (Finset α)) (u w : α) (huw : u ≠ w) (h : Abundant (F.image (fun A : Finset α => A.erase u)) w) : F.card + 2 * (F.filter fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A).card ≤ (F.filter fun A => u ∈ A ∧ A.erase u ∈ F).card + 2 * freq F w := by
    let c : ℕ := (F.filter fun A => u ∈ A ∧ A.erase u ∈ F).card
    let cw : ℕ := (F.filter fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A).card
    have hc_le : c ≤ F.card := by
      dsimp [c]
      exact Finset.card_le_card (Finset.filter_subset _ F)
    have hcw_le : 2 * cw ≤ 2 * freq F w := by
      have hsubset :
          F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A) ⊆
            F.filter (fun A => w ∈ A) := by
        intro A hA
        have hA' := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨hA'.1, hA'.2.2.2⟩
      have hcw_freq : cw ≤ freq F w := by
        dsimp [cw, freq]
        exact Finset.card_le_card hsubset
      exact Nat.mul_le_mul_left 2 hcw_freq
    have hcard := erase_projection_card_collision_identity F u
    have hweighted := erase_projection_weighted_frequency_identity F u w huw
    change (F.image (fun A : Finset α => A.erase u)).card ≤
        2 * freq (F.image (fun A : Finset α => A.erase u)) w at h
    rw [hcard, hweighted] at h
    dsimp [c, cw] at *
    omega
end Transferred

namespace Transferred
theorem projected_abundance_lifts_or_forces_full_trace_collision (F : Finset (Finset α)) (T : Finset α) (u w : α) (hc : UC F) (hT : T ∈ F) (huT : u ∉ T) (huw : u ≠ w) (hproj : Abundant (F.image (fun A : Finset α => A.erase u)) w) : Abundant F w ∨ ∃ B ∈ F, u ∈ B ∧ B.erase u ∈ F ∧ T ⊆ B := by
    by_cases hwin : Abundant F w
    · exact Or.inl hwin
    · let c : ℕ := (F.filter fun A => u ∈ A ∧ A.erase u ∈ F).card
      let cw : ℕ := (F.filter fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A).card
      have hbudget := projected_abundance_collision_budget F u w huw hproj
      change F.card + 2 * cw ≤ c + 2 * freq F w at hbudget
      have hnot : ¬ F.card ≤ 2 * freq F w := by
        simpa [Abundant] using hwin
      have hlt : 2 * freq F w < F.card := Nat.lt_of_not_ge hnot
      have hcpos : 0 < c := by
        omega
      have hfilterpos : 0 < (F.filter fun A => u ∈ A ∧ A.erase u ∈ F).card := by
        simpa [c] using hcpos
      obtain ⟨A, hA⟩ := Finset.card_pos.mp hfilterpos
      have hAmem := Finset.mem_filter.mp hA
      have hAF : A ∈ F := hAmem.1
      have huA : u ∈ A := hAmem.2.1
      have hAdelF : A.erase u ∈ F := hAmem.2.2
      let B : Finset α := A ∪ T
      have hBF : B ∈ F := by
        dsimp [B]
        exact hc A hAF T hT
      have huB : u ∈ B := by
        dsimp [B]
        exact Finset.mem_union.mpr (Or.inl huA)
      have hTB : T ⊆ B := by
        dsimp [B]
        exact Finset.subset_union_right
      have hBdel_eq : B.erase u = (A.erase u) ∪ T := by
        dsimp [B]
        ext a
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · intro h
          rcases h with ⟨hane, hAuT⟩
          rcases hAuT with hAa | haT
          · exact Or.inl ⟨hane, hAa⟩
          · exact Or.inr haT
        · intro h
          rcases h with h1 | h2
          · exact ⟨h1.1, Or.inl h1.2⟩
          · exact ⟨fun hau => huT (hau ▸ h2), Or.inr h2⟩
      have hBdelF : B.erase u ∈ F := by
        rw [hBdel_eq]
        exact hc (A.erase u) hAdelF T hT
      exact Or.inr ⟨B, hBF, huB, hBdelF, hTB⟩
end Transferred

namespace Transferred
theorem dominated_projected_image_not_abundant_at_dominator (F : Finset (Finset α)) (u x : α) (hux : u ≠ x) (hbad : ¬ Winner F) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) : ¬ Abundant (F.image (fun A : Finset α => A.erase u)) x := by
    intro hproj
    have hbudget := projected_abundance_collision_budget F u x hux hproj
    have hfilter :
        (F.filter fun A => u ∈ A ∧ A.erase u ∈ F ∧ x ∈ A) =
          (F.filter fun A => u ∈ A ∧ A.erase u ∈ F) := by
      apply Finset.filter_congr
      intro A hA
      constructor
      · intro h
        exact ⟨h.1, h.2.1⟩
      · intro h
        exact ⟨h.1, h.2, hdom A hA h.1⟩
    rw [hfilter] at hbudget
    have hle : F.card ≤ 2 * freq F x := by
      omega
    have hxnot : ¬ Abundant F x := by
      intro hx
      exact hbad ⟨x, hx⟩
    exact hxnot hle
end Transferred

namespace Transferred
theorem projected_abundance_yields_dominated_full_trace_collision_avoiding_witness (F : Finset (Finset α)) (T : Finset α) (u w x : α) (hc : UC F) (hbad : ¬ Winner F) (hT : T ∈ F) (huT : u ∉ T) (hwT : w ∉ T) (huw : u ≠ w) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hproj : Abundant (F.image (fun A : Finset α => A.erase u)) w) : ∃ B ∈ F, u ∈ B ∧ B.erase u ∈ F ∧ T ⊆ B ∧ w ∉ B ∧ x ∈ B := by
    have hbudget := projected_abundance_collision_budget F u w huw hproj
    have hwlt : 2 * freq F w < F.card := by
      have hwnot : ¬ F.card ≤ 2 * freq F w := by
        intro hle
        exact hbad ⟨w, hle⟩
      omega
    have hcwlt :
        (F.filter fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A).card <
          (F.filter fun A => u ∈ A ∧ A.erase u ∈ F).card := by
      omega
    have hmem := Finset.exists_mem_notMem_of_card_lt_card hcwlt
    rcases hmem with ⟨e, heC, heNotCw⟩
    have heF : e ∈ F := (Finset.mem_filter.mp heC).1
    have hue : u ∈ e := (Finset.mem_filter.mp heC).2.1
    have hedel : e.erase u ∈ F := (Finset.mem_filter.mp heC).2.2
    have hwe : w ∉ e := by
      intro hw_e
      exact heNotCw (Finset.mem_filter.mpr ⟨heF, hue, hedel, hw_e⟩)
    have hxe : x ∈ e := hdom e heF hue
    have hdelB : (e ∪ T).erase u = e.erase u ∪ T := by
      ext a
      constructor
      · intro ha
        have hane := (Finset.mem_erase.mp ha).1
        have hmem := Finset.mem_union.mp (Finset.mem_erase.mp ha).2
        cases hmem with
        | inl hea =>
            exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hane, hea⟩))
        | inr hta =>
            exact Finset.mem_union.mpr (Or.inr hta)
      · intro ha
        apply Finset.mem_erase.mpr
        constructor
        · intro hau
          cases Finset.mem_union.mp ha with
          | inl heda =>
              have h := Finset.mem_erase.mp heda
              exact h.1 hau
          | inr hta =>
              exact huT (hau ▸ hta)
        · cases Finset.mem_union.mp ha with
          | inl heda =>
              have h := Finset.mem_erase.mp heda
              exact Finset.mem_union.mpr (Or.inl h.2)
          | inr hta =>
              exact Finset.mem_union.mpr (Or.inr hta)
    refine ⟨e ∪ T, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hc e heF T hT
    · exact Finset.mem_union.mpr (Or.inl hue)
    · rw [hdelB]
      exact hc (e.erase u) hedel T hT
    · intro t ht
      exact Finset.mem_union.mpr (Or.inr ht)
    · intro hwB
      cases Finset.mem_union.mp hwB with
      | inl hwe' => exact hwe hwe'
      | inr hwt' => exact hwT hwt'
    · exact Finset.mem_union.mpr (Or.inl hxe)
end Transferred

namespace Transferred
theorem erase_projection_winner_for_occurring_outside_triple (F : Finset (Finset α)) (T : Finset α) (u : α) (hc : UC F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hT : T ∈ F) (ht : T.card = 3) (huT : u ∉ T) (hu : ∃ A ∈ F, u ∈ A) : Winner (F.image (fun A : Finset α => A.erase u)) := by
    let g : Finset α → Finset α := fun A => A.erase u
    let G : Finset (Finset α) := F.image g
    have hsum_le_sum_nat :
        ∀ (S : Finset (Finset α)) (f h : Finset α → ℕ),
          (∀ x ∈ S, f x ≤ h x) →
          (∑ x ∈ S, f x) ≤ ∑ x ∈ S, h x := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro f h hpoint
          simp
      | insert a S ha ih =>
          intro f h hpoint
          have ha_le : f a ≤ h a := hpoint a (by simp)
          have hS_le : (∑ x ∈ S, f x) ≤ ∑ x ∈ S, h x :=
            ih f h (fun x hx => hpoint x (Finset.mem_insert_of_mem hx))
          calc
            (∑ x ∈ insert a S, f x) = f a + ∑ x ∈ S, f x :=
              Finset.sum_insert ha
            _ ≤ h a + ∑ x ∈ S, h x := by omega
            _ = ∑ x ∈ insert a S, h x := (Finset.sum_insert ha).symm
    have hGuc : UC G := by
      intro A hA B hB
      rcases Finset.mem_image.mp hA with ⟨A0, hA0, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨B0, hB0, rfl⟩
      refine Finset.mem_image.mpr ⟨A0 ∪ B0, hc A0 hA0 B0 hB0, ?_⟩
      dsimp [g]
      ext a
      constructor
      · intro h
        rcases Finset.mem_erase.mp h with ⟨hne, hmem⟩
        rcases Finset.mem_union.mp hmem with hA' | hB'
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hne, hA'⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hne, hB'⟩))
      · intro h
        rcases Finset.mem_union.mp h with hA' | hB'
        · rcases Finset.mem_erase.mp hA' with ⟨hne, hmem⟩
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union.mpr (Or.inl hmem)⟩
        · rcases Finset.mem_erase.mp hB' with ⟨hne, hmem⟩
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union.mpr (Or.inr hmem)⟩
    have hTG : T ∈ G := by
      refine Finset.mem_image.mpr ⟨T, hT, ?_⟩
      dsimp [g]
      exact Finset.erase_eq_of_notMem huT
    have hTpos : 0 < T.card := by omega
    have hTne : T.Nonempty := Finset.card_pos.mp hTpos
    by_contra hnot
    have hminG : (∑ A ∈ F, A.card) ≤ ∑ B ∈ G, B.card :=
      hmin G hGuc ⟨T, hTG, hTne, by omega⟩ hnot
    have hmaps : ∀ A ∈ F, g A ∈ G := by
      intro A hA
      exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
    have hfiber :
        (∑ B ∈ G, ∑ A ∈ F.filter (fun A => g A = B), (g A).card) =
          ∑ A ∈ F, (g A).card := by
      exact Finset.sum_fiberwise_of_maps_to (s := F) (t := G) (g := g) hmaps
        (fun A => (g A).card)
    have hfiberTerm :
        ∀ B ∈ G, B.card ≤
          ∑ A ∈ F.filter (fun A => g A = B), (g A).card := by
      intro B hB
      rcases Finset.mem_image.mp hB with ⟨A0, hA0, hA0B⟩
      have hfibmem : A0 ∈ F.filter (fun A => g A = B) :=
        Finset.mem_filter.mpr ⟨hA0, hA0B⟩
      have hsumErase :
          (∑ A ∈ (F.filter (fun A => g A = B)).erase A0, (g A).card) +
              (g A0).card =
            ∑ A ∈ F.filter (fun A => g A = B), (g A).card :=
        Finset.sum_erase_add (s := F.filter (fun A => g A = B)) (a := A0)
          (f := fun A => (g A).card) hfibmem
      have hcardgA0 : (g A0).card = B.card := congrArg Finset.card hA0B
      omega
    have hg_le : ∀ A ∈ F, (g A).card ≤ A.card := by
      intro A hA
      by_cases huA : u ∈ A
      · have hcard : (g A).card = A.card - 1 := by
          dsimp [g]
          exact Finset.card_erase_of_mem huA
        calc
          (g A).card = A.card - 1 := hcard
          _ ≤ A.card := Nat.sub_le A.card 1
      · have herase : A.erase u = A := Finset.erase_eq_of_notMem huA
        have hcard : (g A).card = A.card := by
          dsimp [g]
          exact congrArg Finset.card herase
        calc
          (g A).card = A.card := hcard
          _ ≤ A.card := le_rfl
    rcases hu with ⟨A0, hA0, huA0⟩
    have hA0pos : 0 < A0.card := Finset.card_pos.mpr ⟨u, huA0⟩
    have hdelA0card : (g A0).card = A0.card - 1 := by
      dsimp [g]
      exact Finset.card_erase_of_mem huA0
    have hA0lt : (g A0).card < A0.card := by
      omega
    have hrest_le :
        (∑ A ∈ F.erase A0, (g A).card) ≤ ∑ A ∈ F.erase A0, A.card := by
      exact hsum_le_sum_nat (F.erase A0)
        (fun A => (g A).card) (fun A => A.card)
        (fun A hA => hg_le A (Finset.mem_erase.mp hA).2)
    have hsumEraseG :
        (∑ A ∈ F.erase A0, (g A).card) + (g A0).card =
          ∑ A ∈ F, (g A).card :=
      Finset.sum_erase_add (s := F) (a := A0)
        (f := fun A => (g A).card) hA0
    have hsumEraseId :
        (∑ A ∈ F.erase A0, A.card) + A0.card =
          ∑ A ∈ F, A.card :=
      Finset.sum_erase_add (s := F) (a := A0)
        (f := fun A => A.card) hA0
    have hsumFlt :
        (∑ A ∈ F, (g A).card) < ∑ A ∈ F, A.card := by
      omega
    have hsumGle :
        (∑ B ∈ G, B.card) ≤ ∑ A ∈ F, (g A).card := by
      calc
        (∑ B ∈ G, B.card)
            ≤ ∑ B ∈ G,
                ∑ A ∈ F.filter (fun A => g A = B), (g A).card :=
              hsum_le_sum_nat G (fun B => B.card)
                (fun B => ∑ A ∈ F.filter (fun A => g A = B), (g A).card)
                hfiberTerm
        _ = ∑ A ∈ F, (g A).card := hfiber
    have hsumGlt :
        (∑ B ∈ G, B.card) < ∑ A ∈ F, A.card :=
      lt_of_le_of_lt hsumGle hsumFlt
    exact (not_lt_of_ge hminG) hsumGlt
end Transferred

namespace Transferred
theorem dominated_projected_nondominator_triple_abundance_forces_trace_avoiding_collision (F : Finset (Finset α)) (T : Finset α) (u w x : α) (hbad : ¬ Winner F) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (huT : u ∉ T) (hwT : w ∈ T) (hxT : x ∈ T) (hwx : w ≠ x) (hproj : Abundant (F.image (fun A : Finset α => A.erase u)) w) : ∃ A ∈ F, u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A ∧ x ∈ A := by
    have huw : u ≠ w := by
      intro h
      apply huT
      rw [h]
      exact hwT
    let P : Finset (Finset α) := F.filter (fun A => u ∈ A ∧ A.erase u ∈ F)
    let Q : Finset (Finset α) := F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)
    have hbud := projected_abundance_collision_budget F u w huw hproj
    change F.card + 2 * Q.card ≤ P.card + 2 * freq F w at hbud
    have hsub : Q ⊆ P := by
      intro A hA
      simp only [Q, Finset.mem_filter] at hA
      simp only [P, Finset.mem_filter]
      exact ⟨hA.1, hA.2.1, hA.2.2.1⟩
    have hQleP : Q.card ≤ P.card := Finset.card_le_card hsub
    have hne : Q.card ≠ P.card := by
      intro heq
      have hineq : F.card + 2 * Q.card ≤ P.card + 2 * freq F w := hbud
      rw [heq] at hineq
      have hab : Abundant F w := by
        dsimp [Abundant]
        omega
      exact hbad ⟨w, hab⟩
    have hlt : Q.card < P.card := lt_of_le_of_ne hQleP hne
    obtain ⟨A, hAP, hAnQ⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hAP' := hAP
    simp only [P, Finset.mem_filter] at hAP'
    have hAF : A ∈ F := hAP'.1
    have huA : u ∈ A := hAP'.2.1
    have hdel : A.erase u ∈ F := hAP'.2.2
    have hwA : w ∉ A := by
      intro hwA
      apply hAnQ
      simp only [Q, Finset.mem_filter]
      exact ⟨hAF, huA, hdel, hwA⟩
    have hxA : x ∈ A := hdom A hAF huA
    exact ⟨A, hAF, huA, hdel, hwA, hxA⟩
end Transferred

namespace Transferred
theorem triple_point_projection_abundance_forces_dominated_singleton_generator (F : Finset (Finset α)) (T : Finset α) (u x w : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hT : T ∈ F) (ht : T.card = 3) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (hxT : x ∈ T) (hwT : w ∈ T) (huT : u ∉ T) (hwx : w ≠ x) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hproj : Abundant (F.image (fun A : Finset α => A.erase u)) w) : ∃ P ∈ F, ∃ B ∈ F, u ∈ P ∧ P ∩ T = {x} ∧ P ⊂ B ∧ (∀ A ∈ F, ∀ C ∈ F, A ∪ C = P → A = P ∨ C = P) ∧ u ∈ B ∧ B.erase u ∈ F ∧ T ⊆ B := by
    obtain ⟨A, hAF, huA, hdelA, hwA, hxA⟩ := dominated_projected_nondominator_triple_abundance_forces_trace_avoiding_collision F T u w x hbad hdom huT hwT hxT hwx hproj
    let B : Finset α := A ∪ T
    have hB : B ∈ F := hc A hAF T hT
    have huB : u ∈ B := by
      dsimp [B]
      exact Finset.mem_union.mpr (Or.inl huA)
    have hTB : T ⊆ B := by
      intro v hv
      dsimp [B]
      exact Finset.mem_union.mpr (Or.inr hv)
    have hBeq : B.erase u = A.erase u ∪ T := by
      ext v
      simp only [B, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hvu, hvAorT⟩
        rcases hvAorT with hvA | hvT
        · exact Or.inl ⟨hvu, hvA⟩
        · exact Or.inr hvT
      · intro h
        rcases h with ⟨hvu, hvA⟩ | hvT
        · exact ⟨hvu, Or.inl hvA⟩
        · refine ⟨?_, Or.inr hvT⟩
          intro hvu
          subst v
          exact huT hvT
    have hBdel : B.erase u ∈ F := by
      rw [hBeq]
      exact hc (A.erase u) hdelA T hT
    have hgen := full_trace_collision_contains_dominated_singleton_generator F T u x B hc hbad hmin hT ht hno hxT huT hB huB hTB hdom
    obtain ⟨P, hPF, huP, hPT, hPB, hirr⟩ := hgen
    exact ⟨P, hPF, B, hB, huP, hPT, hPB, hirr, huB, hBdel, hTB⟩
end Transferred

namespace Transferred
theorem dominated_projected_triple_point_forces_strict_collision_margin (F : Finset (Finset α)) (T : Finset α) (u w x : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hT : T ∈ F) (ht : T.card = 3) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (hxT : x ∈ T) (hwT : w ∈ T) (hwx : w ≠ x) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hproj : Abundant (F.image (fun A : Finset α => A.erase u)) w) : 2 * (F.filter (fun A : Finset α => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card < (F.filter (fun A : Finset α => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F)).card := by
    have h_exact := incidence_minimizer_triple_exact_and_irreducible_trace_bound F hc hbad hmin T hT ht hno
    have hw_exact : 2 * freq F w + 1 = F.card := h_exact.1 w hwT
    have huw : u ≠ w := by
      intro h
      apply huT
      rw [h]
      exact hwT
    have hbudget := projected_abundance_collision_budget F u w huw hproj
    have hc1 :
        (F.filter (fun A : Finset α => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card =
          (F.filter (fun A : Finset α => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card := by
      apply congrArg Finset.card
      ext A
      simp only [Finset.mem_filter]
      constructor
      · intro h
        rcases h with ⟨hAF, hxA, huA, hdel, hwA⟩
        exact ⟨hAF, huA, hdel, hwA⟩
      · intro h
        rcases h with ⟨hAF, huA, hdel, hwA⟩
        exact ⟨hAF, hdom A hAF huA, huA, hdel, hwA⟩
    have hc2 :
        (F.filter (fun A : Finset α => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F)).card =
          (F.filter (fun A : Finset α => u ∈ A ∧ A.erase u ∈ F)).card := by
      apply congrArg Finset.card
      ext A
      simp only [Finset.mem_filter]
      constructor
      · intro h
        rcases h with ⟨hAF, hxA, huA, hdel⟩
        exact ⟨hAF, huA, hdel⟩
      · intro h
        rcases h with ⟨hAF, huA, hdel⟩
        exact ⟨hAF, hdom A hAF huA, huA, hdel⟩
    rw [hc1, hc2]
    omega
end Transferred

namespace Transferred
theorem strict_margin_forces_second_w_free_u_collision (F : Finset (Finset α)) (T : Finset α) (u x w : α) (A : Finset α) (hc : UC F) (hT : T ∈ F) (hwT : w ∈ T) (huT : u ∉ T) (hdom : ∀ C ∈ F, u ∈ C → x ∈ C) (hA : A ∈ F) (huA : u ∈ A) (hAdel : A.erase u ∈ F) (hwA : w ∉ A) (hstrict : 2 * (F.filter fun C => x ∈ C ∧ u ∈ C ∧ C.erase u ∈ F ∧ w ∈ C).card < (F.filter fun C => x ∈ C ∧ u ∈ C ∧ C.erase u ∈ F).card) : ∃ B ∈ F, B ≠ A ∧ x ∈ B ∧ u ∈ B ∧ B.erase u ∈ F ∧ w ∉ B := by
    let Q : Finset (Finset α) :=
      F.filter (fun C => x ∈ C ∧ u ∈ C ∧ C.erase u ∈ F ∧ w ∈ C)
    let Call : Finset (Finset α) :=
      F.filter (fun C => x ∈ C ∧ u ∈ C ∧ C.erase u ∈ F)
    have hB0 : A ∪ T ∈ F := hc A hA T hT
    have huB0 : u ∈ A ∪ T := Finset.mem_union.mpr (Or.inl huA)
    have hwB0 : w ∈ A ∪ T := Finset.mem_union.mpr (Or.inr hwT)
    have hxB0 : x ∈ A ∪ T := hdom (A ∪ T) hB0 huB0
    have hB0erase : (A ∪ T).erase u = A.erase u ∪ T := by
      ext v
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · intro h
        rcases h with ⟨hvne, hv⟩
        rcases hv with hvA | hvT
        · exact Or.inl ⟨hvne, hvA⟩
        · exact Or.inr hvT
      · intro h
        rcases h with ⟨hvne, hvA⟩ | hvT
        · exact ⟨hvne, Or.inl hvA⟩
        · have hvne : v ≠ u := by
            intro hvu
            apply huT
            rw [← hvu]
            exact hvT
          exact ⟨hvne, Or.inr hvT⟩
    have hB0del : (A ∪ T).erase u ∈ F := by
      rw [hB0erase]
      exact hc (A.erase u) hAdel T hT
    have hB0Q : A ∪ T ∈ Q := by
      refine Finset.mem_filter.mpr ⟨hB0, ?_⟩
      exact ⟨hxB0, huB0, hB0del, hwB0⟩
    have hQpos : 0 < Q.card := Finset.card_pos.mpr ⟨A ∪ T, hB0Q⟩
    have hxA : x ∈ A := hdom A hA huA
    have hACall : A ∈ Call := by
      refine Finset.mem_filter.mpr ⟨hA, ?_⟩
      exact ⟨hxA, huA, hAdel⟩
    have hAnotQ : A ∉ Q := by
      intro hAQ
      rcases Finset.mem_filter.mp hAQ with ⟨hAF, hpred⟩
      rcases hpred with ⟨hxA', huA', hAdel', hwA'⟩
      exact hwA hwA'
    have hstrict' : 2 * Q.card < Call.card := hstrict
    have hInsertCard : (insert A Q).card = Q.card + 1 :=
      Finset.card_insert_of_notMem hAnotQ
    have hlt : (insert A Q).card < Call.card := by
      rw [hInsertCard]
      omega
    obtain ⟨B, hBCall, hBnot⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (s := insert A Q) (t := Call) hlt
    rcases Finset.mem_filter.mp hBCall with ⟨hBF, hBpred⟩
    rcases hBpred with ⟨hxB, huB, hBdel⟩
    have hBneA : B ≠ A := by
      intro hBA
      apply hBnot
      rw [hBA]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    have hBnotQ : B ∉ Q := by
      intro hBQ
      apply hBnot
      exact Finset.mem_insert.mpr (Or.inr hBQ)
    have hwB : w ∉ B := by
      intro hwBmem
      apply hBnotQ
      refine Finset.mem_filter.mpr ⟨hBF, ?_⟩
      exact ⟨hxB, huB, hBdel, hwBmem⟩
    exact ⟨B, hBF, hBneA, hxB, huB, hBdel, hwB⟩
end Transferred

namespace Transferred
theorem incomparable_w_free_collisions_join_below_common_triple_union (F : Finset (Finset α)) (T A A' : Finset α) (u w : α) (hc : UC F) (hA : A ∈ F) (hA' : A' ∈ F) (hAdel : A.erase u ∈ F) (hA'del : A'.erase u ∈ F) (huA : u ∈ A) (huA' : u ∈ A') (hwT : w ∈ T) (hwA : w ∉ A) (hwA' : w ∉ A') (hsame : A ∪ T = A' ∪ T) (hnsub : ¬ A ⊆ A') (hnsub' : ¬ A' ⊆ A) : (A ∪ A') ∈ F ∧ ((A ∪ A').erase u) ∈ F ∧ u ∈ (A ∪ A') ∧ w ∉ (A ∪ A') ∧ (A ∪ A') ⊂ (A ∪ T) ∧ A ⊂ (A ∪ A') ∧ A' ⊂ (A ∪ A') := by
    have hUnion : A ∪ A' ∈ F := hc A hA A' hA'
    have hErase : (A ∪ A').erase u = A.erase u ∪ A'.erase u := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · intro h
        rcases h with ⟨hne, hxA | hxA'⟩
        · exact Or.inl ⟨hne, hxA⟩
        · exact Or.inr ⟨hne, hxA'⟩
      · intro h
        rcases h with ⟨hne, hxA⟩ | ⟨hne, hxA'⟩
        · exact ⟨hne, Or.inl hxA⟩
        · exact ⟨hne, Or.inr hxA'⟩
    have hEraseF : (A ∪ A').erase u ∈ F := by
      rw [hErase]
      exact hc (A.erase u) hAdel (A'.erase u) hA'del
    have huUnion : u ∈ A ∪ A' :=
      Finset.mem_union.mpr (Or.inl huA)
    have hwUnion : w ∉ A ∪ A' := by
      intro hmem
      rcases Finset.mem_union.mp hmem with hmemA | hmemA'
      · exact hwA hmemA
      · exact hwA' hmemA'
    have hsub : A ∪ A' ⊆ A ∪ T := by
      rw [Finset.union_subset_iff]
      constructor
      · exact Finset.subset_union_left
      · have hA'sub : A' ⊆ A' ∪ T := Finset.subset_union_left
        rw [← hsame] at hA'sub
        exact hA'sub
    have hneq : A ∪ A' ≠ A ∪ T := by
      intro heq
      have hwIn : w ∈ A ∪ A' := by
        rw [heq]
        exact Finset.mem_union.mpr (Or.inr hwT)
      exact hwUnion hwIn
    have hssub : A ∪ A' ⊂ A ∪ T :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneq⟩
    have hAne : A ≠ A ∪ A' := by
      intro heq
      have hA'subA : A' ⊆ A := by
        intro v hv
        have hvUnion : v ∈ A ∪ A' :=
          Finset.mem_union.mpr (Or.inr hv)
        rw [← heq] at hvUnion
        exact hvUnion
      exact hnsub' hA'subA
    have hAssub : A ⊂ A ∪ A' :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hAne⟩
    have hA'ne : A' ≠ A ∪ A' := by
      intro heq
      have hAsubA' : A ⊆ A' := by
        intro v hv
        have hvUnion : v ∈ A ∪ A' :=
          Finset.mem_union.mpr (Or.inl hv)
        rw [← heq] at hvUnion
        exact hvUnion
      exact hnsub hAsubA'
    have hA'ssub : A' ⊂ A ∪ A' :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, hA'ne⟩
    exact ⟨hUnion, hEraseF, huUnion, hwUnion, hssub, hAssub, hA'ssub⟩
end Transferred

namespace Transferred
theorem maximal_u_collision_erasure_contains_triple_strictly (F : Finset (Finset α)) (T M A : Finset α) (u w : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ B ∈ F, B.card) ≤ ∑ B ∈ K, B.card) (hT : T ∈ F) (ht : T.card = 3) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (huT : u ∉ T) (hwT : w ∈ T) (hM : M ∈ F) (huM : u ∈ M) (hMdel : M.erase u ∈ F) (hmax : ∀ C ∈ F, u ∈ C → C.erase u ∈ F → ¬ M ⊂ C) (hA : A ∈ F) (huA : u ∈ A) (hAdel : A.erase u ∈ F) (hwA : w ∉ A) : T ⊂ M.erase u := by
    have hEraseMT : (M ∪ T).erase u = M.erase u ∪ T := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · intro h
        rcases h with ⟨hxu, hxM | hxT⟩
        · exact Or.inl ⟨hxu, hxM⟩
        · exact Or.inr hxT
      · intro h
        rcases h with ⟨hxu, hxM⟩ | hxT
        · exact ⟨hxu, Or.inl hxM⟩
        · have hxu : x ≠ u := by
            intro hxu'
            apply huT
            rw [← hxu']
            exact hxT
          exact ⟨hxu, Or.inr hxT⟩
    have hMT : M ∪ T ∈ F := hc M hM T hT
    have huMT : u ∈ M ∪ T := Finset.mem_union.mpr (Or.inl huM)
    have hMTerase : (M ∪ T).erase u ∈ F := by
      rw [hEraseMT]
      exact hc (M.erase u) hMdel T hT
    have hnotMT : ¬ M ⊂ M ∪ T := hmax (M ∪ T) hMT huMT hMTerase
    have hMT_eq : M ∪ T = M := by
      by_contra hne
      apply hnotMT
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun h => hne h.symm⟩
    have hTsubM : T ⊆ M := by
      intro x hx
      have hxUnion : x ∈ M ∪ T := Finset.mem_union.mpr (Or.inr hx)
      rw [hMT_eq] at hxUnion
      exact hxUnion
    have hTsubMerase : T ⊆ M.erase u := by
      intro x hx
      have hxu : x ≠ u := by
        intro hxu'
        apply huT
        rw [← hxu']
        exact hx
      exact Finset.mem_erase.mpr ⟨hxu, hTsubM hx⟩
    have hEraseMA : (M ∪ A).erase u = M.erase u ∪ A.erase u := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · intro h
        rcases h with ⟨hxu, hxM | hxA⟩
        · exact Or.inl ⟨hxu, hxM⟩
        · exact Or.inr ⟨hxu, hxA⟩
      · intro h
        rcases h with ⟨hxu, hxM⟩ | ⟨hxu, hxA⟩
        · exact ⟨hxu, Or.inl hxM⟩
        · exact ⟨hxu, Or.inr hxA⟩
    have hMA : M ∪ A ∈ F := hc M hM A hA
    have huMA : u ∈ M ∪ A := Finset.mem_union.mpr (Or.inr huA)
    have hMAerase : (M ∪ A).erase u ∈ F := by
      rw [hEraseMA]
      exact hc (M.erase u) hMdel (A.erase u) hAdel
    have hnotMA : ¬ M ⊂ M ∪ A := hmax (M ∪ A) hMA huMA hMAerase
    have hMA_eq : M ∪ A = M := by
      by_contra hne
      apply hnotMA
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun h => hne h.symm⟩
    have hAsubM : A ⊆ M := by
      intro x hx
      have hxUnion : x ∈ M ∪ A := Finset.mem_union.mpr (Or.inr hx)
      rw [hMA_eq] at hxUnion
      exact hxUnion
    have hne : T ≠ M.erase u := by
      intro hEqT
      have hAeraseSubT : A.erase u ⊆ T := by
        intro x hx
        rcases Finset.mem_erase.mp hx with ⟨hxu, hxA⟩
        have hxM : x ∈ M := hAsubM hxA
        have hxMErase : x ∈ M.erase u := Finset.mem_erase.mpr ⟨hxu, hxM⟩
        rw [← hEqT] at hxMErase
        exact hxMErase
      have hAsubInsert : A ⊆ insert u (T.erase w) := by
        intro x hxA
        by_cases hxu : x = u
        · exact Finset.mem_insert.mpr (Or.inl hxu)
        · have hxErase : x ∈ A.erase u := Finset.mem_erase.mpr ⟨hxu, hxA⟩
          have hxT : x ∈ T := hAeraseSubT hxErase
          have hxw : x ≠ w := by
            intro hxw'
            apply hwA
            rw [hxw'] at hxA
            exact hxA
          have hxTErase : x ∈ T.erase w := Finset.mem_erase.mpr ⟨hxw, hxT⟩
          exact Finset.mem_insert.mpr (Or.inr hxTErase)
      have huNotErase : u ∉ T.erase w := by
        intro hu
        exact huT (Finset.mem_erase.mp hu).2
      have hcardErase : (T.erase w).card = 2 := by
        rw [Finset.card_erase_of_mem hwT, ht]
      have hcardInsert : (insert u (T.erase w)).card = 3 := by
        rw [Finset.card_insert_of_notMem huNotErase, hcardErase]
      have hAcard : A.card ≤ 3 := by
        have hle : A.card ≤ (insert u (T.erase w)).card := Finset.card_le_card hAsubInsert
        rw [hcardInsert] at hle
        exact hle
      have hAnon : A.Nonempty := ⟨u, huA⟩
      have hAneT : A ≠ T := by
        intro hAT
        apply huT
        rw [← hAT]
        exact huA
      have hsmall := Frankl.incidence_minimizer_no_exterior_unique_small_member
        F hc hbad hmin T hT ht hno
      exact hAneT (hsmall A hA hAnon hAcard)
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hTsubMerase, hne⟩
end Transferred

namespace Transferred
theorem strict_margin_maximal_collision_strict_trace_or_w_erasure (F : Finset (Finset α)) (T M : Finset α) (u w x : α) (hc : UC F) (hT : T ∈ F) (hM : M ∈ F) (huM : u ∈ M) (hMdel : M.erase u ∈ F) (hTM : T ⊆ M) (ht : T.card = 3) (hxT : x ∈ T) (hwT : w ∈ T) (hxw : x ≠ w) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hmax : ∀ C ∈ F, u ∈ C → C.erase u ∈ F → ¬ M ⊂ C) (hstrict : 2 * (F.filter fun A => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A).card < (F.filter fun A => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F).card) : (∃ A ∈ F, u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A ∧ A ∪ T ⊂ M ∧ (A ∪ T).erase u ∈ F) ∨ (M.erase w ∈ F ∧ (M.erase w).erase u ∈ F) := by
    let S : Finset (Finset α) := F.filter fun A => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F
    let Cw : Finset (Finset α) := S.filter fun A => w ∈ A
    let Cf : Finset (Finset α) := S.filter fun A => w ∉ A
    have hS_eq : S = F.filter (fun A => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F) := rfl
    have hCw_set : Cw = F.filter (fun A => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A) := by
      ext A
      constructor
      · intro hA
        rcases Finset.mem_filter.mp hA with ⟨hAS, hAwA⟩
        rcases Finset.mem_filter.mp hAS with ⟨hAF, hx, hu, herase⟩
        exact Finset.mem_filter.mpr ⟨hAF, hx, hu, herase, hAwA⟩
      · intro hA
        rcases Finset.mem_filter.mp hA with ⟨hAF, hx, hu, herase, hAwA⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAF, hx, hu, herase⟩, hAwA⟩
    have hCw_eq : Cw.card = (F.filter fun A => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A).card := by
      rw [hCw_set]
    have hsplit : S = Cw ∪ Cf := by
      ext A
      simp only [Cw, Cf, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        by_cases hw : w ∈ A
        · exact Or.inl ⟨h, hw⟩
        · exact Or.inr ⟨h, hw⟩
      · intro h
        rcases h with h | h
        · exact h.1
        · exact h.1
    have hdisj : Disjoint Cw Cf := by
      rw [Finset.disjoint_left]
      intro A hACw hACf
      have h1 : w ∈ A := (Finset.mem_filter.mp hACw).2
      have h2 : w ∉ A := (Finset.mem_filter.mp hACf).2
      exact h2 h1
    have hcardS : S.card = Cw.card + Cf.card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hstrict' : 2 * Cw.card < S.card := by
      rw [hCw_eq, hS_eq]
      exact hstrict
    have hCw_lt_Cf : Cw.card < Cf.card := by
      omega
    have hsubM : ∀ C ∈ F, u ∈ C → C.erase u ∈ F → C ⊆ M := by
      intro C hCF huC hCdel
      have hCMF : C ∪ M ∈ F := hc C hCF M hM
      have huCM : u ∈ C ∪ M := Finset.mem_union.mpr (Or.inl huC)
      have hCMdel : (C ∪ M).erase u ∈ F := by
        have he : (C ∪ M).erase u = C.erase u ∪ M.erase u := by
          ext a
          simp only [Finset.mem_erase, Finset.mem_union]
          constructor
          · intro h
            rcases h with ⟨hau, hC | hM'⟩
            · exact Or.inl ⟨hau, hC⟩
            · exact Or.inr ⟨hau, hM'⟩
          · intro h
            rcases h with ⟨hau, hC⟩ | ⟨hau, hM'⟩
            · exact ⟨hau, Or.inl hC⟩
            · exact ⟨hau, Or.inr hM'⟩
        rw [he]
        exact hc (C.erase u) hCdel (M.erase u) hMdel
      have hnot : ¬ M ⊂ C ∪ M := hmax (C ∪ M) hCMF huCM hCMdel
      have hCMeq : C ∪ M = M := by
        by_contra hne
        apply hnot
        exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun h => hne h.symm⟩
      intro a haC
      have haUnion : a ∈ C ∪ M := Finset.mem_union.mpr (Or.inl haC)
      rw [hCMeq] at haUnion
      exact haUnion
    have hxM : x ∈ M := hTM hxT
    have hwM : w ∈ M := hTM hwT
    have hMS : M ∈ S := Finset.mem_filter.mpr ⟨hM, hxM, huM, hMdel⟩
    have hMCw : M ∈ Cw := Finset.mem_filter.mpr ⟨hMS, hwM⟩
    have hCw_pos : 0 < Cw.card := Finset.card_pos.mpr ⟨M, hMCw⟩
    have hCf_two : 1 < Cf.card := by
      omega
    rcases Finset.one_lt_card.mp hCf_two with ⟨A, hACf, B, hBCf, hAB⟩
    have hAS : A ∈ S := (Finset.mem_filter.mp hACf).1
    have hAw : w ∉ A := (Finset.mem_filter.mp hACf).2
    have hAF : A ∈ F := (Finset.mem_filter.mp hAS).1
    have hAx : x ∈ A := (Finset.mem_filter.mp hAS).2.1
    have hAu : u ∈ A := (Finset.mem_filter.mp hAS).2.2.1
    have hAdel : A.erase u ∈ F := (Finset.mem_filter.mp hAS).2.2.2
    have hBS : B ∈ S := (Finset.mem_filter.mp hBCf).1
    have hBw : w ∉ B := (Finset.mem_filter.mp hBCf).2
    have hBF : B ∈ F := (Finset.mem_filter.mp hBS).1
    have hBx : x ∈ B := (Finset.mem_filter.mp hBS).2.1
    have hBu : u ∈ B := (Finset.mem_filter.mp hBS).2.2.1
    have hBdel : B.erase u ∈ F := (Finset.mem_filter.mp hBS).2.2.2
    have hAsubM : A ⊆ M := hsubM A hAF hAu hAdel
    have hBsubM : B ⊆ M := hsubM B hBF hBu hBdel
    have hAuTsub : A ∪ T ⊆ M := Finset.union_subset hAsubM hTM
    have hBuTsub : B ∪ T ⊆ M := Finset.union_subset hBsubM hTM
    have hAuTdel : (A ∪ T).erase u ∈ F := by
      have he : (A ∪ T).erase u = A.erase u ∪ T := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · intro h
          rcases h with ⟨hau, hA | hT'⟩
          · exact Or.inl ⟨hau, hA⟩
          · exact Or.inr hT'
        · intro h
          rcases h with ⟨hau, hA⟩ | hT'
          · exact ⟨hau, Or.inl hA⟩
          · have hau : a ≠ u := by
              intro hEq
              apply huT
              rw [← hEq]
              exact hT'
            exact ⟨hau, Or.inr hT'⟩
      rw [he]
      exact hc (A.erase u) hAdel T hT
    have hBuTdel : (B ∪ T).erase u ∈ F := by
      have he : (B ∪ T).erase u = B.erase u ∪ T := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · intro h
          rcases h with ⟨hau, hB | hT'⟩
          · exact Or.inl ⟨hau, hB⟩
          · exact Or.inr hT'
        · intro h
          rcases h with ⟨hau, hB⟩ | hT'
          · exact ⟨hau, Or.inl hB⟩
          · have hau : a ≠ u := by
              intro hEq
              apply huT
              rw [← hEq]
              exact hT'
            exact ⟨hau, Or.inr hT'⟩
      rw [he]
      exact hc (B.erase u) hBdel T hT
    by_cases hAstrict : A ∪ T ⊂ M
    · exact Or.inl ⟨A, hAF, hAu, hAdel, hAw, hAstrict, hAuTdel⟩
    by_cases hBstrict : B ∪ T ⊂ M
    · exact Or.inl ⟨B, hBF, hBu, hBdel, hBw, hBstrict, hBuTdel⟩
    have hAuTeq : A ∪ T = M := by
      by_contra hne
      exact hAstrict (Finset.ssubset_iff_subset_ne.mpr ⟨hAuTsub, hne⟩)
    have hBuTeq : B ∪ T = M := by
      by_contra hne
      exact hBstrict (Finset.ssubset_iff_subset_ne.mpr ⟨hBuTsub, hne⟩)
    have hAB_subset_Merase : A ∪ B ⊆ M.erase w := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzA | hzB
      · have hzM : z ∈ M := hAsubM hzA
        have hzw : z ≠ w := by
          intro hEq
          apply hAw
          rw [← hEq]
          exact hzA
        exact Finset.mem_erase.mpr ⟨hzw, hzM⟩
      · have hzM : z ∈ M := hBsubM hzB
        have hzw : z ≠ w := by
          intro hEq
          apply hBw
          rw [← hEq]
          exact hzB
        exact Finset.mem_erase.mpr ⟨hzw, hzM⟩
    have hMerase_subset_AB : M.erase w ⊆ A ∪ B := by
      intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzw, hzM⟩
      have hzAT : z ∈ A ∪ T := by
        rw [hAuTeq]
        exact hzM
      rcases Finset.mem_union.mp hzAT with hzA | hzT
      · exact Finset.mem_union.mpr (Or.inl hzA)
      · by_cases hzA' : z ∈ A
        · exact Finset.mem_union.mpr (Or.inl hzA')
        · by_cases hzB' : z ∈ B
          · exact Finset.mem_union.mpr (Or.inr hzB')
          · exfalso
            have hx_z : x ≠ z := by
              intro hxz
              apply hzA'
              rw [← hxz]
              exact hAx
            have hset_sub : ({x, w, z} : Finset α) ⊆ T := by
              intro q hq
              simp only [Finset.mem_insert, Finset.mem_singleton] at hq
              rcases hq with rfl | rfl | rfl
              · exact hxT
              · exact hwT
              · exact hzT
            have hset_card : ({x, w, z} : Finset α).card = 3 := by
              have hxnot : x ∉ ({w, z} : Finset α) := by
                simp only [Finset.mem_insert, Finset.mem_singleton]
                intro h
                rcases h with h | h
                · exact hxw h
                · exact hx_z h
              have hwnot : w ∉ ({z} : Finset α) := by
                simp only [Finset.mem_singleton]
                intro h
                exact hzw h.symm
              simp [hxnot, hwnot]
            have hEq : ({x, w, z} : Finset α) = T := by
              refine Finset.eq_of_subset_of_card_le hset_sub ?_
              simpa [ht, hset_card]
            have hABsub : A ⊆ B := by
              intro q hqA
              have hqM : q ∈ M := hAsubM hqA
              have hqBT : q ∈ B ∪ T := by
                rw [hBuTeq]
                exact hqM
              rcases Finset.mem_union.mp hqBT with hqB | hqT
              · exact hqB
              · have hqSet : q ∈ ({x, w, z} : Finset α) := by
                  rw [hEq]
                  exact hqT
                simp only [Finset.mem_insert, Finset.mem_singleton] at hqSet
                rcases hqSet with rfl | rfl | rfl
                · exact hBx
                · exact False.elim (hAw hqA)
                · exact False.elim (hzA' hqA)
            have hBAsub : B ⊆ A := by
              intro q hqB
              have hqM : q ∈ M := hBsubM hqB
              have hqAT : q ∈ A ∪ T := by
                rw [hAuTeq]
                exact hqM
              rcases Finset.mem_union.mp hqAT with hqA | hqT
              · exact hqA
              · have hqSet : q ∈ ({x, w, z} : Finset α) := by
                  rw [hEq]
                  exact hqT
                simp only [Finset.mem_insert, Finset.mem_singleton] at hqSet
                rcases hqSet with rfl | rfl | rfl
                · exact hAx
                · exact False.elim (hBw hqB)
                · exact False.elim (hzB' hqB)
            exact hAB (Finset.Subset.antisymm hABsub hBAsub)
    have hAB_eq : A ∪ B = M.erase w := Finset.Subset.antisymm hAB_subset_Merase hMerase_subset_AB
    have hMerase_w : M.erase w ∈ F := by
      have hABF : A ∪ B ∈ F := hc A hAF B hBF
      rw [← hAB_eq]
      exact hABF
    have hABdel : (A ∪ B).erase u ∈ F := by
      have he : (A ∪ B).erase u = A.erase u ∪ B.erase u := by
        ext a
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · intro h
          rcases h with ⟨hau, hA | hB⟩
          · exact Or.inl ⟨hau, hA⟩
          · exact Or.inr ⟨hau, hB⟩
        · intro h
          rcases h with ⟨hau, hA⟩ | ⟨hau, hB⟩
          · exact ⟨hau, Or.inl hA⟩
          · exact ⟨hau, Or.inr hB⟩
      rw [he]
      exact hc (A.erase u) hAdel (B.erase u) hBdel
    have hMerase_del : (M.erase w).erase u ∈ F := by
      rw [← hAB_eq]
      exact hABdel
    exact Or.inr ⟨hMerase_w, hMerase_del⟩
end Transferred

namespace Transferred
theorem maximal_collision_no_strict_trace_forces_wz_collisions (F : Finset (Finset α)) (T M : Finset α) (u x w z : α) (hc : UC F) (hT : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hM : M ∈ F) (huM : u ∈ M) (hMdel : M.erase u ∈ F) (hTM : T ⊆ M) (hmax : ∀ C ∈ F, u ∈ C → C.erase u ∈ F → ¬ M ⊂ C) (hstrict : 2 * (F.filter (fun A : Finset α => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card < (F.filter (fun A : Finset α => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F)).card) (hnostrict : ∀ A ∈ F, u ∈ A → A.erase u ∈ F → w ∉ A → ¬ A ∪ T ⊂ M) : (M.erase w) ∈ F ∧ ((M.erase w).erase u) ∈ F ∧ ((M.erase w).erase z) ∈ F ∧ (((M.erase w).erase z).erase u) ∈ F ∧ (F.filter (fun A : Finset α => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card = 1 ∧ (F.filter (fun A : Finset α => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A)).card = 2 := by
    let S : Finset (Finset α) :=
      F.filter fun A => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F
    let Pw : Finset (Finset α) :=
      F.filter fun A => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A
    let Pf : Finset (Finset α) :=
      F.filter fun A => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A
    have hsplit : S = Pw ∪ Pf := by
      ext A
      constructor
      · intro hA
        rw [Finset.mem_union]
        rcases Finset.mem_filter.mp hA with ⟨hAF, hxA, huA, hAdel⟩
        by_cases hwA : w ∈ A
        · left
          exact Finset.mem_filter.mpr ⟨hAF, hxA, huA, hAdel, hwA⟩
        · right
          exact Finset.mem_filter.mpr ⟨hAF, hxA, huA, hAdel, hwA⟩
      · intro hA
        rw [Finset.mem_union] at hA
        rcases hA with hA | hA
        · rcases Finset.mem_filter.mp hA with ⟨hAF, hxA, huA, hAdel, hwA⟩
          exact Finset.mem_filter.mpr ⟨hAF, hxA, huA, hAdel⟩
        · rcases Finset.mem_filter.mp hA with ⟨hAF, hxA, huA, hAdel, hwA⟩
          exact Finset.mem_filter.mpr ⟨hAF, hxA, huA, hAdel⟩
    have hdisj : Disjoint Pw Pf := by
      rw [Finset.disjoint_left]
      intro A hAw hAf
      rcases Finset.mem_filter.mp hAw with ⟨_, _, _, _, hwA⟩
      rcases Finset.mem_filter.mp hAf with ⟨_, _, _, _, hnwA⟩
      exact hnwA hwA
    have hcardS : S.card = Pw.card + Pf.card := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hstrict' : 2 * Pw.card < S.card := hstrict
    have hPw_lt_Pf : Pw.card < Pf.card := by omega
    have hsubM : ∀ C ∈ F, u ∈ C → C.erase u ∈ F → C ⊆ M := by
      intro C hCF huC hCdel
      have hCMF : C ∪ M ∈ F := hc C hCF M hM
      have huCM : u ∈ C ∪ M := Finset.mem_union.mpr (Or.inl huC)
      have hCMdel : (C ∪ M).erase u ∈ F := by
        have he : (C ∪ M).erase u = C.erase u ∪ M.erase u := by
          ext a
          simp only [Finset.mem_erase, Finset.mem_union]
          constructor
          · intro h
            rcases h with ⟨hau, hC | hM'⟩
            · exact Or.inl ⟨hau, hC⟩
            · exact Or.inr ⟨hau, hM'⟩
          · intro h
            rcases h with ⟨hau, hC⟩ | ⟨hau, hM'⟩
            · exact ⟨hau, Or.inl hC⟩
            · exact ⟨hau, Or.inr hM'⟩
        rw [he]
        exact hc (C.erase u) hCdel (M.erase u) hMdel
      have hnot : ¬ M ⊂ C ∪ M := hmax (C ∪ M) hCMF huCM hCMdel
      have hCMeq : C ∪ M = M := by
        by_contra hne
        apply hnot
        exact Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_union_right, fun h => hne h.symm⟩
      intro a haC
      have haUnion : a ∈ C ∪ M := Finset.mem_union.mpr (Or.inl haC)
      rw [hCMeq] at haUnion
      exact haUnion
    have hxT : x ∈ T := by
      rw [hT]
      simp
    have hwT : w ∈ T := by
      rw [hT]
      simp
    have hxM : x ∈ M := hTM hxT
    have hwM : w ∈ M := hTM hwT
    have hM_Pw : M ∈ Pw :=
      Finset.mem_filter.mpr ⟨hM, hxM, huM, hMdel, hwM⟩
    have hPw_pos : 0 < Pw.card := Finset.card_pos.mpr ⟨M, hM_Pw⟩
    let c1 : Finset α := M.erase w
    let c2 : Finset α := (M.erase w).erase z
    have hclass : ∀ A ∈ Pf, A = c1 ∨ A = c2 := by
      intro A hA
      rcases Finset.mem_filter.mp hA with ⟨hAF, hxA, huA, hAdel, hwA⟩
      have hAM : A ⊆ M := hsubM A hAF huA hAdel
      have hAT_sub : A ∪ T ⊆ M := Finset.union_subset hAM hTM
      have hAT_eq : A ∪ T = M := by
        by_contra hne
        exact hnostrict A hAF huA hAdel hwA
          (Finset.ssubset_iff_subset_ne.mpr ⟨hAT_sub, hne⟩)
      have hM_eq : M = A ∪ ({x, w, z} : Finset α) := by
        rw [← hAT_eq, hT]
      by_cases hzA : z ∈ A
      · left
        ext a
        constructor
        · intro haA
          exact Finset.mem_erase_of_ne_of_mem
            (fun haw => hwA (haw ▸ haA)) (hAM haA)
        · intro haEr
          rcases Finset.mem_erase.mp haEr with ⟨haw, haM⟩
          rw [hM_eq] at haM
          rcases Finset.mem_union.mp haM with haA | haT
          · exact haA
          · simp only [Finset.mem_insert, Finset.mem_singleton] at haT
            rcases haT with rfl | rfl | rfl
            · exact hxA
            · exact False.elim (haw rfl)
            · exact hzA
      · right
        ext a
        constructor
        · intro haA
          have haw : a ≠ w := fun h => hwA (h ▸ haA)
          have haz : a ≠ z := fun h => hzA (h ▸ haA)
          exact Finset.mem_erase_of_ne_of_mem haz
            (Finset.mem_erase_of_ne_of_mem haw (hAM haA))
        · intro haEr2
          rcases Finset.mem_erase.mp haEr2 with ⟨haz, haEr1⟩
          rcases Finset.mem_erase.mp haEr1 with ⟨haw, haM⟩
          rw [hM_eq] at haM
          rcases Finset.mem_union.mp haM with haA | haT
          · exact haA
          · simp only [Finset.mem_insert, Finset.mem_singleton] at haT
            rcases haT with rfl | rfl | rfl
            · exact hxA
            · exact False.elim (haw rfl)
            · exact False.elim (haz rfl)
    have hsubPair : Pf ⊆ ({c1, c2} : Finset (Finset α)) := by
      intro A hA
      rcases hclass A hA with h | h
      · rw [h]
        simp
      · rw [h]
        simp
    have hpair_le : ({c1, c2} : Finset (Finset α)).card ≤ 2 := by
      calc
        ({c1, c2} : Finset (Finset α)).card
            ≤ ({c2} : Finset (Finset α)).card + 1 :=
          Finset.card_insert_le c1 {c2}
        _ = 2 := by simp
    have hPf_le : Pf.card ≤ 2 :=
      le_trans (Finset.card_le_card hsubPair) hpair_le
    have hPf_ge_two : 2 ≤ Pf.card := by omega
    have hPf_eq : Pf.card = 2 := by omega
    have hPw_eq : Pw.card = 1 := by omega
    have hc1_Pf : c1 ∈ Pf := by
      by_contra hnot
      have hsub1 : Pf ⊆ ({c2} : Finset (Finset α)) := by
        intro A hA
        have hmem := hsubPair hA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact False.elim (hnot (h ▸ hA))
        · rw [h]
          simp
      have hle1 : Pf.card ≤ ({c2} : Finset (Finset α)).card :=
        Finset.card_le_card hsub1
      have hle1' : Pf.card ≤ 1 := by simpa using hle1
      omega
    have hc2_Pf : c2 ∈ Pf := by
      by_contra hnot
      have hsub2 : Pf ⊆ ({c1} : Finset (Finset α)) := by
        intro A hA
        have hmem := hsubPair hA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · rw [h]
          simp
        · exact False.elim (hnot (h ▸ hA))
      have hle2 : Pf.card ≤ ({c1} : Finset (Finset α)).card :=
        Finset.card_le_card hsub2
      have hle2' : Pf.card ≤ 1 := by simpa using hle2
      omega
    rcases Finset.mem_filter.mp hc1_Pf with ⟨hc1F, _, _, hc1del, _⟩
    rcases Finset.mem_filter.mp hc2_Pf with ⟨hc2F, _, _, hc2del, _⟩
    exact ⟨hc1F, hc1del, hc2F, hc2del, hPw_eq, hPf_eq⟩
end Transferred

namespace Transferred
theorem maximal_full_trace_generator_iff_double_deletion_collision (F : Finset (Finset α)) (T M : Finset α) (u x w z : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hM : M ∈ F) (huM : u ∈ M) (hMdel : M.erase u ∈ F) (hTM : T ⊆ M) (hmax : ∀ C ∈ F, u ∈ C → C.erase u ∈ F → ¬ M ⊂ C) (hstrict : 2 * (F.filter (fun A : Finset α => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card < (F.filter (fun A : Finset α => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F)).card) (hnostrict : ∀ A ∈ F, u ∈ A → A.erase u ∈ F → w ∉ A → ¬ A ∪ T ⊂ M) : ∃ P ∈ F, u ∈ P ∧ P ∩ T = {x} ∧ P ⊂ M ∧ (∀ A ∈ F, ∀ C ∈ F, A ∪ C = P → A = P ∨ C = P) ∧ (P.erase u ∈ F ↔ P = (M.erase w).erase z) := by
    let Q : Finset α := (M.erase w).erase z
    have htx : x ∈ T := by
      rw [hTset]
      simp
    have htw : w ∈ T := by
      rw [hTset]
      simp
    have htz : z ∈ T := by
      rw [hTset]
      simp
    have htcard : T.card = 3 := by
      rw [hTset]
      simp [hxw, hxz, hwz]
    have hcounts := maximal_collision_no_strict_trace_forces_wz_collisions F T M u x w z hc hTset hxw hxz hwz huT hdom hM huM hMdel hTM hmax hstrict hnostrict
    rcases hcounts with ⟨hMw, hMwu, hQ, hQdel, hPwcount, hPfcount⟩
    have hgen := full_trace_collision_contains_dominated_singleton_generator F T u x M hc hbad hmin hTmem htcard hno htx huT hM huM hTM hdom
    rcases hgen with ⟨P, hPF, huP, hPT, hPM, hPirr⟩
    refine ⟨P, hPF, huP, hPT, hPM, hPirr, ?_⟩
    constructor
    · intro hPdel
      let Pf : Finset (Finset α) := F.filter (fun A : Finset α => x ∈ A ∧ u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A)
      have hPfcard : Pf.card = 2 := hPfcount
      have hxP : x ∈ P := by
        have hxInt : x ∈ P ∩ T := by
          rw [hPT]
          simp
        exact (Finset.mem_inter.mp hxInt).1
      have hwP : w ∉ P := by
        intro hwPmem
        have hwInt : w ∈ P ∩ T := Finset.mem_inter.mpr ⟨hwPmem, htw⟩
        rw [hPT] at hwInt
        simp at hwInt
        exact hxw hwInt.symm
      have hxM : x ∈ M := hTM htx
      have hwM : w ∈ M := hTM htw
      have hzM : z ∈ M := hTM htz
      have huw : u ≠ w := by
        intro h
        apply huT
        rw [h]
        exact htw
      have huz : u ≠ z := by
        intro h
        apply huT
        rw [h]
        exact htz
      have hPmemPf : P ∈ Pf := Finset.mem_filter.mpr ⟨hPF, hxP, huP, hPdel, hwP⟩
      have hxMw : x ∈ M.erase w := Finset.mem_erase.mpr ⟨hxw, hxM⟩
      have huMw : u ∈ M.erase w := Finset.mem_erase.mpr ⟨huw, huM⟩
      have hwMw : w ∉ M.erase w := by
        intro h
        exact (Finset.mem_erase.mp h).1 rfl
      have hMwPf : M.erase w ∈ Pf := Finset.mem_filter.mpr ⟨hMw, hxMw, huMw, hMwu, hwMw⟩
      have hxQ : x ∈ Q := Finset.mem_erase.mpr ⟨hxz, hxMw⟩
      have huQ : u ∈ Q := Finset.mem_erase.mpr ⟨huz, huMw⟩
      have hwQ : w ∉ Q := by
        intro h
        exact hwMw (Finset.mem_erase.mp h).2
      have hQPf : Q ∈ Pf := Finset.mem_filter.mpr ⟨hQ, hxQ, huQ, hQdel, hwQ⟩
      have hzMw : z ∈ M.erase w := Finset.mem_erase.mpr ⟨hwz.symm, hzM⟩
      have hzQ : z ∉ Q := by
        intro h
        exact (Finset.mem_erase.mp h).1 rfl
      have hMw_ne_Q : M.erase w ≠ Q := by
        intro h
        apply hzQ
        rw [← h]
        exact hzMw
      have hP_ne_Mw : P ≠ M.erase w := by
        intro h
        have hzP : z ∈ P := by
          rw [h]
          exact hzMw
        have hzInt : z ∈ P ∩ T := Finset.mem_inter.mpr ⟨hzP, htz⟩
        rw [hPT] at hzInt
        simp at hzInt
        exact hxz hzInt.symm
      rcases Finset.card_eq_two.mp hPfcard with ⟨a, b, hab, hPfEq⟩
      have hPPair : P = a ∨ P = b := by
        have h := hPmemPf
        rw [hPfEq] at h
        simpa using h
      have hMwPair : M.erase w = a ∨ M.erase w = b := by
        have h := hMwPf
        rw [hPfEq] at h
        simpa using h
      have hQPair : Q = a ∨ Q = b := by
        have h := hQPf
        rw [hPfEq] at h
        simpa using h
      rcases hMwPair with hMwa | hMwb
      · rcases hQPair with hQa | hQb
        · have : M.erase w = Q := by
            rw [hMwa, ← hQa]
          exact False.elim (hMw_ne_Q this)
        · rcases hPPair with hPa | hPb
          · exact False.elim (hP_ne_Mw (by rw [hPa]; exact hMwa.symm))
          · exact hPb.trans hQb.symm
      · rcases hQPair with hQa | hQb
        · rcases hPPair with hPa | hPb
          · exact hPa.trans hQa.symm
          · exact False.elim (hP_ne_Mw (by rw [hPb]; exact hMwb.symm))
        · have : M.erase w = Q := by
            rw [hMwb, ← hQb]
          exact False.elim (hMw_ne_Q this)
    · intro hPeq
      rw [hPeq]
      exact hQdel
end Transferred

end Frankl

#print axioms Frankl.Transferred.q_residual_collision_yields_strict_boundary_extension

#print axioms Frankl.Transferred.q_residual_injective_on_x_bfree_rows

#print axioms Frankl.Transferred.translated_cube_row_collision_classification

#print axioms Frankl.Transferred.translated_boundary_cube_union_injective_on_x_b_free_rows

#print axioms Frankl.Transferred.translated_boundary_cube_union_injective_inside_v_augmented_boundary

#print axioms Frankl.Transferred.full_cube_residual_injective_on_x_bfree_rows

#print axioms Frankl.Transferred.translated_cube_union_injective_of_exterior_avoids_rows

#print axioms Frankl.Transferred.translated_cube_exterior_escape_under_no_boundary_extension

#print axioms Frankl.Transferred.cube_exterior_point_of_maximal_free_row_enters_singleton_generator

#print axioms Frankl.Transferred.maximal_free_row_exterior_escape_point_confined_to_b_rows

#print axioms Frankl.Transferred.maximal_free_row_exterior_cube_point_dichotomy

#print axioms Frankl.Transferred.maximal_bfree_row_contains_cube_empty_and_all_bfree_rows

#print axioms Frankl.Transferred.maximal_free_row_cube_exterior_singleton_dichotomy

#print axioms Frankl.Transferred.residual_collision_forces_singleton_localization

#print axioms Frankl.Transferred.residual_collision_maximal_extension_unique

#print axioms Frankl.Transferred.residual_injective_on_maximal_bfree_x_rows

#print axioms Frankl.Transferred.translated_cube_union_injective_on_maximal_bfree_x_rows

#print axioms Frankl.Transferred.residual_collision_contained_in_cube_union_with_singleton_witness

#print axioms Frankl.Transferred.maximal_row_singleton_cube_cone_or_avoiding_point

#print axioms Frankl.Transferred.private_boundary_cover_residual_cube_coordinate

#print axioms Frankl.Transferred.exists_greatest_bfree_x_row_with_cube_empty

#print axioms Frankl.Transferred.retained_winner_boundary_cube_or_extension

#print axioms Frankl.Transferred.greatest_bfree_row_translated_cube_join_embedding

#print axioms Frankl.Transferred.maximal_row_singleton_cube_avoiding_point_location

#print axioms Frankl.Transferred.greatest_bfree_row_cube_translate_card

#print axioms Frankl.Transferred.greatest_bfree_row_singleton_cube_witness_avoided_by_all_bfree_rows

#print axioms Frankl.Transferred.singleton_cube_generator_exterior_witness_or_localization

#print axioms Frankl.Transferred.singleton_cube_witness_exterior_or_unique_exceptional_extension

#print axioms Frankl.Transferred.greatest_bfree_row_singleton_cube_global_exterior_or_v_localization

#print axioms Frankl.Transferred.localized_cube_translates_exact_new_boundary_trace

#print axioms Frankl.Transferred.greatest_bfree_base_collision_localizes_to_empty_or_singleton_cube

#print axioms Frankl.Transferred.greatest_bfree_base_collision_forces_exterior_old_point

#print axioms Frankl.Transferred.greatest_bfree_translate_collision_localizes_old_point_to_singleton

#print axioms Frankl.Transferred.greatest_bfree_translate_collision_lands_in_same_q_residual

#print axioms Frankl.Transferred.greatest_bfree_translate_collision_rigidity_on_residual_injective_rows

#print axioms Frankl.Transferred.residual_injective_translated_cube_collision_rigidity

#print axioms Frankl.Transferred.cycle_free_connected_block_terminal_trace_saturation

#print axioms Frankl.Transferred.nonwinner_triple_forces_outside_row_missing_point

#print axioms Frankl.Transferred.cycle_free_outside_block_full_trace_max_and_nonfull_residual

#print axioms Frankl.Transferred.residual_trace_class_has_maximal_neutral_component

#print axioms Frankl.Transferred.maximal_avoiders_share_outside_triple_witness

#print axioms Frankl.Transferred.support_comparability_of_no_triple_anchor_cycle

#print axioms Frankl.Transferred.comparable_support_forces_b_containing_erasure_collision

#print axioms Frankl.Transferred.third_triple_point_in_both_maximal_avoiders

#print axioms Frankl.Transferred.minimal_nonwinner_exterior_witness_forces_erasure_collision

#print axioms Frankl.Transferred.dominated_collision_projection_nonabundance_forces_triple_trace_collision

#print axioms Frankl.Transferred.full_trace_collision_contains_dominated_singleton_generator

#print axioms Frankl.Transferred.minimal_full_trace_collision_union_dichotomy

#print axioms Frankl.Transferred.full_trace_collision_union_erasure_reducible_or_two_point

#print axioms Frankl.Transferred.reducible_erased_full_trace_factor_trichotomy

#print axioms Frankl.Transferred.strict_u_free_full_trace_reduces_to_factor_or_singletons

#print axioms Frankl.Transferred.erase_projection_card_collision_identity

#print axioms Frankl.Transferred.erase_projection_weighted_frequency_identity

#print axioms Frankl.Transferred.projected_abundance_collision_budget

#print axioms Frankl.Transferred.projected_abundance_lifts_or_forces_full_trace_collision

#print axioms Frankl.Transferred.dominated_projected_image_not_abundant_at_dominator

#print axioms Frankl.Transferred.projected_abundance_yields_dominated_full_trace_collision_avoiding_witness

#print axioms Frankl.Transferred.erase_projection_winner_for_occurring_outside_triple

#print axioms Frankl.Transferred.dominated_projected_nondominator_triple_abundance_forces_trace_avoiding_collision

#print axioms Frankl.Transferred.triple_point_projection_abundance_forces_dominated_singleton_generator

#print axioms Frankl.Transferred.dominated_projected_triple_point_forces_strict_collision_margin

#print axioms Frankl.Transferred.strict_margin_forces_second_w_free_u_collision

#print axioms Frankl.Transferred.incomparable_w_free_collisions_join_below_common_triple_union

#print axioms Frankl.Transferred.maximal_u_collision_erasure_contains_triple_strictly

#print axioms Frankl.Transferred.strict_margin_maximal_collision_strict_trace_or_w_erasure

#print axioms Frankl.Transferred.maximal_collision_no_strict_trace_forces_wz_collisions

#print axioms Frankl.Transferred.maximal_full_trace_generator_iff_double_deletion_collision
