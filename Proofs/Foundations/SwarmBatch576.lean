import SwarmBatch575
open Finset
namespace Frankl
variable {α : Type} [DecidableEq α]
namespace D02
theorem pair_private_charging_or_proper_co_three_restriction (C : Finset (Finset α)) (U Q T A : Finset α) (p q : α) (hCU : ∀ X ∈ C, X ⊆ U) (hC : ∀ X ∈ C, ∀ Y ∈ C, X ∩ Y ∈ C) (hTU : T ⊆ U) (hTcard : T.card = 3) (hQeq : Q = U \ T) (hQ : Q ∈ C) (hA : A ∈ C) (hQA : Q ∩ A = ∅) (hpA : p ∈ A) (hpT : p ∈ T) (hqQ : q ∈ Q) (hminpair : ∀ X ∈ C, ∀ Y ∈ C, X ∩ Y = ∅ → X.Nonempty → Y.Nonempty → Q.card + A.card ≤ X.card + Y.card) : (2 * freq C p ≤ C.card) ∨ (2 * freq C q ≤ C.card) ∨ (∃ X ∈ C, Q ⊂ X ∧ X ⊂ U) ∨ (2 * freq (C.erase U) p ≤ (C.erase U).card) ∨ (2 * freq (C.erase U) q ≤ (C.erase U).card) := by
    let D : Finset (Finset α) := C.erase U
    have hstrong :
        (∃ X ∈ C, Q ⊂ X ∧ X ⊂ U) ∨
          2 * freq D p ≤ D.card ∨ 2 * freq D q ≤ D.card := by
      by_contra hstrong
      have hnotproper : ¬ (∃ X ∈ C, Q ⊂ X ∧ X ⊂ U) := by
        intro h
        exact hstrong (Or.inl h)
      have hnotp : ¬ (2 * freq D p ≤ D.card) := by
        intro h
        exact hstrong (Or.inr (Or.inl h))
      have hnotq : ¬ (2 * freq D q ≤ D.card) := by
        intro h
        exact hstrong (Or.inr (Or.inr h))
      have hgtp : D.card < 2 * freq D p := not_le.mp hnotp
      have hgtq : D.card < 2 * freq D q := not_le.mp hnotq
      let Fp : Finset (Finset α) := D.filter (fun X => p ∈ X)
      let Fq : Finset (Finset α) := D.filter (fun X => q ∈ X)
      have hfp : freq D p = Fp.card := rfl
      have hfq : freq D q = Fq.card := rfl
      have hinter_nonempty : (Fp ∩ Fq).Nonempty := by
        by_contra hne
        have hcardzero : (Fp ∩ Fq).card = 0 := by
          by_contra hzero
          have hpos : 0 < (Fp ∩ Fq).card := Nat.pos_of_ne_zero hzero
          exact hne (Finset.card_pos.mp hpos)
        have hsubUnion : Fp ∪ Fq ⊆ D := by
          intro X hX
          rcases Finset.mem_union.mp hX with hXp | hXq
          · exact (Finset.mem_filter.mp hXp).1
          · exact (Finset.mem_filter.mp hXq).1
        have hleUnion : (Fp ∪ Fq).card ≤ D.card := Finset.card_le_card hsubUnion
        have hcard := Finset.card_union_add_card_inter Fp Fq
        rw [hcardzero] at hcard
        simp at hcard
        rw [hcard] at hleUnion
        have hsum : freq D p + freq D q ≤ D.card := by
          rw [hfp, hfq]
          exact hleUnion
        omega
      rcases hinter_nonempty with ⟨X, hXinter⟩
      have hXFp : X ∈ Fp := (Finset.mem_inter.mp hXinter).1
      have hXFq : X ∈ Fq := (Finset.mem_inter.mp hXinter).2
      have hXD : X ∈ D := (Finset.mem_filter.mp hXFp).1
      have hpX : p ∈ X := (Finset.mem_filter.mp hXFp).2
      have hqX : q ∈ X := (Finset.mem_filter.mp hXFq).2
      have hXerase := Finset.mem_erase.mp hXD
      have hXU : X ≠ U := hXerase.1
      have hXC : X ∈ C := hXerase.2
      have hXQC : X ∩ Q ∈ C := hC X hXC Q hQ
      have hXAC : X ∩ A ∈ C := hC X hXC A hA
      have hqXQ : q ∈ X ∩ Q := Finset.mem_inter.mpr ⟨hqX, hqQ⟩
      have hpXA : p ∈ X ∩ A := Finset.mem_inter.mpr ⟨hpX, hpA⟩
      have hdisj : (X ∩ Q) ∩ (X ∩ A) = ∅ := by
        ext z
        constructor
        · intro hz
          have hz1 := Finset.mem_inter.mp hz
          have hzQ : z ∈ Q := (Finset.mem_inter.mp hz1.1).2
          have hzA : z ∈ A := (Finset.mem_inter.mp hz1.2).2
          have hzQA : z ∈ Q ∩ A := Finset.mem_inter.mpr ⟨hzQ, hzA⟩
          rw [hQA] at hzQA
          simpa using hzQA
        · intro hz
          simpa using hz
      have hmin := hminpair (X ∩ Q) hXQC (X ∩ A) hXAC hdisj
        ⟨q, hqXQ⟩ ⟨p, hpXA⟩
      have hcardQ : (X ∩ Q).card ≤ Q.card :=
        Finset.card_le_card (Finset.inter_subset_right)
      have hcardA : (X ∩ A).card ≤ A.card :=
        Finset.card_le_card (Finset.inter_subset_right)
      have hsumle : (X ∩ Q).card + (X ∩ A).card ≤ Q.card + A.card :=
        Nat.add_le_add hcardQ hcardA
      have hcardQeq : (X ∩ Q).card = Q.card := by omega
      have hcardAeq : (X ∩ A).card = A.card := by omega
      have hQXinter : X ∩ Q = Q :=
        Finset.eq_of_subset_of_card_le (Finset.inter_subset_right) (by omega)
      have hQX : Q ⊆ X := by
        intro z hz
        have hz' : z ∈ X ∩ Q := by
          rw [hQXinter]
          exact hz
        exact (Finset.mem_inter.mp hz').1
      have hpQ : p ∉ Q := by
        intro hpQmem
        rw [hQeq] at hpQmem
        exact (Finset.mem_sdiff.mp hpQmem).2 hpT
      have hXneQ : X ≠ Q := by
        intro hXQ
        exact hpQ (hXQ ▸ hpX)
      have hQssubX : Q ⊂ X :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hQX, Ne.symm hXneQ⟩
      have hXsubU : X ⊆ U := hCU X hXC
      have hXssubU : X ⊂ U :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hXsubU, hXU⟩
      exact hnotproper ⟨X, hXC, hQssubX, hXssubU⟩
    rcases hstrong with hproper | hrest
    · exact Or.inr (Or.inr (Or.inl hproper))
    · rcases hrest with hpD | hqD
      · exact Or.inr (Or.inr (Or.inr (Or.inl hpD)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hqD)))
end D02
end Frankl


#print axioms Frankl.D02.pair_private_charging_or_proper_co_three_restriction
#check Frankl.D02.pair_private_charging_or_proper_co_three_restriction
