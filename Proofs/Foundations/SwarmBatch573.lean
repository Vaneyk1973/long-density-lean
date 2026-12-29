import SwarmBatch572
open Finset
namespace Frankl
variable {α : Type} [DecidableEq α]
namespace D09
theorem maximal_pair_intersection_member_or_strict_zeta_core (F : Finset (Finset α)) (a b : α) (Ma Mb : Finset α) (hc : UC F) (hab : a ≠ b) (hbad : ¬ Winner F) (hMa : Ma ∈ F) (haMa : a ∉ Ma) (hmaxa : ∀ A ∈ F, a ∉ A → A ⊆ Ma) (hMb : Mb ∈ F) (hbMb : b ∉ Mb) (hmaxb : ∀ A ∈ F, b ∉ A → A ⊆ Mb) : (Ma ∩ Mb) ∈ F ∨ ∃ U : Finset α, U ∈ F ∧ U ⊂ (Ma ∩ Mb) ∧ (∀ A ∈ F, A ⊆ (Ma ∩ Mb) → A ⊆ U) ∧ (∀ Y ⊆ (Ma ∩ Mb), (F.filter (fun A => A ⊆ Y)).card = (F.filter (fun A => A ⊆ Y ∩ U)).card) := by
    let X : Finset α := Ma ∩ Mb
    by_cases hXin : X ∈ F
    · exact Or.inl hXin
    · right
      have hex : ∃ A ∈ F, A ⊆ X := by
        by_contra hnone
        have hcover : ∀ A ∈ F, a ∈ A ∨ b ∈ A := by
          intro A hA
          by_cases ha : a ∈ A
          · exact Or.inl ha
          · by_cases hb : b ∈ A
            · exact Or.inr hb
            · have hAMa : A ⊆ Ma := hmaxa A hA ha
              have hAMb : A ⊆ Mb := hmaxb A hA hb
              have hAX : A ⊆ X := by
                intro x hx
                exact Finset.mem_inter.mpr ⟨hAMa hx, hAMb hx⟩
              exact False.elim (hnone ⟨A, hA, hAX⟩)
        have hcoverF : F ⊆ (F.filter (fun A => a ∈ A)) ∪ (F.filter (fun A => b ∈ A)) := by
          intro A hA
          have h := hcover A hA
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          cases h with
          | inl ha => exact Or.inl ⟨hA, ha⟩
          | inr hb => exact Or.inr ⟨hA, hb⟩
        have h1 : F.card ≤ ((F.filter (fun A => a ∈ A)) ∪ (F.filter (fun A => b ∈ A))).card :=
          Finset.card_le_card hcoverF
        have h2 : ((F.filter (fun A => a ∈ A)) ∪ (F.filter (fun A => b ∈ A))).card ≤
            (F.filter (fun A => a ∈ A)).card + (F.filter (fun A => b ∈ A)).card :=
          Finset.card_union_le _ _
        have hcardcover : F.card ≤ (F.filter (fun A => a ∈ A)).card + (F.filter (fun A => b ∈ A)).card :=
          le_trans h1 h2
        have hfa : 2 * (F.filter (fun A => a ∈ A)).card < F.card := by
          have hnot : ¬ F.card ≤ 2 * (F.filter (fun A => a ∈ A)).card := by
            intro hle
            exact hbad ⟨a, by
              unfold Abundant freq
              exact hle⟩
          omega
        have hfb : 2 * (F.filter (fun A => b ∈ A)).card < F.card := by
          have hnot : ¬ F.card ≤ 2 * (F.filter (fun A => b ∈ A)).card := by
            intro hle
            exact hbad ⟨b, by
              unfold Abundant freq
              exact hle⟩
          omega
        omega
      obtain ⟨A0, hA0F, hA0X⟩ := hex
      let S : Finset (Finset α) := F.filter (fun A => A ⊆ X)
      have hA0S : A0 ∈ S := Finset.mem_filter.mpr ⟨hA0F, hA0X⟩
      have hunion : ∀ R : Finset (Finset α),
          (∀ C ∈ R, C ∈ F ∧ C ⊆ X) →
          R = ∅ ∨ ∃ U : Finset α, U ∈ F ∧ U ⊆ X ∧ ∀ C ∈ R, C ⊆ U := by
        intro R
        induction R using Finset.induction with
        | empty =>
            intro _
            exact Or.inl rfl
        | insert C R hCnot ih =>
            intro hR
            have hCmem : C ∈ insert C R := by
              rw [Finset.mem_insert]
              exact Or.inl rfl
            have hCFX : C ∈ F ∧ C ⊆ X := hR C hCmem
            have hRsub : ∀ D ∈ R, D ∈ F ∧ D ⊆ X := by
              intro D hD
              have hDins : D ∈ insert C R := by
                rw [Finset.mem_insert]
                exact Or.inr hD
              exact hR D hDins
            have hrec := ih hRsub
            cases hrec with
            | inl hRempty =>
                right
                refine ⟨C, hCFX.1, hCFX.2, ?_⟩
                intro D hD
                rw [Finset.mem_insert] at hD
                cases hD with
                | inl hDC =>
                    subst D
                    intro x hx
                    exact hx
                | inr hDR =>
                    rw [hRempty] at hDR
                    have hfalse : False := by simpa using hDR
                    exact False.elim hfalse
            | inr hU =>
                obtain ⟨U, hUF, hUX, hUR⟩ := hU
                right
                refine ⟨U ∪ C, hc U hUF C hCFX.1, ?_, ?_⟩
                · intro x hx
                  rw [Finset.mem_union] at hx
                  cases hx with
                  | inl hxU => exact hUX hxU
                  | inr hxC => exact hCFX.2 hxC
                · intro D hD
                  rw [Finset.mem_insert] at hD
                  cases hD with
                  | inl hDC =>
                      subst D
                      intro x hx
                      rw [Finset.mem_union]
                      exact Or.inr hx
                  | inr hDR =>
                      intro x hx
                      have hxU : x ∈ U := hUR D hDR hx
                      rw [Finset.mem_union]
                      exact Or.inl hxU
      have hSsub : ∀ C ∈ S, C ∈ F ∧ C ⊆ X := by
        intro C hC
        rw [Finset.mem_filter] at hC
        exact hC
      have hres := hunion S hSsub
      cases hres with
      | inl hSempty =>
          rw [hSempty] at hA0S
          have hfalse : False := by simpa using hA0S
          exact False.elim hfalse
      | inr hU =>
          obtain ⟨U, hUF, hUX, hUR⟩ := hU
          refine ⟨U, hUF, ?_, ?_, ?_⟩
          · have hne : U ≠ X := by
              intro hUXeq
              apply hXin
              rw [← hUXeq]
              exact hUF
            exact Finset.ssubset_iff_subset_ne.mpr ⟨hUX, hne⟩
          · intro A hAF hAX
            exact hUR A (Finset.mem_filter.mpr ⟨hAF, hAX⟩)
          · intro Y hYX
            have hfilter : F.filter (fun A => A ⊆ Y) = F.filter (fun A => A ⊆ Y ∩ U) := by
              apply Finset.filter_congr
              intro A hAF
              constructor
              · intro hAY
                have hAX : A ⊆ X := by
                  intro x hx
                  exact hYX (hAY hx)
                have hAU : A ⊆ U := hUR A (Finset.mem_filter.mpr ⟨hAF, hAX⟩)
                intro x hx
                exact Finset.mem_inter.mpr ⟨hAY hx, hAU hx⟩
              · intro hAYU
                intro x hx
                exact (Finset.mem_inter.mp (hAYU hx)).1
            exact congrArg (fun S : Finset (Finset α) => S.card) hfilter
end D09
end Frankl


#print axioms Frankl.D09.maximal_pair_intersection_member_or_strict_zeta_core
#check Frankl.D09.maximal_pair_intersection_member_or_strict_zeta_core
