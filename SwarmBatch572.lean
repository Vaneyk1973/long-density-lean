import NativePack
open Finset
namespace Frankl
variable {α : Type} [DecidableEq α]
namespace D10
theorem erasable_split_member_eq_double_deletion {α : Type} [DecidableEq α] (F : Finset (Finset α)) (T M A : Finset α) (u x w z : α) (hc : UC F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hTM : T ⊆ M) (hM : M ∈ F) (huM : u ∈ M) (hMdel : M.erase u ∈ F) (hA : A ∈ F) (huA : u ∈ A) (hAtrace : A ∩ T = {x}) (hAdel : A.erase u ∈ F) (hcw : (F.filter (fun C : Finset α => x ∈ C ∧ u ∈ C ∧ C.erase u ∈ F ∧ w ∈ C)).card = 1) : A = (M.erase w).erase z := by
    have hxT : x ∈ T := by
      rw [hTset]
      simp
    have hwT : w ∈ T := by
      rw [hTset]
      simp
    have hzT : z ∈ T := by
      rw [hTset]
      simp
    have hxAT : x ∈ A ∩ T := by
      rw [hAtrace]
      simp
    have hxA : x ∈ A := (Finset.mem_inter.mp hxAT).1
    have hxM : x ∈ M := hTM hxT
    have hwM : w ∈ M := hTM hwT
    have hwA : w ∉ A := by
      intro hwA
      have hwAT : w ∈ A ∩ T := Finset.mem_inter.mpr ⟨hwA, hwT⟩
      rw [hAtrace] at hwAT
      have hwx : w = x := Finset.mem_singleton.mp hwAT
      exact hxw hwx.symm
    have hzA : z ∉ A := by
      intro hzA
      have hzAT : z ∈ A ∩ T := Finset.mem_inter.mpr ⟨hzA, hzT⟩
      rw [hAtrace] at hzAT
      have hzx : z = x := Finset.mem_singleton.mp hzAT
      exact hxz hzx.symm
    have herase_union : (A ∪ T).erase u = A.erase u ∪ T := by
      ext a
      constructor
      · intro ha
        have ha' := Finset.mem_erase.mp ha
        have hne : a ≠ u := ha'.1
        have hmem : a ∈ A ∨ a ∈ T := Finset.mem_union.mp ha'.2
        rcases hmem with haA | haT
        · rw [Finset.mem_union]
          left
          exact Finset.mem_erase.mpr ⟨hne, haA⟩
        · rw [Finset.mem_union]
          right
          exact haT
      · intro ha
        have hmem : a ∈ A.erase u ∨ a ∈ T := Finset.mem_union.mp ha
        rw [Finset.mem_erase]
        constructor
        · intro hau
          rcases hmem with haAe | haT
          · exact (Finset.mem_erase.mp haAe).1 hau
          · rw [hau] at haT
            exact huT haT
        · rw [Finset.mem_union]
          rcases hmem with haAe | haT
          · left
            exact (Finset.mem_erase.mp haAe).2
          · right
            exact haT
    have hATmem : A ∪ T ∈ F := hc A hA T hTmem
    have hATdelmem : (A ∪ T).erase u ∈ F := by
      rw [herase_union]
      exact hc (A.erase u) hAdel T hTmem
    have hATfilter : A ∪ T ∈ F.filter (fun C : Finset α => x ∈ C ∧ u ∈ C ∧ C.erase u ∈ F ∧ w ∈ C) := by
      rw [Finset.mem_filter]
      refine ⟨hATmem, ?_⟩
      refine ⟨?_, ?_⟩
      · exact Finset.mem_union.mpr (Or.inl hxA)
      refine ⟨?_, ?_⟩
      · exact Finset.mem_union.mpr (Or.inl huA)
      refine ⟨?_, ?_⟩
      · exact hATdelmem
      · exact Finset.mem_union.mpr (Or.inr hwT)
    have hMfilter : M ∈ F.filter (fun C : Finset α => x ∈ C ∧ u ∈ C ∧ C.erase u ∈ F ∧ w ∈ C) := by
      rw [Finset.mem_filter]
      refine ⟨hM, ?_⟩
      refine ⟨?_, ?_⟩
      · exact hxM
      refine ⟨?_, ?_⟩
      · exact huM
      refine ⟨?_, ?_⟩
      · exact hMdel
      · exact hwM
    rcases Finset.card_eq_one.mp hcw with ⟨C, hC⟩
    have hATeqC : A ∪ T = C := by
      have hmem : A ∪ T ∈ ({C} : Finset (Finset α)) := by
        rw [← hC]
        exact hATfilter
      exact Finset.mem_singleton.mp hmem
    have hMeqC : M = C := by
      have hmem : M ∈ ({C} : Finset (Finset α)) := by
        rw [← hC]
        exact hMfilter
      exact Finset.mem_singleton.mp hmem
    have hATM : A ∪ T = M := hATeqC.trans hMeqC.symm
    ext a
    constructor
    · intro ha
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro haz
        rw [haz] at ha
        exact hzA ha
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro haw
        rw [haw] at ha
        exact hwA ha
      · have hmem : a ∈ A ∪ T := Finset.mem_union.mpr (Or.inl ha)
        rw [hATM] at hmem
        exact hmem
    · intro ha
      have haz : a ≠ z := (Finset.mem_erase.mp ha).1
      have haMw : a ∈ M.erase w := (Finset.mem_erase.mp ha).2
      have haw : a ≠ w := (Finset.mem_erase.mp haMw).1
      have haM : a ∈ M := (Finset.mem_erase.mp haMw).2
      have haUnion : a ∈ A ∪ T := by
        rw [hATM]
        exact haM
      rcases Finset.mem_union.mp haUnion with haA | haT
      · exact haA
      · rw [hTset] at haT
        simp only [Finset.mem_insert, Finset.mem_singleton] at haT
        rcases haT with h | h | h
        · rw [h]
          exact hxA
        · exact False.elim (haw h)
        · exact False.elim (haz h)
end D10
namespace D06
theorem two_cycle_unit_gap_trace_dichotomy (F : Finset (Finset α)) (T Ma Mb Mc : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hTcard : T.card = 3) (hMa : Ma ∈ F) (hMb : Mb ∈ F) (hMc : Mc ∈ F) (haMa : a ∉ Ma) (hbMb : b ∉ Mb) (hcMc : c ∉ Mc) (hmaxa : ∀ A ∈ F, a ∉ A → A ⊆ Ma) (hmaxb : ∀ A ∈ F, b ∉ A → A ⊆ Mb) (hmaxc : ∀ A ∈ F, c ∉ A → A ⊆ Mc) (hba : b ∉ Ma) (hab : a ∉ Mb) (hnw : ¬ Winner F) : ∃ C ∈ F, ∃ D ∈ F, C ⊂ D ∧ D \ C = {c} ∧ ((T ⊂ D ∧ C ∩ T = {a, b}) ∨ (D ⊆ Ma ∧ Ma ∩ T = {c})) := by
    obtain ⟨C, hCF, D, hDF, hCD, hdiff⟩ :=
      two_cycle_of_maximal_triple_avoiders_forces_unit_gap_at_third_point F T a b c Ma Mb Mc hc hT hTset hTcard hMa hMb hMc haMa hbMb hcMc hmaxa hmaxb hmaxc hba hab hnw
    have hsubCD : C ⊆ D := (Finset.ssubset_iff_subset_ne.mp hCD).1
    have hcDiff : c ∈ D \ C := by
      rw [hdiff]
      exact Finset.mem_singleton.mpr rfl
    have hcD : c ∈ D := (Finset.mem_sdiff.mp hcDiff).1
    have hcC : c ∉ C := (Finset.mem_sdiff.mp hcDiff).2
    have card_pair_le_two : ∀ (x y : α), ({x, y} : Finset α).card ≤ 2 := by
      intro x y
      change (insert x ({y} : Finset α)).card ≤ 2
      have hle := Finset.card_insert_le x ({y} : Finset α)
      simp only [Finset.card_singleton] at hle
      omega
    have habne : a ≠ b := by
      intro h
      have hsubT : T ⊆ ({a, c} : Finset α) := by
        intro x hx
        rw [hTset] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hx with hxa | hxb | hxc
        · exact Or.inl hxa
        · exact Or.inl (hxb.trans h.symm)
        · exact Or.inr hxc
      have hcardle : T.card ≤ ({a, c} : Finset α).card := Finset.card_le_card hsubT
      have hle2 : ({a, c} : Finset α).card ≤ 2 := card_pair_le_two a c
      omega
    have hacne : a ≠ c := by
      intro h
      have hsubT : T ⊆ ({a, b} : Finset α) := by
        intro x hx
        rw [hTset] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hx with hxa | hxb | hxc
        · exact Or.inl hxa
        · exact Or.inr hxb
        · exact Or.inl (hxc.trans h.symm)
      have hcardle : T.card ≤ ({a, b} : Finset α).card := Finset.card_le_card hsubT
      have hle2 : ({a, b} : Finset α).card ≤ 2 := card_pair_le_two a b
      omega
    have hbcne : b ≠ c := by
      intro h
      have hsubT : T ⊆ ({a, b} : Finset α) := by
        intro x hx
        rw [hTset] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hx with hxa | hxb | hxc
        · exact Or.inl hxa
        · exact Or.inr hxb
        · exact Or.inr (hxc.trans h.symm)
      have hcardle : T.card ≤ ({a, b} : Finset α).card := Finset.card_le_card hsubT
      have hle2 : ({a, b} : Finset α).card ≤ 2 := card_pair_le_two a b
      omega
    by_cases haD : a ∈ D
    · have hbD : b ∈ D := by
        by_contra hb_not
        have hDsubMb : D ⊆ Mb := hmaxb D hDF hb_not
        exact hab (hDsubMb haD)
      have haC : a ∈ C := by
        by_contra ha_not
        have haDiff : a ∈ D \ C := Finset.mem_sdiff.mpr ⟨haD, ha_not⟩
        rw [hdiff] at haDiff
        have haeqc : a = c := Finset.mem_singleton.mp haDiff
        exact hacne haeqc
      have hbC : b ∈ C := by
        by_contra hb_notC
        have hbDiff : b ∈ D \ C := Finset.mem_sdiff.mpr ⟨hbD, hb_notC⟩
        rw [hdiff] at hbDiff
        have hbeqc : b = c := Finset.mem_singleton.mp hbDiff
        exact hbcne hbeqc
      have hTDsub : T ⊆ D := by
        intro x hx
        rw [hTset] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxb | hxc
        · rw [hxa]
          exact haD
        · rw [hxb]
          exact hbD
        · rw [hxc]
          exact hcD
      have hDneT : D ≠ T := by
        intro hDT
        have hCpair : C = ({a, b} : Finset α) := by
          apply Finset.ext
          intro x
          constructor
          · intro hxC
            have hxD : x ∈ D := hsubCD hxC
            rw [hDT, hTset] at hxD
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxD
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hxD with hxa | hxb | hxc
            · exact Or.inl hxa
            · exact Or.inr hxb
            · exfalso
              rw [hxc] at hxC
              exact hcC hxC
          · intro hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxa | hxb
            · rw [hxa]
              exact haC
            · rw [hxb]
              exact hbC
        have hpairF : ({a, b} : Finset α) ∈ F := by
          rw [← hCpair]
          exact hCF
        have hAb := pair_abundant F hc a b habne hpairF
        rcases hAb with hAb | hAb
        · exact hnw ⟨a, hAb⟩
        · exact hnw ⟨b, hAb⟩
      have hTstrictD : T ⊂ D := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hTDsub, ?_⟩
        intro hTD
        exact hDneT hTD.symm
      have hCT : C ∩ T = ({a, b} : Finset α) := by
        apply Finset.ext
        intro x
        constructor
        · intro hx
          have hxC := (Finset.mem_inter.mp hx).1
          have hxT := (Finset.mem_inter.mp hx).2
          rw [hTset] at hxT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hxT with hxa | hxb | hxc
          · exact Or.inl hxa
          · exact Or.inr hxb
          · exfalso
            rw [hxc] at hxC
            exact hcC hxC
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_inter.mpr ⟨?_, ?_⟩
          · rcases hx with hxa | hxb
            · rw [hxa]
              exact haC
            · rw [hxb]
              exact hbC
          · rw [hTset]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hx with hxa | hxb
            · exact Or.inl hxa
            · exact Or.inr (Or.inl hxb)
      refine ⟨C, hCF, D, hDF, hCD, hdiff, Or.inl ?_⟩
      exact ⟨hTstrictD, hCT⟩
    · have hDsubMa : D ⊆ Ma := hmaxa D hDF haD
      have hcMa : c ∈ Ma := hDsubMa hcD
      have hMaT : Ma ∩ T = ({c} : Finset α) := by
        apply Finset.ext
        intro x
        constructor
        · intro hx
          have hxMa := (Finset.mem_inter.mp hx).1
          have hxT := (Finset.mem_inter.mp hx).2
          rw [hTset] at hxT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
          simp only [Finset.mem_singleton]
          rcases hxT with hxa | hxb | hxc
          · rw [hxa] at hxMa
            exact False.elim (haMa hxMa)
          · rw [hxb] at hxMa
            exact False.elim (hba hxMa)
          · exact hxc
        · intro hx
          simp only [Finset.mem_singleton] at hx
          rw [hx]
          refine Finset.mem_inter.mpr ⟨hcMa, ?_⟩
          rw [hTset]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr trivial)
      refine ⟨C, hCF, D, hDF, hCD, hdiff, Or.inr ?_⟩
      exact ⟨hDsubMa, hMaT⟩
end D06
namespace D05
theorem complementary_singleton_union_collision_splits_full_trace_or_hits_pair_union (F : Finset (Finset α)) (T A B0 C0 P : Finset α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hA : A ∈ F) (hP : P ⊆ T) (hPcard : P.card = 2) (hAtrace : A ∩ T = P) (hB0 : B0 ∈ F) (hC0 : C0 ∈ F) (hB0trace : B0 ∩ T = T \ P) (hC0trace : C0 ∩ T = T \ P) (hne : B0 ≠ C0) (hsame : A ∪ B0 = A ∪ C0) : (A ∪ B0 = A ∪ T) ∨ ∃ X ∈ F, ∃ Y ∈ F, X ⊂ (A ∪ B0) ∧ Y ⊂ (A ∪ B0) ∧ X ∩ T = T ∧ Y ∩ T = T ∧ X ∪ Y = A ∪ B0 := by
    have hTsubU : T ⊆ A ∪ B0 := by
      intro t ht
      by_cases htP : t ∈ P
      · have htInter : t ∈ A ∩ T := by
          rw [hAtrace]
          exact htP
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp htInter).1)
      · have htDiff : t ∈ T \ P := Finset.mem_sdiff.mpr ⟨ht, htP⟩
        have htInter : t ∈ B0 ∩ T := by
          rw [hB0trace]
          exact htDiff
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp htInter).1)
    by_cases hU : A ∪ B0 = A ∪ T
    · exact Or.inl hU
    · have hAUTmem : A ∪ T ∈ F := hc A hA T hT
      have hAUTtrace : (A ∪ T) ∩ T = T := by
        ext t
        constructor
        · intro ht
          exact (Finset.mem_inter.mp ht).2
        · intro ht
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr ht), ht⟩
      have hATsubU : A ∪ T ⊆ A ∪ B0 := by
        intro t ht
        rcases Finset.mem_union.mp ht with htA | htT
        · exact Finset.mem_union.mpr (Or.inl htA)
        · exact hTsubU htT
      have hATssub : A ∪ T ⊂ A ∪ B0 := by
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨hATsubU, fun heq => hU heq.symm⟩
      have hB0TsubU : B0 ∪ T ⊆ A ∪ B0 := by
        intro t ht
        rcases Finset.mem_union.mp ht with htB | htT
        · exact Finset.mem_union.mpr (Or.inr htB)
        · exact hTsubU htT
      have hC0TsubU : C0 ∪ T ⊆ A ∪ B0 := by
        intro t ht
        rcases Finset.mem_union.mp ht with htC | htT
        · rw [hsame]
          exact Finset.mem_union.mpr (Or.inr htC)
        · exact hTsubU htT
      by_cases hB0eq : B0 ∪ T = A ∪ B0
      · have hC0ne : C0 ∪ T ≠ A ∪ B0 := by
          intro hC0eq
          have hEq : B0 ∪ T = C0 ∪ T := hB0eq.trans hC0eq.symm
          have hBC : B0 = C0 := by
            ext t
            constructor
            · intro htB
              have htU : t ∈ B0 ∪ T := Finset.mem_union.mpr (Or.inl htB)
              have htU' : t ∈ C0 ∪ T := by
                rw [← hEq]
                exact htU
              rcases Finset.mem_union.mp htU' with htC | htT
              · exact htC
              · have htInterB : t ∈ B0 ∩ T := Finset.mem_inter.mpr ⟨htB, htT⟩
                rw [hB0trace] at htInterB
                have htInterC : t ∈ C0 ∩ T := by
                  rw [hC0trace]
                  exact htInterB
                exact (Finset.mem_inter.mp htInterC).1
            · intro htC
              have htU : t ∈ C0 ∪ T := Finset.mem_union.mpr (Or.inl htC)
              have htU' : t ∈ B0 ∪ T := by
                rw [hEq]
                exact htU
              rcases Finset.mem_union.mp htU' with htB | htT
              · exact htB
              · have htInterC : t ∈ C0 ∩ T := Finset.mem_inter.mpr ⟨htC, htT⟩
                rw [hC0trace] at htInterC
                have htInterB : t ∈ B0 ∩ T := by
                  rw [hB0trace]
                  exact htInterC
                exact (Finset.mem_inter.mp htInterB).1
          exact hne hBC
        have hC0Tssub : C0 ∪ T ⊂ A ∪ B0 := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨hC0TsubU, hC0ne⟩
        have hC0Tmem : C0 ∪ T ∈ F := hc C0 hC0 T hT
        have hC0Ttrace : (C0 ∪ T) ∩ T = T := by
          ext t
          constructor
          · intro ht
            exact (Finset.mem_inter.mp ht).2
          · intro ht
            exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr ht), ht⟩
        have hunionC0 : (A ∪ T) ∪ (C0 ∪ T) = A ∪ B0 := by
          ext t
          constructor
          · intro ht
            rcases Finset.mem_union.mp ht with ht1 | ht2
            · rcases Finset.mem_union.mp ht1 with htA | htT
              · exact Finset.mem_union.mpr (Or.inl htA)
              · exact hTsubU htT
            · rcases Finset.mem_union.mp ht2 with htC | htT
              · rw [hsame]
                exact Finset.mem_union.mpr (Or.inr htC)
              · exact hTsubU htT
          · intro ht
            rcases Finset.mem_union.mp ht with htA | htB
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl htA)))
            · have ht' : t ∈ A ∪ C0 := by
                rw [← hsame]
                exact Finset.mem_union.mpr (Or.inr htB)
              rcases Finset.mem_union.mp ht' with htA | htC
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl htA)))
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl htC)))
        exact Or.inr ⟨A ∪ T, hAUTmem, C0 ∪ T, hC0Tmem, hATssub, hC0Tssub, hAUTtrace, hC0Ttrace, hunionC0⟩
      · have hB0Tssub : B0 ∪ T ⊂ A ∪ B0 := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨hB0TsubU, hB0eq⟩
        have hB0Tmem : B0 ∪ T ∈ F := hc B0 hB0 T hT
        have hB0Ttrace : (B0 ∪ T) ∩ T = T := by
          ext t
          constructor
          · intro ht
            exact (Finset.mem_inter.mp ht).2
          · intro ht
            exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr ht), ht⟩
        have hunionB0 : (A ∪ T) ∪ (B0 ∪ T) = A ∪ B0 := by
          ext t
          constructor
          · intro ht
            rcases Finset.mem_union.mp ht with ht1 | ht2
            · rcases Finset.mem_union.mp ht1 with htA | htT
              · exact Finset.mem_union.mpr (Or.inl htA)
              · exact hTsubU htT
            · rcases Finset.mem_union.mp ht2 with htB | htT
              · exact Finset.mem_union.mpr (Or.inr htB)
              · exact hTsubU htT
          · intro ht
            rcases Finset.mem_union.mp ht with htA | htB
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl htA)))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl htB)))
        exact Or.inr ⟨A ∪ T, hAUTmem, B0 ∪ T, hB0Tmem, hATssub, hB0Tssub, hAUTtrace, hB0Ttrace, hunionB0⟩
end D05
namespace D08
theorem singleton_supports_join_to_unique_pair_supports (F : Finset (Finset α)) (T A B C Uab Uac Ubc : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTeq : T = {a, b, c}) (h3 : T.card = 3) (hab : (F.filter (fun D => D ∩ T = {a, b})).image (fun D => D \ T) = {Uab}) (hac : (F.filter (fun D => D ∩ T = {a, c})).image (fun D => D \ T) = {Uac}) (hbc : (F.filter (fun D => D ∩ T = {b, c})).image (fun D => D \ T) = {Ubc}) (hA : A ∈ F) (hAtrace : A ∩ T = {a}) (hB : B ∈ F) (hBtrace : B ∩ T = {b}) (hC : C ∈ F) (hCtrace : C ∩ T = {c}) (hnw : ¬ Winner F) : (A \ T).Nonempty ∧ (B \ T).Nonempty ∧ (C \ T).Nonempty ∧ (A \ T) ∪ (B \ T) = Uab ∧ (A \ T) ∪ (C \ T) = Uac ∧ (B \ T) ∪ (C \ T) = Ubc := by
    have hAne : (A \ T).Nonempty := by
      by_contra hne
      have hsubAT : A ⊆ T := by
        intro x hxA
        by_contra hxT
        exact hne ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxT⟩⟩
      have hinter : A ∩ T = A := by
        ext x
        constructor
        · intro hx
          exact (Finset.mem_inter.mp hx).1
        · intro hx
          exact Finset.mem_inter.mpr ⟨hx, hsubAT hx⟩
      have hAeq : A = {a} := by
        rw [← hinter]
        exact hAtrace
      have hsing : ({a} : Finset α) ∈ F := by
        simpa [hAeq] using hA
      exact hnw ⟨a, singleton_abundant F hc a hsing⟩
    have hBne : (B \ T).Nonempty := by
      by_contra hne
      have hsubBT : B ⊆ T := by
        intro x hxB
        by_contra hxT
        exact hne ⟨x, Finset.mem_sdiff.mpr ⟨hxB, hxT⟩⟩
      have hinter : B ∩ T = B := by
        ext x
        constructor
        · intro hx
          exact (Finset.mem_inter.mp hx).1
        · intro hx
          exact Finset.mem_inter.mpr ⟨hx, hsubBT hx⟩
      have hBeq : B = {b} := by
        rw [← hinter]
        exact hBtrace
      have hsing : ({b} : Finset α) ∈ F := by
        simpa [hBeq] using hB
      exact hnw ⟨b, singleton_abundant F hc b hsing⟩
    have hCne : (C \ T).Nonempty := by
      by_contra hne
      have hsubCT : C ⊆ T := by
        intro x hxC
        by_contra hxT
        exact hne ⟨x, Finset.mem_sdiff.mpr ⟨hxC, hxT⟩⟩
      have hinter : C ∩ T = C := by
        ext x
        constructor
        · intro hx
          exact (Finset.mem_inter.mp hx).1
        · intro hx
          exact Finset.mem_inter.mpr ⟨hx, hsubCT hx⟩
      have hCeq : C = {c} := by
        rw [← hinter]
        exact hCtrace
      have hsing : ({c} : Finset α) ∈ F := by
        simpa [hCeq] using hC
      exact hnw ⟨c, singleton_abundant F hc c hsing⟩
    have hABtrace : (A ∪ B) ∩ T = {a, b} := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxAB, hxT⟩
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · have hxAT : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
          rw [hAtrace, Finset.mem_singleton] at hxAT
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hxAT
        · have hxBT : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hxT⟩
          rw [hBtrace, Finset.mem_singleton] at hxBT
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr hxBT
      · intro hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxb
        · rw [hxa]
          have haAT : a ∈ A ∩ T := by
            rw [hAtrace]
            exact Finset.mem_singleton.mpr rfl
          rcases Finset.mem_inter.mp haAT with ⟨haA, haT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haA), haT⟩
        · rw [hxb]
          have hbBT : b ∈ B ∩ T := by
            rw [hBtrace]
            exact Finset.mem_singleton.mpr rfl
          rcases Finset.mem_inter.mp hbBT with ⟨hbB, hbT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hbB), hbT⟩
    have hsdiffAB : (A ∪ B) \ T = (A \ T) ∪ (B \ T) := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxAB, hxT⟩
        rcases Finset.mem_union.mp hxAB with hxA | hxB
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxA, hxT⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxB, hxT⟩))
      · intro hx
        rcases Finset.mem_union.mp hx with hxA | hxB
        · rcases Finset.mem_sdiff.mp hxA with ⟨hxA, hxT⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hxA), hxT⟩
        · rcases Finset.mem_sdiff.mp hxB with ⟨hxB, hxT⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hxB), hxT⟩
    have hABmem : A ∪ B ∈ F := hc A hA B hB
    have hABfilter : A ∪ B ∈ F.filter (fun D => D ∩ T = {a, b}) := by
      rw [Finset.mem_filter]
      exact ⟨hABmem, hABtrace⟩
    have hABimg : (A ∪ B) \ T ∈ (F.filter (fun D => D ∩ T = {a, b})).image (fun D => D \ T) := by
      rw [Finset.mem_image]
      exact ⟨A ∪ B, hABfilter, rfl⟩
    have hABU : (A ∪ B) \ T = Uab := by
      rw [hab] at hABimg
      exact Finset.mem_singleton.mp hABimg
    have hABjoin : (A \ T) ∪ (B \ T) = Uab := by
      rw [← hsdiffAB]
      exact hABU
    have hACtrace : (A ∪ C) ∩ T = {a, c} := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxAC, hxT⟩
        rcases Finset.mem_union.mp hxAC with hxA | hxC
        · have hxAT : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
          rw [hAtrace, Finset.mem_singleton] at hxAT
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hxAT
        · have hxCT : x ∈ C ∩ T := Finset.mem_inter.mpr ⟨hxC, hxT⟩
          rw [hCtrace, Finset.mem_singleton] at hxCT
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr hxCT
      · intro hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxc
        · rw [hxa]
          have haAT : a ∈ A ∩ T := by
            rw [hAtrace]
            exact Finset.mem_singleton.mpr rfl
          rcases Finset.mem_inter.mp haAT with ⟨haA, haT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haA), haT⟩
        · rw [hxc]
          have hcCT : c ∈ C ∩ T := by
            rw [hCtrace]
            exact Finset.mem_singleton.mpr rfl
          rcases Finset.mem_inter.mp hcCT with ⟨hcC, hcT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hcC), hcT⟩
    have hsdiffAC : (A ∪ C) \ T = (A \ T) ∪ (C \ T) := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxAC, hxT⟩
        rcases Finset.mem_union.mp hxAC with hxA | hxC
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxA, hxT⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxC, hxT⟩))
      · intro hx
        rcases Finset.mem_union.mp hx with hxA | hxC
        · rcases Finset.mem_sdiff.mp hxA with ⟨hxA, hxT⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hxA), hxT⟩
        · rcases Finset.mem_sdiff.mp hxC with ⟨hxC, hxT⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hxC), hxT⟩
    have hACmem : A ∪ C ∈ F := hc A hA C hC
    have hACfilter : A ∪ C ∈ F.filter (fun D => D ∩ T = {a, c}) := by
      rw [Finset.mem_filter]
      exact ⟨hACmem, hACtrace⟩
    have hACimg : (A ∪ C) \ T ∈ (F.filter (fun D => D ∩ T = {a, c})).image (fun D => D \ T) := by
      rw [Finset.mem_image]
      exact ⟨A ∪ C, hACfilter, rfl⟩
    have hACU : (A ∪ C) \ T = Uac := by
      rw [hac] at hACimg
      exact Finset.mem_singleton.mp hACimg
    have hACjoin : (A \ T) ∪ (C \ T) = Uac := by
      rw [← hsdiffAC]
      exact hACU
    have hBCtrace : (B ∪ C) ∩ T = {b, c} := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxBC, hxT⟩
        rcases Finset.mem_union.mp hxBC with hxB | hxC
        · have hxBT : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hxT⟩
          rw [hBtrace, Finset.mem_singleton] at hxBT
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hxBT
        · have hxCT : x ∈ C ∩ T := Finset.mem_inter.mpr ⟨hxC, hxT⟩
          rw [hCtrace, Finset.mem_singleton] at hxCT
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr hxCT
      · intro hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxb | hxc
        · rw [hxb]
          have hbBT : b ∈ B ∩ T := by
            rw [hBtrace]
            exact Finset.mem_singleton.mpr rfl
          rcases Finset.mem_inter.mp hbBT with ⟨hbB, hbT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hbB), hbT⟩
        · rw [hxc]
          have hcCT : c ∈ C ∩ T := by
            rw [hCtrace]
            exact Finset.mem_singleton.mpr rfl
          rcases Finset.mem_inter.mp hcCT with ⟨hcC, hcT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hcC), hcT⟩
    have hsdiffBC : (B ∪ C) \ T = (B \ T) ∪ (C \ T) := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxBC, hxT⟩
        rcases Finset.mem_union.mp hxBC with hxB | hxC
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxB, hxT⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxC, hxT⟩))
      · intro hx
        rcases Finset.mem_union.mp hx with hxB | hxC
        · rcases Finset.mem_sdiff.mp hxB with ⟨hxB, hxT⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hxB), hxT⟩
        · rcases Finset.mem_sdiff.mp hxC with ⟨hxC, hxT⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hxC), hxT⟩
    have hBCmem : B ∪ C ∈ F := hc B hB C hC
    have hBCfilter : B ∪ C ∈ F.filter (fun D => D ∩ T = {b, c}) := by
      rw [Finset.mem_filter]
      exact ⟨hBCmem, hBCtrace⟩
    have hBCimg : (B ∪ C) \ T ∈ (F.filter (fun D => D ∩ T = {b, c})).image (fun D => D \ T) := by
      rw [Finset.mem_image]
      exact ⟨B ∪ C, hBCfilter, rfl⟩
    have hBCU : (B ∪ C) \ T = Ubc := by
      rw [hbc] at hBCimg
      exact Finset.mem_singleton.mp hBCimg
    have hBCjoin : (B \ T) ∪ (C \ T) = Ubc := by
      rw [← hsdiffBC]
      exact hBCU
    exact ⟨hAne, hBne, hCne, hABjoin, hACjoin, hBCjoin⟩
end D08
namespace D02
theorem maximal_private_point_dual_degree_sum_bound (C M : Finset (Finset α)) (p : Finset α → α)
        (hC : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C)
        (hMsub : M ⊆ C)
        (hM2 : 2 ≤ M.card)
        (hMinter : ∀ x : α, ∃ A ∈ M, x ∉ A)
        (hMcov : ∀ D ∈ C, ∃ A ∈ M, D ⊆ A)
        (hpriv : ∀ A ∈ M, p A ∉ A ∧ ∀ B ∈ M, B ≠ A → p A ∈ B) :
        ∅ ∈ C ∧
          ∑ A ∈ M, (C.filter (fun D => p A ∈ D)).card ≤ (M.card - 1) * C.card := by
    have hMne : M.Nonempty := by
      apply Finset.card_pos.mp
      omega
    have hmeet : ∀ N : Finset (Finset α), N ⊆ M → N.Nonempty →
        ∃ J ∈ C, ∀ x : α, x ∈ J ↔ ∀ A ∈ N, x ∈ A := by
      intro N
      induction N using Finset.induction_on with
      | empty =>
          intro hsub hne
          rcases hne with ⟨x, hx⟩
          have hfalse : False := by simpa using hx
          exact False.elim hfalse
      | insert A S hAS ih =>
          intro hsub hne
          have hAC : A ∈ C := hMsub (hsub (Finset.mem_insert_self A S))
          rcases Finset.eq_empty_or_nonempty S with hS | hS
          · refine ⟨A, hAC, ?_⟩
            intro x
            constructor
            · intro hxA B hB
              rw [Finset.mem_insert] at hB
              rcases hB with hBA | hBS
              · rw [hBA]
                exact hxA
              · rw [hS] at hBS
                have hfalse : False := by simpa using hBS
                exact False.elim hfalse
            · intro hall
              exact hall A (Finset.mem_insert_self A S)
          · rcases ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)) hS with
              ⟨J, hJC, hJ⟩
            refine ⟨A ∩ J, hC A hAC J hJC, ?_⟩
            intro x
            constructor
            · intro hx
              have hx' := Finset.mem_inter.mp hx
              intro B hB
              rw [Finset.mem_insert] at hB
              rcases hB with hBA | hBS
              · rw [hBA]
                exact hx'.1
              · exact (hJ x).mp hx'.2 B hBS
            · intro hall
              apply Finset.mem_inter.mpr
              constructor
              · exact hall A (Finset.mem_insert_self A S)
              · exact (hJ x).mpr (fun B hB => hall B (Finset.mem_insert_of_mem hB))
    rcases hmeet M (fun x hx => hx) hMne with ⟨J, hJC, hJ⟩
    have hJempty : J = ∅ := by
      apply Finset.ext
      intro x
      constructor
      · intro hxJ
        rcases hMinter x with ⟨A, hAM, hxA⟩
        have hall : ∀ A ∈ M, x ∈ A := (hJ x).mp hxJ
        exact False.elim (hxA (hall A hAM))
      · intro hxempty
        have hfalse : False := by simpa using hxempty
        exact False.elim hfalse
    have h0C : ∅ ∈ C := by
      rw [← hJempty]
      exact hJC
    have hcard_filter_sum : ∀ (S : Finset (Finset α)) (q : Finset α → Prop) [DecidablePred q],
        (S.filter q).card = ∑ x ∈ S, (if q x then 1 else 0) := by
      intro S q hq
      induction S using Finset.induction_on with
      | empty =>
          simp
      | insert x S hx ih =>
          by_cases hqx : q x
          · rw [Finset.filter_insert, if_pos hqx, Finset.sum_insert hx, if_pos hqx]
            simp [hx, ih]
            exact Nat.add_comm _ _
          · rw [Finset.filter_insert, if_neg hqx, Finset.sum_insert hx, if_neg hqx]
            simp [ih]
    have hleft :
        (∑ A ∈ M, (C.filter (fun D => p A ∈ D)).card)
          = ∑ A ∈ M, ∑ D ∈ C, (if p A ∈ D then (1 : ℕ) else 0) := by
      apply Finset.sum_congr rfl
      intro A hA
      exact hcard_filter_sum C (fun D => p A ∈ D)
    have hswap : ∀ N : Finset (Finset α),
        (∑ A ∈ N, ∑ D ∈ C, (if p A ∈ D then (1 : ℕ) else 0))
          = ∑ D ∈ C, ∑ A ∈ N, (if p A ∈ D then (1 : ℕ) else 0) := by
      intro N
      induction N using Finset.induction_on with
      | empty =>
          simp
      | insert B S hB ih =>
          calc
            (∑ A ∈ insert B S, ∑ D ∈ C, (if p A ∈ D then (1 : ℕ) else 0))
                = (∑ D ∈ C, (if p B ∈ D then (1 : ℕ) else 0)) +
                    (∑ A ∈ S, ∑ D ∈ C, (if p A ∈ D then (1 : ℕ) else 0)) := by
                  rw [Finset.sum_insert hB]
            _ = (∑ D ∈ C, (if p B ∈ D then (1 : ℕ) else 0)) +
                  (∑ D ∈ C, ∑ A ∈ S, (if p A ∈ D then (1 : ℕ) else 0)) := by
                  rw [ih]
            _ = ∑ D ∈ C, ((if p B ∈ D then (1 : ℕ) else 0) +
                  ∑ A ∈ S, (if p A ∈ D then (1 : ℕ) else 0)) := by
                  rw [← Finset.sum_add_distrib]
            _ = ∑ D ∈ C, ∑ A ∈ insert B S, (if p A ∈ D then (1 : ℕ) else 0) := by
                  apply Finset.sum_congr rfl
                  intro D hD
                  rw [Finset.sum_insert hB]
    have hpoint : ∀ D ∈ C, (M.filter (fun A => p A ∈ D)).card ≤ M.card - 1 := by
      intro D hDC
      rcases hMcov D hDC with ⟨A0, hA0M, hDsub⟩
      have hpA0notA0 : p A0 ∉ A0 := (hpriv A0 hA0M).1
      have hpA0notD : p A0 ∉ D := by
        intro hpD
        exact hpA0notA0 (hDsub hpD)
      have hle : (M.filter (fun A => p A ∈ D)).card ≤ M.card := by
        apply Finset.card_le_card
        intro A hA
        exact (Finset.mem_filter.mp hA).1
      have hne : (M.filter (fun A => p A ∈ D)).card ≠ M.card := by
        intro heq
        have hpD : p A0 ∈ D := Finset.filter_card_eq heq A0 hA0M
        exact hpA0notD hpD
      omega
    have hsum_le : ∀ S : Finset (Finset α),
        (∀ D ∈ S, (M.filter (fun A => p A ∈ D)).card ≤ M.card - 1) →
          (∑ D ∈ S, (M.filter (fun A => p A ∈ D)).card)
            ≤ S.card * (M.card - 1) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro hb
          simp
      | insert D S hD ih =>
          intro hb
          have hbD : (M.filter (fun A => p A ∈ D)).card ≤ M.card - 1 :=
            hb D (Finset.mem_insert_self D S)
          have hbS : ∀ E ∈ S, (M.filter (fun A => p A ∈ E)).card ≤ M.card - 1 := by
            intro E hE
            exact hb E (Finset.mem_insert_of_mem hE)
          have hrec := ih hbS
          rw [Finset.sum_insert hD]
          have hcardins : (insert D S).card = S.card + 1 := by
            simp [hD]
          rw [hcardins]
          let c : ℕ := M.card - 1
          change (M.filter (fun A => p A ∈ D)).card +
              (∑ E ∈ S, (M.filter (fun A => p A ∈ E)).card) ≤ (S.card + 1) * c
          have hbD' : (M.filter (fun A => p A ∈ D)).card ≤ c := hbD
          have hrec' : (∑ E ∈ S, (M.filter (fun A => p A ∈ E)).card) ≤ S.card * c := hrec
          have hadd : (M.filter (fun A => p A ∈ D)).card +
              (∑ E ∈ S, (M.filter (fun A => p A ∈ E)).card) ≤ c + S.card * c :=
            Nat.add_le_add hbD' hrec'
          have hmul : (S.card + 1) * c = S.card * c + c := by
            rw [Nat.add_mul, Nat.one_mul]
          rw [hmul]
          exact le_trans hadd (le_of_eq (Nat.add_comm c (S.card * c)))
    have htotal_eq :
        (∑ A ∈ M, (C.filter (fun D => p A ∈ D)).card)
          = ∑ D ∈ C, (M.filter (fun A => p A ∈ D)).card := by
      calc
        (∑ A ∈ M, (C.filter (fun D => p A ∈ D)).card)
            = ∑ A ∈ M, ∑ D ∈ C, (if p A ∈ D then (1 : ℕ) else 0) := hleft
        _ = ∑ D ∈ C, ∑ A ∈ M, (if p A ∈ D then (1 : ℕ) else 0) := hswap M
        _ = ∑ D ∈ C, (M.filter (fun A => p A ∈ D)).card := by
              apply Finset.sum_congr rfl
              intro D hD
              exact (hcard_filter_sum M (fun A => p A ∈ D)).symm
    refine ⟨h0C, ?_⟩
    calc
      (∑ A ∈ M, (C.filter (fun D => p A ∈ D)).card)
          = ∑ D ∈ C, (M.filter (fun A => p A ∈ D)).card := htotal_eq
      _ ≤ C.card * (M.card - 1) := hsum_le C hpoint
      _ = (M.card - 1) * C.card := Nat.mul_comm C.card (M.card - 1)
end D02
namespace D09
theorem maximal_pair_absorber_blocks_singleton_trace_extensions (F : Finset (Finset α)) (T M N : Finset α) (a b : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hab : a ≠ b) (hM : M ∈ F) (hN : N ∈ F) (hMtr : M ∩ T = {a}) (hNtr : N ∩ T = {b}) (hMmax : ∀ A ∈ F, A ∩ T = {a} → A ⊆ M) (hNmax : ∀ A ∈ F, A ∩ T = {b} → A ⊆ N) (hnotNM : ¬ N \ T ⊆ M \ T) (hnotMN : ¬ M \ T ⊆ N \ T) : ∃ P ∈ F, P ∩ T = {a, b} ∧ (∀ A ∈ F, A ∩ T ⊆ {a, b} → A ⊆ P) ∧ M ∪ N ⊆ P ∧ (P \ T) ∪ {a} ∉ F ∧ (P \ T) ∪ {b} ∉ F ∧ P ∪ T ∈ F := by
    have haT : a ∈ T := by
      have h : a ∈ M ∩ T := by
        rw [hMtr]
        simp
      exact (Finset.mem_inter.mp h).2
    have hbT : b ∈ T := by
      have h : b ∈ N ∩ T := by
        rw [hNtr]
        simp
      exact (Finset.mem_inter.mp h).2
    have hsub : ({a, b} : Finset α) ⊆ T := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxa | hxb
      · rw [hxa]
        exact haT
      · rw [hxb]
        exact hbT
    have hbnot : a ∉ ({b} : Finset α) := by
      simpa [Finset.mem_singleton] using hab
    have hcard : ({a, b} : Finset α).card = 2 := by
      simpa using Finset.card_insert_of_notMem hbnot
    have hMN : M ∪ N ∈ F := hc M hM N hN
    have hMNtr : (M ∪ N) ∩ T = {a, b} := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxMN, hxT⟩
        rcases Finset.mem_union.mp hxMN with hxM | hxN
        · have hxMT : x ∈ M ∩ T := Finset.mem_inter.mpr ⟨hxM, hxT⟩
          rw [hMtr] at hxMT
          have hxa : x = a := by simpa using hxMT
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hxa
        · have hxNT : x ∈ N ∩ T := Finset.mem_inter.mpr ⟨hxN, hxT⟩
          rw [hNtr] at hxNT
          have hxb : x = b := by simpa using hxNT
          rw [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr hxb
      · intro hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxb
        · have haM : a ∈ M := by
            have h : a ∈ M ∩ T := by
              rw [hMtr]
              simp
            exact (Finset.mem_inter.mp h).1
          rw [hxa]
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haM), haT⟩
        · have hbN : b ∈ N := by
            have h : b ∈ N ∩ T := by
              rw [hNtr]
              simp
            exact (Finset.mem_inter.mp h).1
          rw [hxb]
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hbN), hbT⟩
    have hex : ∃ A ∈ F, A ∩ T = {a, b} := ⟨M ∪ N, hMN, hMNtr⟩
    rcases pair_trace_maximal_absorber_absorbs_subtraces F T {a, b} hc hsub hcard hex with ⟨P, hPF, hPtr, hPabs⟩
    have hMNsub : M ∪ N ⊆ P := by
      apply hPabs (M ∪ N) hMN
      intro x hx
      rw [hMNtr] at hx
      exact hx
    have hNP : N ⊆ P := by
      intro x hx
      exact hMNsub (Finset.mem_union.mpr (Or.inr hx))
    have hMP : M ⊆ P := by
      intro x hx
      exact hMNsub (Finset.mem_union.mpr (Or.inl hx))
    have hNotA : (P \ T) ∪ {a} ∉ F := by
      intro hQ
      have hQtr : ((P \ T) ∪ {a}) ∩ T = {a} := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_inter.mp hx with ⟨hxU, hxT⟩
          rcases Finset.mem_union.mp hxU with hxDiff | hxa
          · exact False.elim ((Finset.mem_sdiff.mp hxDiff).2 hxT)
          · exact hxa
        · intro hx
          have hxa : x = a := by simpa using hx
          rw [hxa]
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr (by simp)), haT⟩
      have hQM : ((P \ T) ∪ {a}) ⊆ M := hMmax ((P \ T) ∪ {a}) hQ hQtr
      have hsubNM : N \ T ⊆ M \ T := by
        intro y hy
        have hyN : y ∈ N := (Finset.mem_sdiff.mp hy).1
        have hyNotT : y ∉ T := (Finset.mem_sdiff.mp hy).2
        have hyP : y ∈ P := hNP hyN
        have hyPT : y ∈ P \ T := Finset.mem_sdiff.mpr ⟨hyP, hyNotT⟩
        have hyQ : y ∈ (P \ T) ∪ {a} := Finset.mem_union.mpr (Or.inl hyPT)
        have hyM : y ∈ M := hQM hyQ
        exact Finset.mem_sdiff.mpr ⟨hyM, hyNotT⟩
      exact hnotNM hsubNM
    have hNotB : (P \ T) ∪ {b} ∉ F := by
      intro hQ
      have hQtr : ((P \ T) ∪ {b}) ∩ T = {b} := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_inter.mp hx with ⟨hxU, hxT⟩
          rcases Finset.mem_union.mp hxU with hxDiff | hxb
          · exact False.elim ((Finset.mem_sdiff.mp hxDiff).2 hxT)
          · exact hxb
        · intro hx
          have hxb : x = b := by simpa using hx
          rw [hxb]
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr (by simp)), hbT⟩
      have hQN : ((P \ T) ∪ {b}) ⊆ N := hNmax ((P \ T) ∪ {b}) hQ hQtr
      have hsubMN : M \ T ⊆ N \ T := by
        intro y hy
        have hyM : y ∈ M := (Finset.mem_sdiff.mp hy).1
        have hyNotT : y ∉ T := (Finset.mem_sdiff.mp hy).2
        have hyP : y ∈ P := hMP hyM
        have hyPT : y ∈ P \ T := Finset.mem_sdiff.mpr ⟨hyP, hyNotT⟩
        have hyQ : y ∈ (P \ T) ∪ {b} := Finset.mem_union.mpr (Or.inl hyPT)
        have hyN : y ∈ N := hQN hyQ
        exact Finset.mem_sdiff.mpr ⟨hyN, hyNotT⟩
      exact hnotMN hsubMN
    have hPT : P ∪ T ∈ F := hc P hPF T hT
    exact ⟨P, hPF, hPtr, hPabs, hMNsub, hNotA, hNotB, hPT⟩
end D09
namespace D10
theorem irreducible_singleton_generator_removal_makes_w_z_abundant (F : Finset (Finset α)) (T R : Finset α) (u x w z : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hTcard : T.card = 3) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (hRmem : R ∈ F) (huR : u ∈ R) (hRtrace : R ∩ T = {x}) (hRirr : ∀ A ∈ F, ∀ B ∈ F, A ∪ B = R → A = R ∨ B = R) : Abundant (F.erase R) w ∧ Abundant (F.erase R) z := by
    have hexact :
        ∀ y ∈ T, 2 * freq F y + 1 = F.card :=
      (incidence_minimizer_triple_exact_and_irreducible_trace_bound
        F hc hbad hmin T hTmem hTcard hno).1
    have hwT : w ∈ T := by
      rw [hTset]
      simp
    have hzT : z ∈ T := by
      rw [hTset]
      simp
    have hwR : w ∉ R := by
      intro hwR
      have hwInter : w ∈ R ∩ T := Finset.mem_inter.mpr ⟨hwR, hwT⟩
      rw [hRtrace] at hwInter
      have hwx : w = x := Finset.mem_singleton.mp hwInter
      exact hxw hwx.symm
    have hzR : z ∉ R := by
      intro hzR
      have hzInter : z ∈ R ∩ T := Finset.mem_inter.mpr ⟨hzR, hzT⟩
      rw [hRtrace] at hzInter
      have hzx : z = x := Finset.mem_singleton.mp hzInter
      exact hxz hzx.symm
    have hcardErase : (F.erase R).card = F.card - 1 :=
      Finset.card_erase_of_mem hRmem
    have hfreq_of_not_mem :
        ∀ y : α, y ∉ R → freq (F.erase R) y = freq F y := by
      intro y hyR
      unfold freq
      have hfilter :
          (F.erase R).filter (fun A : Finset α => y ∈ A) =
            F.filter (fun A : Finset α => y ∈ A) := by
        ext A
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hAR, hAF⟩, hyA⟩
          exact ⟨hAF, hyA⟩
        · rintro ⟨hAF, hyA⟩
          refine ⟨⟨?_, hAF⟩, hyA⟩
          intro hAR
          rw [hAR] at hyA
          exact hyR hyA
      rw [hfilter]
    have hfw := hfreq_of_not_mem w hwR
    have hfz := hfreq_of_not_mem z hzR
    have hexw := hexact w hwT
    have hexz := hexact z hzT
    unfold Abundant
    constructor
    · rw [hcardErase, hfw]
      omega
    · rw [hcardErase, hfz]
      omega
end D10
namespace D02
theorem cofinal_private_cover_contains_triple_frequency_sum (F M : Finset (Finset α)) (T : Finset α) (p : Finset α → α)
        (hc : UC F)
        (hT : T ∈ F)
        (hTcard : T.card = 3)
        (hMsub : M ⊆ F)
        (hM2 : 2 ≤ M.card)
        (hMcover : ∀ Q ∈ F, ∃ P ∈ M, P ⊆ Q)
        (hMunion : ∀ x : α, x ∈ F.biUnion id → ∃ P ∈ M, x ∈ P)
        (hpriv : ∀ P ∈ M, p P ∈ P ∧ ∀ Q ∈ M, Q ≠ P → p P ∉ Q)
        (hnw : ¬ Winner F) :
        T ∈ M ∧ F.card ≤ (∑ P ∈ M, freq F (p P)) ∧ 3 ≤ M.card := by
    have habs_none : ∀ x : α, ¬ Abundant F x := by
      intro x hx
      exact hnw ⟨x, hx⟩
    have hTmem : T ∈ M := by
      rcases hMcover T hT with ⟨P, hPM, hPT⟩
      by_cases hPTeq : P = T
      · rw [← hPTeq]
        exact hPM
      · have hPssub : P ⊂ T := by
          exact Finset.ssubset_iff_subset_ne.mpr ⟨hPT, hPTeq⟩
        have hPcardlt : P.card < T.card := Finset.card_lt_card hPssub
        have hPcardlt3 : P.card < 3 := by
          omega
        have hpPmem : p P ∈ P := (hpriv P hPM).1
        have hPpos : 0 < P.card := Finset.card_pos.mpr ⟨p P, hpPmem⟩
        have hPcases : P.card = 1 ∨ P.card = 2 := by
          omega
        have hPF : P ∈ F := hMsub hPM
        rcases hPcases with h1 | h2
        · rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
          have hxF : ({x} : Finset α) ∈ F := by
            rw [← hx]
            exact hPF
          exact False.elim ((habs_none x) (singleton_abundant F hc x hxF))
        · rcases Finset.card_eq_two.mp h2 with ⟨x, y, hxy, hxyP⟩
          have hpairF : ({x, y} : Finset α) ∈ F := by
            rw [← hxyP]
            exact hPF
          rcases pair_abundant F hc x y hxy hpairF with hx | hy
          · exact False.elim ((habs_none x) hx)
          · exact False.elim ((habs_none y) hy)
    have hcoverF : F ⊆ M.biUnion (fun P : Finset α => F.filter (fun Q => p P ∈ Q)) := by
      intro Q hQF
      rcases hMcover Q hQF with ⟨P, hPM, hPQ⟩
      have hpPmem : p P ∈ P := (hpriv P hPM).1
      have hpQ : p P ∈ Q := hPQ hpPmem
      rw [Finset.mem_biUnion]
      exact ⟨P, hPM, Finset.mem_filter.mpr ⟨hQF, hpQ⟩⟩
    have hbound : F.card ≤ ∑ P ∈ M, freq F (p P) := by
      calc
        F.card ≤ (M.biUnion (fun P : Finset α => F.filter (fun Q => p P ∈ Q))).card :=
          Finset.card_le_card hcoverF
        _ ≤ ∑ P ∈ M, (F.filter (fun Q => p P ∈ Q)).card :=
          Finset.card_biUnion_le
        _ = ∑ P ∈ M, freq F (p P) := by
          rfl
    have hM3 : 3 ≤ M.card := by
      by_contra hnot
      have hMlt : M.card < 3 := by
        omega
      have hMcard2 : M.card = 2 := by
        omega
      rcases Finset.card_eq_two.mp hMcard2 with ⟨P, Q, hPQ, hMeq⟩
      have hsum : F.card ≤ freq F (p P) + freq F (p Q) := by
        simpa [hMeq, hPQ] using hbound
      have hPineq : 2 * freq F (p P) < F.card := by
        have h := habs_none (p P)
        unfold Abundant at h
        omega
      have hQineq : 2 * freq F (p Q) < F.card := by
        have h := habs_none (p Q)
        unfold Abundant at h
        omega
      omega
    exact ⟨hTmem, hbound, hM3⟩
end D02
namespace D05
theorem maximal_complementary_collision_preserves_u_and_descends_to_erasure (F : Finset (Finset α)) (T A0 B : Finset α) (u x : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hxT : x ∈ T) (huT : u ∉ T) (hdom : ∀ C ∈ F, u ∈ C → x ∈ C) (hA0 : A0 ∈ F) (hA0trace : A0 ∩ T = T \ {x}) (hB : B ∈ F) (hBtrace : B ∩ T = {x}) (hmax : ∀ C ∈ F, C ∩ T = {x} → A0 ∪ C = A0 ∪ B → C ⊆ B) : u ∉ A0 ∧ (∀ C ∈ F, C ∩ T = {x} → A0 ∪ C = A0 ∪ B → (u ∈ C ↔ u ∈ B)) ∧ (u ∈ B → B.erase u ∈ F → A0 ∪ B.erase u ∈ F ∧ (∀ C ∈ F, C ∩ T = {x} → A0 ∪ C = A0 ∪ B → C.erase u ∈ F → A0 ∪ C.erase u = A0 ∪ B.erase u) ∧ (∀ D ∈ F, u ∈ D → D.erase u ∈ F → D ∩ T = {x} → A0 ∪ D.erase u = A0 ∪ B.erase u → D.erase u ⊆ B.erase u)) := by
    have hx_not_A0 : x ∉ A0 := by
      intro hxA
      have hxInter : x ∈ A0 ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
      rw [hA0trace] at hxInter
      exact (Finset.mem_sdiff.mp hxInter).2 (by simp)
    have hu_not_A0 : u ∉ A0 := by
      intro huA
      exact hx_not_A0 (hdom A0 hA0 huA)
    have hmem_equiv : ∀ C ∈ F, C ∩ T = {x} → A0 ∪ C = A0 ∪ B → (u ∈ C ↔ u ∈ B) := by
      intro C hC hCtrace hCunion
      constructor
      · intro huC
        have huUC : u ∈ A0 ∪ C := Finset.mem_union.mpr (Or.inr huC)
        have huUB : u ∈ A0 ∪ B := by
          rw [← hCunion]
          exact huUC
        rcases Finset.mem_union.mp huUB with huA | huB
        · exact False.elim (hu_not_A0 huA)
        · exact huB
      · intro huB
        have huUB : u ∈ A0 ∪ B := Finset.mem_union.mpr (Or.inr huB)
        have huUC : u ∈ A0 ∪ C := by
          rw [hCunion]
          exact huUB
        rcases Finset.mem_union.mp huUC with huA | huC
        · exact False.elim (hu_not_A0 huA)
        · exact huC
    have hEraseUnion : ∀ S : Finset α, (A0 ∪ S).erase u = A0 ∪ S.erase u := by
      intro S
      ext y
      constructor
      · intro hy
        have hy' := Finset.mem_erase.mp hy
        rcases Finset.mem_union.mp hy'.2 with hyA | hyS
        · exact Finset.mem_union.mpr (Or.inl hyA)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hy'.1, hyS⟩))
      · intro hy
        rcases Finset.mem_union.mp hy with hyA | hySdel
        · have hyne : y ≠ u := by
            intro hyu
            subst y
            exact hu_not_A0 hyA
          exact Finset.mem_erase.mpr ⟨hyne, Finset.mem_union.mpr (Or.inl hyA)⟩
        · have hyS := Finset.mem_erase.mp hySdel
          exact Finset.mem_erase.mpr ⟨hyS.1, Finset.mem_union.mpr (Or.inr hyS.2)⟩
    refine ⟨hu_not_A0, hmem_equiv, ?_⟩
    intro huB hBdel
    have hA0Bdel : A0 ∪ B.erase u ∈ F := hc A0 hA0 (B.erase u) hBdel
    refine ⟨hA0Bdel, ?_, ?_⟩
    · intro C hC hCtrace hCunion hCdel
      calc
        A0 ∪ C.erase u = (A0 ∪ C).erase u := (hEraseUnion C).symm
        _ = (A0 ∪ B).erase u := by rw [hCunion]
        _ = A0 ∪ B.erase u := hEraseUnion B
    · intro D hD huD hDdel hDtrace hDunionDel
      have hDunionB : A0 ∪ D = A0 ∪ B := by
        ext y
        constructor
        · intro hy
          rcases Finset.mem_union.mp hy with hyA | hyD
          · exact Finset.mem_union.mpr (Or.inl hyA)
          · by_cases hyu : y = u
            · subst y
              exact Finset.mem_union.mpr (Or.inr huB)
            · have hyDdel : y ∈ D.erase u := Finset.mem_erase.mpr ⟨hyu, hyD⟩
              have hyUnionDdel : y ∈ A0 ∪ D.erase u := Finset.mem_union.mpr (Or.inr hyDdel)
              have hyUnionBdel : y ∈ A0 ∪ B.erase u := by
                rw [← hDunionDel]
                exact hyUnionDdel
              rcases Finset.mem_union.mp hyUnionBdel with hyA2 | hyBdel
              · exact Finset.mem_union.mpr (Or.inl hyA2)
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mp hyBdel).2)
        · intro hy
          rcases Finset.mem_union.mp hy with hyA | hyB
          · exact Finset.mem_union.mpr (Or.inl hyA)
          · by_cases hyu : y = u
            · subst y
              exact Finset.mem_union.mpr (Or.inr huD)
            · have hyBdel : y ∈ B.erase u := Finset.mem_erase.mpr ⟨hyu, hyB⟩
              have hyUnionBdel : y ∈ A0 ∪ B.erase u := Finset.mem_union.mpr (Or.inr hyBdel)
              have hyUnionDdel : y ∈ A0 ∪ D.erase u := by
                rw [hDunionDel]
                exact hyUnionBdel
              rcases Finset.mem_union.mp hyUnionDdel with hyA2 | hyDdel
              · exact Finset.mem_union.mpr (Or.inl hyA2)
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mp hyDdel).2)
      have hDsubB : D ⊆ B := hmax D hD hDtrace hDunionB
      intro y hy
      have hyDdel := Finset.mem_erase.mp hy
      exact Finset.mem_erase.mpr ⟨hyDdel.1, hDsubB hyDdel.2⟩
end D05
namespace D09
theorem pair_absorber_strict_split_or_private_point (F : Finset (Finset α)) (T P : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hP : P ∈ F) (hPtrace : P ∩ T = {a, b}) (hPmax : ∀ Q ∈ F, Q ∩ T ⊆ {a, b} → Q ⊆ P) : (∃ A ∈ F, ∃ B ∈ F, A ⊂ P ∧ B ⊂ P ∧ A ∪ B = P ∧ (A ∩ T) ∪ (B ∩ T) = {a, b}) ∨ ∃ p ∈ P, ∀ Q ∈ F, Q ∩ T ⊆ {a, b} → (p ∈ Q ↔ Q = P) := by
    let C : Finset (Finset α) := F.filter (fun Q : Finset α => Q ∩ T ⊆ ({a, b} : Finset α))
    have memC_iff : ∀ Q : Finset α, Q ∈ C ↔ Q ∈ F ∧ Q ∩ T ⊆ ({a, b} : Finset α) := by
      intro Q
      simp [C]
    have hCunion : ∀ A ∈ C, ∀ B ∈ C, A ∪ B ∈ C := by
      intro A hA B hB
      rcases (memC_iff A).mp hA with ⟨hAF, hAtr⟩
      rcases (memC_iff B).mp hB with ⟨hBF, hBtr⟩
      refine (memC_iff (A ∪ B)).mpr ⟨hc A hAF B hBF, ?_⟩
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxAB, hxT⟩
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact hAtr (Finset.mem_inter.mpr ⟨hxA, hxT⟩)
      · exact hBtr (Finset.mem_inter.mpr ⟨hxB, hxT⟩)
    have hPtr_sub : P ∩ T ⊆ ({a, b} : Finset α) := by
      intro x hx
      rw [hPtrace] at hx
      exact hx
    have hPC : P ∈ C := (memC_iff P).mpr ⟨hP, hPtr_sub⟩
    have hCsubP : ∀ Q ∈ C, Q ⊆ P := by
      intro Q hQ
      rcases (memC_iff Q).mp hQ with ⟨hQF, hQtr⟩
      exact hPmax Q hQF hQtr
    have haP : a ∈ P := by
      have h : a ∈ P ∩ T := by
        rw [hPtrace]
        simp
      exact (Finset.mem_inter.mp h).1
    let S : Finset (Finset α) := C.erase P
    have memS : ∀ Q : Finset α, Q ∈ S ↔ Q ∈ C ∧ Q ≠ P := by
      intro Q
      change Q ∈ C.erase P ↔ Q ∈ C ∧ Q ≠ P
      constructor
      · intro hQ
        exact ⟨(Finset.mem_erase.mp hQ).2, (Finset.mem_erase.mp hQ).1⟩
      · intro hQ
        exact Finset.mem_erase.mpr ⟨hQ.2, hQ.1⟩
    by_cases hS0 : S = ∅
    · refine Or.inr ⟨a, haP, ?_⟩
      intro Q hQF hQtr
      constructor
      · intro _haQ
        by_contra hQne
        have hQC : Q ∈ C := (memC_iff Q).mpr ⟨hQF, hQtr⟩
        have hQS : Q ∈ S := (memS Q).mpr ⟨hQC, hQne⟩
        have hfalse : False := by
          rw [hS0] at hQS
          simpa using hQS
        exact False.elim hfalse
      · intro hQP
        rw [hQP]
        exact haP
    · have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS0
      rcases hSne with ⟨q0, hq0S⟩
      have hq0C : q0 ∈ C := ((memS q0).mp hq0S).1
      have hq0ne : q0 ≠ P := ((memS q0).mp hq0S).2
      have hq0sub : q0 ⊆ P := hCsubP q0 hq0C
      have hq0ss : q0 ⊂ P := (Finset.ssubset_iff_subset_ne).mpr ⟨hq0sub, hq0ne⟩
      have hmain : ∀ R : Finset (Finset α),
          (∀ Q ∈ R, Q ∈ S) →
          (∃ A ∈ C, ∃ B ∈ C, A ⊂ P ∧ B ⊂ P ∧ A ∪ B = P) ∨
          (∃ U ∈ C, U ⊂ P ∧ q0 ⊆ U ∧ ∀ Q ∈ R, Q ⊆ U) := by
        intro R
        induction R using Finset.induction_on with
        | empty =>
            intro hR
            refine Or.inr ⟨q0, hq0C, hq0ss, ?_, ?_⟩
            · intro x hx
              exact hx
            · intro Q hQ
              have hfalse : False := by
                simpa using hQ
              exact False.elim hfalse
        | insert Q R hQnot hIH =>
            intro hRsub
            have hQS : Q ∈ S := hRsub Q (by
              rw [Finset.mem_insert]
              exact Or.inl rfl)
            have hRsub' : ∀ X ∈ R, X ∈ S := by
              intro X hX
              apply hRsub X
              rw [Finset.mem_insert]
              exact Or.inr hX
            rcases hIH hRsub' with hsplit | ⟨U, hUC, hUss, hq0U, hRU⟩
            · exact Or.inl hsplit
            · have hQC : Q ∈ C := ((memS Q).mp hQS).1
              have hQne : Q ≠ P := ((memS Q).mp hQS).2
              have hQsub : Q ⊆ P := hCsubP Q hQC
              have hQss : Q ⊂ P := (Finset.ssubset_iff_subset_ne).mpr ⟨hQsub, hQne⟩
              have hUQ_C : U ∪ Q ∈ C := hCunion U hUC Q hQC
              have hUQsubP : U ∪ Q ⊆ P := hCsubP (U ∪ Q) hUQ_C
              by_cases hUQeq : U ∪ Q = P
              · exact Or.inl ⟨U, hUC, Q, hQC, hUss, hQss, hUQeq⟩
              · refine Or.inr ⟨U ∪ Q, hUQ_C, ?_, ?_, ?_⟩
                · exact (Finset.ssubset_iff_subset_ne).mpr ⟨hUQsubP, hUQeq⟩
                · intro x hx
                  exact Finset.mem_union.mpr (Or.inl (hq0U hx))
                · intro X hX
                  rw [Finset.mem_insert] at hX
                  rcases hX with hXQ | hXR
                  · rw [hXQ]
                    intro x hx
                    exact Finset.mem_union.mpr (Or.inr hx)
                  · intro x hx
                    exact Finset.mem_union.mpr (Or.inl (hRU X hXR hx))
      have hRsub : ∀ Q ∈ S.erase q0, Q ∈ S := by
        intro Q hQ
        exact (Finset.mem_erase.mp hQ).2
      rcases hmain (S.erase q0) hRsub with hsplit | ⟨U, hUC, hUss, hq0U, hRU⟩
      · rcases hsplit with ⟨A, hAC, B, hBC, hAss, hBss, hAB⟩
        have hAF : A ∈ F := ((memC_iff A).mp hAC).1
        have hBF : B ∈ F := ((memC_iff B).mp hBC).1
        have htr : (A ∩ T) ∪ (B ∩ T) = ({a, b} : Finset α) := by
          have hun : (A ∩ T) ∪ (B ∩ T) = (A ∪ B) ∩ T := by
            ext x
            simp only [Finset.mem_union, Finset.mem_inter]
            constructor
            · rintro (⟨hxA, hxT⟩ | ⟨hxB, hxT⟩)
              · exact ⟨Or.inl hxA, hxT⟩
              · exact ⟨Or.inr hxB, hxT⟩
            · rintro ⟨hxAB, hxT⟩
              rcases hxAB with hxA | hxB
              · exact Or.inl ⟨hxA, hxT⟩
              · exact Or.inr ⟨hxB, hxT⟩
          calc
            (A ∩ T) ∪ (B ∩ T) = (A ∪ B) ∩ T := hun
            _ = P ∩ T := by rw [hAB]
            _ = ({a, b} : Finset α) := hPtrace
        exact Or.inl ⟨A, hAF, B, hBF, hAss, hBss, hAB, htr⟩
      · have hcover : ∀ Q ∈ S, Q ⊆ U := by
          intro Q hQS
          by_cases hQq0 : Q = q0
          · rw [hQq0]
            exact hq0U
          · have hQerase : Q ∈ S.erase q0 := Finset.mem_erase.mpr ⟨hQq0, hQS⟩
            exact hRU Q hQerase
        let B : Finset α := S.biUnion id
        have hBU : B ⊆ U := by
          intro x hx
          change x ∈ S.biUnion id at hx
          rw [Finset.mem_biUnion] at hx
          rcases hx with ⟨Q, hQS, hxQ⟩
          exact hcover Q hQS hxQ
        have hUsubP : U ⊆ P := (Finset.ssubset_iff_subset_ne.mp hUss).1
        have hUneq : U ≠ P := (Finset.ssubset_iff_subset_ne.mp hUss).2
        have hBsubP : B ⊆ P := by
          intro x hx
          exact hUsubP (hBU hx)
        have hBne : B ≠ P := by
          intro hBP
          have hPsubU : P ⊆ U := by
            intro x hxP
            have hxBU : x ∈ B := by
              rw [hBP]
              exact hxP
            exact hBU hxBU
          have hUP : U = P := Finset.ext (fun x => ⟨fun hx => hUsubP hx, fun hx => hPsubU hx⟩)
          exact hUneq hUP
        have hBss : B ⊂ P := (Finset.ssubset_iff_subset_ne).mpr ⟨hBsubP, hBne⟩
        rcases (Finset.ssubset_iff.mp hBss) with ⟨p, hpB, hinsert⟩
        have hpP : p ∈ P := hinsert (by
          rw [Finset.mem_insert]
          exact Or.inl rfl)
        refine Or.inr ⟨p, hpP, ?_⟩
        intro Q hQF hQtr
        constructor
        · intro hpQ
          by_contra hQne
          have hQC : Q ∈ C := (memC_iff Q).mpr ⟨hQF, hQtr⟩
          have hQS : Q ∈ S := (memS Q).mpr ⟨hQC, hQne⟩
          have hpB' : p ∈ B := by
            change p ∈ S.biUnion id
            rw [Finset.mem_biUnion]
            exact ⟨Q, hQS, hpQ⟩
          exact hpB hpB'
        · intro hQP
          rw [hQP]
          exact hpP
end D09
namespace D08
theorem third_singleton_over_pair_absorber_forces_pair_trace_extensions (F : Finset (Finset α)) (T M N P C : Finset α) (a b c : α)
      (hc : UC F)
      (hTcard : T.card = 3)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hM : M ∈ F) (hMtr : M ∩ T = {a})
      (hN : N ∈ F) (hNtr : N ∩ T = {b})
      (hPtr : P ∩ T = {a, b})
      (hPabs : ∀ A ∈ F, A ∩ T ⊆ {a, b} → A ⊆ P)
      (hC : C ∈ F) (hCtr : C ∩ T = {c})
      (hCsame : C \ T = P \ T) :
      (C ∪ M) ∈ F ∧
      (C ∪ M) \ T = P \ T ∧
      (C ∪ M) ∩ T = {a, c} ∧
      (C ∪ N) ∈ F ∧
      (C ∪ N) \ T = P \ T ∧
      (C ∪ N) ∩ T = {b, c} ∧
      (C ∪ M) ⊂ (P ∪ T) ∧
      (C ∪ N) ⊂ (P ∪ T) ∧
      (C ∪ M) ∪ (C ∪ N) = P ∪ T := by
    have haMT : a ∈ M ∩ T := by
      rw [hMtr]
      exact Finset.mem_singleton.mpr rfl
    have haM : a ∈ M := (Finset.mem_inter.mp haMT).1
    have haT : a ∈ T := (Finset.mem_inter.mp haMT).2
    have hbNT : b ∈ N ∩ T := by
      rw [hNtr]
      exact Finset.mem_singleton.mpr rfl
    have hbN : b ∈ N := (Finset.mem_inter.mp hbNT).1
    have hbT : b ∈ T := (Finset.mem_inter.mp hbNT).2
    have hcCT : c ∈ C ∩ T := by
      rw [hCtr]
      exact Finset.mem_singleton.mpr rfl
    have hcC : c ∈ C := (Finset.mem_inter.mp hcCT).1
    have hcT : c ∈ T := (Finset.mem_inter.mp hcCT).2
    have haPT : a ∈ P ∩ T := by
      rw [hPtr]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    have haP : a ∈ P := (Finset.mem_inter.mp haPT).1
    have hbPT : b ∈ P ∩ T := by
      rw [hPtr]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    have hbP : b ∈ P := (Finset.mem_inter.mp hbPT).1
    have hMsubP : M ⊆ P := by
      apply hPabs M hM
      rw [hMtr]
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    have hNsubP : N ⊆ P := by
      apply hPabs N hN
      rw [hNtr]
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    have hCMF : C ∪ M ∈ F := hc C hC M hM
    have hCNF : C ∪ N ∈ F := hc C hC N hN
    have hCsubPT : C ⊆ P ∪ T := by
      intro x hxC
      by_cases hxT : x ∈ T
      · exact Finset.mem_union.mpr (Or.inr hxT)
      · have hxCT : x ∈ C \ T := Finset.mem_sdiff.mpr ⟨hxC, hxT⟩
        rw [hCsame] at hxCT
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hxCT).1)
    have hMsubPT : M ⊆ P ∪ T := Finset.Subset.trans hMsubP Finset.subset_union_left
    have hNsubPT : N ⊆ P ∪ T := Finset.Subset.trans hNsubP Finset.subset_union_left
    have hCMdiff : (C ∪ M) \ T = P \ T := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxCM, hxT⟩
        rcases Finset.mem_union.mp hxCM with hxC | hxM
        · have hxCdiff : x ∈ C \ T := Finset.mem_sdiff.mpr ⟨hxC, hxT⟩
          rw [hCsame] at hxCdiff
          exact hxCdiff
        · exact Finset.mem_sdiff.mpr ⟨hMsubP hxM, hxT⟩
      · intro hx
        have hxCdiff : x ∈ C \ T := by
          rw [hCsame]
          exact hx
        rcases Finset.mem_sdiff.mp hxCdiff with ⟨hxC, hxT⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hxC), hxT⟩
    have hCNdiff : (C ∪ N) \ T = P \ T := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxCN, hxT⟩
        rcases Finset.mem_union.mp hxCN with hxC | hxN
        · have hxCdiff : x ∈ C \ T := Finset.mem_sdiff.mpr ⟨hxC, hxT⟩
          rw [hCsame] at hxCdiff
          exact hxCdiff
        · exact Finset.mem_sdiff.mpr ⟨hNsubP hxN, hxT⟩
      · intro hx
        have hxCdiff : x ∈ C \ T := by
          rw [hCsame]
          exact hx
        rcases Finset.mem_sdiff.mp hxCdiff with ⟨hxC, hxT⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hxC), hxT⟩
    have hCMinter : (C ∪ M) ∩ T = {a, c} := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxCM, hxT⟩
        rcases Finset.mem_union.mp hxCM with hxC | hxM
        · have hxCT : x ∈ C ∩ T := Finset.mem_inter.mpr ⟨hxC, hxT⟩
          rw [hCtr, Finset.mem_singleton] at hxCT
          rw [hxCT]
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
        · have hxMT : x ∈ M ∩ T := Finset.mem_inter.mpr ⟨hxM, hxT⟩
          rw [hMtr, Finset.mem_singleton] at hxMT
          rw [hxMT]
          exact Finset.mem_insert.mpr (Or.inl rfl)
      · intro hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxc
        · rw [hxa]
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr haM), haT⟩
        · rw [hxc]
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hcC), hcT⟩
    have hCNinter : (C ∪ N) ∩ T = {b, c} := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxCN, hxT⟩
        rcases Finset.mem_union.mp hxCN with hxC | hxN
        · have hxCT : x ∈ C ∩ T := Finset.mem_inter.mpr ⟨hxC, hxT⟩
          rw [hCtr, Finset.mem_singleton] at hxCT
          rw [hxCT]
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
        · have hxNT : x ∈ N ∩ T := Finset.mem_inter.mpr ⟨hxN, hxT⟩
          rw [hNtr, Finset.mem_singleton] at hxNT
          rw [hxNT]
          exact Finset.mem_insert.mpr (Or.inl rfl)
      · intro hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxb | hxc
        · rw [hxb]
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hbN), hbT⟩
        · rw [hxc]
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hcC), hcT⟩
    have habc_sub_T : ({a, b, c} : Finset α) ⊆ T := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxa | hxb | hxc
      · rw [hxa]
        exact haT
      · rw [hxb]
        exact hbT
      · rw [hxc]
        exact hcT
    have habc_card : ({a, b, c} : Finset α).card = 3 := by
      exact Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    have hcardle : T.card ≤ ({a, b, c} : Finset α).card := by
      omega
    have hT_eq : T = {a, b, c} := by
      have hEq := Finset.eq_of_subset_of_card_le habc_sub_T hcardle
      cases hEq <;> rfl
    have hb_not_CM : b ∉ C ∪ M := by
      intro hb
      rcases Finset.mem_union.mp hb with hbC | hbM
      · have hbCT : b ∈ C ∩ T := Finset.mem_inter.mpr ⟨hbC, hbT⟩
        rw [hCtr, Finset.mem_singleton] at hbCT
        exact hbc hbCT
      · have hbMT : b ∈ M ∩ T := Finset.mem_inter.mpr ⟨hbM, hbT⟩
        rw [hMtr, Finset.mem_singleton] at hbMT
        exact hab hbMT.symm
    have ha_not_CN : a ∉ C ∪ N := by
      intro ha
      rcases Finset.mem_union.mp ha with haC | haN
      · have haCT : a ∈ C ∩ T := Finset.mem_inter.mpr ⟨haC, haT⟩
        rw [hCtr, Finset.mem_singleton] at haCT
        exact hac haCT
      · have haNT : a ∈ N ∩ T := Finset.mem_inter.mpr ⟨haN, haT⟩
        rw [hNtr, Finset.mem_singleton] at haNT
        exact hab haNT
    have hCMsubset : C ∪ M ⊆ P ∪ T := Finset.union_subset hCsubPT hMsubPT
    have hCNsubset : C ∪ N ⊆ P ∪ T := Finset.union_subset hCsubPT hNsubPT
    have hCMne : C ∪ M ≠ P ∪ T := by
      intro heq
      have hb_left : b ∈ C ∪ M := by
        rw [heq]
        exact Finset.mem_union.mpr (Or.inl hbP)
      exact hb_not_CM hb_left
    have hCNne : C ∪ N ≠ P ∪ T := by
      intro heq
      have ha_left : a ∈ C ∪ N := by
        rw [heq]
        exact Finset.mem_union.mpr (Or.inl haP)
      exact ha_not_CN ha_left
    have hCMproper : C ∪ M ⊂ P ∪ T := Finset.ssubset_iff_subset_ne.mpr ⟨hCMsubset, hCMne⟩
    have hCNproper : C ∪ N ⊂ P ∪ T := Finset.ssubset_iff_subset_ne.mpr ⟨hCNsubset, hCNne⟩
    have hUnionEq : (C ∪ M) ∪ (C ∪ N) = P ∪ T := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxCM | hxCN
        · rcases Finset.mem_union.mp hxCM with hxC | hxM
          · exact hCsubPT hxC
          · exact hMsubPT hxM
        · rcases Finset.mem_union.mp hxCN with hxC | hxN
          · exact hCsubPT hxC
          · exact hNsubPT hxN
      · intro hx
        rcases Finset.mem_union.mp hx with hxP | hxT
        · by_cases hxTin : x ∈ T
          · have hxPT : x ∈ P ∩ T := Finset.mem_inter.mpr ⟨hxP, hxTin⟩
            rw [hPtr] at hxPT
            rw [Finset.mem_insert, Finset.mem_singleton] at hxPT
            rcases hxPT with hxa | hxb
            · rw [hxa]
              have haCM : a ∈ C ∪ M := Finset.mem_union.mpr (Or.inr haM)
              exact Finset.mem_union.mpr (Or.inl haCM)
            · rw [hxb]
              have hbCN : b ∈ C ∪ N := Finset.mem_union.mpr (Or.inr hbN)
              exact Finset.mem_union.mpr (Or.inr hbCN)
          · have hxPdiff : x ∈ P \ T := Finset.mem_sdiff.mpr ⟨hxP, hxTin⟩
            have hxCdiff : x ∈ C \ T := by
              rw [hCsame]
              exact hxPdiff
            have hxC : x ∈ C := (Finset.mem_sdiff.mp hxCdiff).1
            have hxCM : x ∈ C ∪ M := Finset.mem_union.mpr (Or.inl hxC)
            exact Finset.mem_union.mpr (Or.inl hxCM)
        · rw [hT_eq] at hxT
          rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with hxa | hxb | hxc
          · rw [hxa]
            have haCM : a ∈ C ∪ M := Finset.mem_union.mpr (Or.inr haM)
            exact Finset.mem_union.mpr (Or.inl haCM)
          · rw [hxb]
            have hbCN : b ∈ C ∪ N := Finset.mem_union.mpr (Or.inr hbN)
            exact Finset.mem_union.mpr (Or.inr hbCN)
          · rw [hxc]
            have hcCM : c ∈ C ∪ M := Finset.mem_union.mpr (Or.inl hcC)
            exact Finset.mem_union.mpr (Or.inl hcCM)
    exact ⟨hCMF, hCMdiff, hCMinter, hCNF, hCNdiff, hCNinter, hCMproper, hCNproper, hUnionEq⟩
end D08
namespace D10
theorem nonerasable_singleton_generator_is_not_u_erasable (F : Finset (Finset α)) (T M A R : Finset α) (u x w z : α) (hc : UC F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hM : M ∈ F) (huM : u ∈ M) (hMdel : M.erase u ∈ F) (hTM : T ⊆ M) (hR : R ∈ F) (huR : u ∈ R) (hRtrace : R ∩ T = {x}) (hAtrace : A ∩ T = {x}) (hAsubQ : A ⊆ M.erase w) (hAdel : A.erase u ∉ F) (hRsubA : R ⊆ A) (hcount : (F.filter (fun C : Finset α => x ∈ C ∧ u ∈ C ∧ C.erase u ∈ F ∧ w ∈ C)).card = 1) : R.erase u ∉ F := by
    intro hRdel
    have hxT : x ∈ T := by
      rw [hTset]
      simp
    have hwT : w ∈ T := by
      rw [hTset]
      simp
    have hxR : x ∈ R := by
      have hxInter : x ∈ R ∩ T := by
        rw [hRtrace]
        simp
      exact (Finset.mem_inter.mp hxInter).1
    have hRT : R ∪ T ∈ F := hc R hR T hTmem
    have hRdelT : R.erase u ∪ T ∈ F := hc (R.erase u) hRdel T hTmem
    have heraseRT : (R ∪ T).erase u = R.erase u ∪ T := by
      ext a
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, hmem⟩
        rcases hmem with hR | hT
        · exact Or.inl ⟨hne, hR⟩
        · exact Or.inr hT
      · rintro (⟨hne, hR⟩ | hT)
        · exact ⟨hne, Or.inl hR⟩
        · exact ⟨fun hua => huT (hua ▸ hT), Or.inr hT⟩
    have hdelRT : (R ∪ T).erase u ∈ F := by
      rw [heraseRT]
      exact hRdelT
    have hRTfilt :
        R ∪ T ∈ F.filter (fun C : Finset α => x ∈ C ∧ u ∈ C ∧ C.erase u ∈ F ∧ w ∈ C) := by
      rw [Finset.mem_filter]
      exact ⟨hRT, Finset.mem_union.mpr (Or.inl hxR),
        Finset.mem_union.mpr (Or.inl huR), hdelRT,
        Finset.mem_union.mpr (Or.inr hwT)⟩
    have hxM : x ∈ M := hTM hxT
    have hwM : w ∈ M := hTM hwT
    have hMfilt :
        M ∈ F.filter (fun C : Finset α => x ∈ C ∧ u ∈ C ∧ C.erase u ∈ F ∧ w ∈ C) := by
      rw [Finset.mem_filter]
      exact ⟨hM, hxM, huM, hMdel, hwM⟩
    obtain ⟨C0, hC0⟩ := Finset.card_eq_one.mp hcount
    have hRT_eq : R ∪ T = C0 := by
      have hmem : R ∪ T ∈ ({C0} : Finset (Finset α)) := by
        rw [← hC0]
        exact hRTfilt
      exact Finset.mem_singleton.mp hmem
    have hM_eq : M = C0 := by
      have hmem : M ∈ ({C0} : Finset (Finset α)) := by
        rw [← hC0]
        exact hMfilt
      exact Finset.mem_singleton.mp hmem
    have hRTM : R ∪ T = M := hRT_eq.trans hM_eq.symm
    have hAsubR : A ⊆ R := by
      intro a haA
      have haQ : a ∈ M.erase w := hAsubQ haA
      have haM : a ∈ M := (Finset.mem_erase.mp haQ).2
      have haRT : a ∈ R ∪ T := by
        rw [hRTM]
        exact haM
      rcases Finset.mem_union.mp haRT with haR | haT
      · exact haR
      · have haInter : a ∈ A ∩ T := Finset.mem_inter.mpr ⟨haA, haT⟩
        rw [hAtrace] at haInter
        have hax : a = x := Finset.mem_singleton.mp haInter
        rw [hax]
        exact hxR
    have hAR : A = R := Finset.Subset.antisymm hAsubR hRsubA
    rw [hAR] at hAdel
    exact hAdel hRdel
end D10
namespace D06
theorem first_branch_maximal_c_avoider_unit_extension (F : Finset (Finset α)) (T C D Mc : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hTcard : T.card = 3) (hC : C ∈ F) (hD : D ∈ F) (hsub : C ⊂ D) (hdiff : D \ C = {c}) (hTsubD : T ⊂ D) (hCtrace : C ∩ T = {a, b}) (hMc : Mc ∈ F) (hcMc : c ∉ Mc) (hmaxc : ∀ A ∈ F, c ∉ A → A ⊆ Mc) : C ⊆ Mc ∧ Mc ∩ T = {a, b} ∧ Mc ∪ {c} ∈ F ∧ T ⊂ Mc ∪ {c} ∧ (Mc ∪ {c}) \ Mc = {c} := by
    have hcDiff : c ∈ D \ C := by
      rw [hdiff]
      exact Finset.mem_singleton.mpr rfl
    have hcD : c ∈ D := (Finset.mem_sdiff.mp hcDiff).1
    have hcC : c ∉ C := (Finset.mem_sdiff.mp hcDiff).2
    have hCsubMc : C ⊆ Mc := hmaxc C hC hcC
    have hDsubCcupc : D ⊆ C ∪ {c} := by
      intro x hxD
      by_cases hxC : x ∈ C
      · exact Finset.mem_union.mpr (Or.inl hxC)
      · have hxDiff : x ∈ D \ C := Finset.mem_sdiff.mpr ⟨hxD, hxC⟩
        rw [hdiff] at hxDiff
        exact Finset.mem_union.mpr (Or.inr hxDiff)
    have hUnionEq : Mc ∪ D = Mc ∪ {c} := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxMc | hxD
        · exact Finset.mem_union.mpr (Or.inl hxMc)
        · rcases Finset.mem_union.mp (hDsubCcupc hxD) with hxC | hxc
          · exact Finset.mem_union.mpr (Or.inl (hCsubMc hxC))
          · exact Finset.mem_union.mpr (Or.inr hxc)
      · intro hx
        rcases Finset.mem_union.mp hx with hxMc | hxc
        · exact Finset.mem_union.mpr (Or.inl hxMc)
        · have hxcEq : x = c := Finset.mem_singleton.mp hxc
          rw [hxcEq]
          exact Finset.mem_union.mpr (Or.inr hcD)
    have hMcDF : Mc ∪ D ∈ F := hc Mc hMc D hD
    have hMcUcF : Mc ∪ {c} ∈ F := by
      rw [← hUnionEq]
      exact hMcDF
    have haCt : a ∈ C ∩ T := by
      rw [hCtrace]
      simp
    have hbCt : b ∈ C ∩ T := by
      rw [hCtrace]
      simp
    have haC : a ∈ C := (Finset.mem_inter.mp haCt).1
    have haT : a ∈ T := (Finset.mem_inter.mp haCt).2
    have hbC : b ∈ C := (Finset.mem_inter.mp hbCt).1
    have hbT : b ∈ T := (Finset.mem_inter.mp hbCt).2
    have haMc : a ∈ Mc := hCsubMc haC
    have hbMc : b ∈ Mc := hCsubMc hbC
    have hInter : Mc ∩ T = {a, b} := by
      apply Finset.Subset.antisymm
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxMc, hxT⟩
        rw [hTset] at hxT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxT ⊢
        rcases hxT with rfl | hxT
        · exact Or.inl rfl
        · rcases hxT with rfl | rfl
          · exact Or.inr rfl
          · exact (hcMc hxMc).elim
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨haMc, haT⟩
        · exact Finset.mem_inter.mpr ⟨hbMc, hbT⟩
    have hTsubU : T ⊆ Mc ∪ {c} := by
      intro x hx
      rw [hTset] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_union.mpr (Or.inl haMc)
      · rcases hx with rfl | rfl
        · exact Finset.mem_union.mpr (Or.inl hbMc)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    have hCcupSub : C ∪ {c} ⊆ Mc ∪ {c} := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxC | hxc
      · exact Finset.mem_union.mpr (Or.inl (hCsubMc hxC))
      · exact Finset.mem_union.mpr (Or.inr hxc)
    have hDsubU : D ⊆ Mc ∪ {c} := fun x hx => hCcupSub (hDsubCcupc hx)
    have hTsubDpart : T ⊆ D := (Finset.ssubset_iff_subset_ne.mp hTsubD).1
    have hTneD : T ≠ D := (Finset.ssubset_iff_subset_ne.mp hTsubD).2
    have hTneU : T ≠ Mc ∪ {c} := by
      intro hTU
      have hDsubT : D ⊆ T := by
        intro x hxD
        have hxU : x ∈ Mc ∪ {c} := hDsubU hxD
        rw [← hTU] at hxU
        exact hxU
      have hDT : D = T := Finset.Subset.antisymm hDsubT hTsubDpart
      exact hTneD hDT.symm
    have hTstrictU : T ⊂ Mc ∪ {c} :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hTsubU, hTneU⟩
    have hDiff : (Mc ∪ {c}) \ Mc = {c} := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxUnion, hxNotMc⟩
        rcases Finset.mem_union.mp hxUnion with hxMc | hxc
        · exact (hxNotMc hxMc).elim
        · exact hxc
      · intro hxc
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · exact Finset.mem_union.mpr (Or.inr hxc)
        · intro hxMc
          have hxcEq : x = c := Finset.mem_singleton.mp hxc
          exact hcMc (hxcEq ▸ hxMc)
    exact ⟨hCsubMc, hInter, hMcUcF, hTstrictU, hDiff⟩
end D06
namespace D03
theorem private_pair_point_singleton_union_dichotomy (F : Finset (Finset α)) (T M N P : Finset α) (a b p : α) (hc : UC F) (hM : M ∈ F) (hN : N ∈ F) (hP : P ∈ F) (hab : a ≠ b) (hMtr : M ∩ T = {a}) (hNtr : N ∩ T = {b}) (hPtr : P ∩ T = {a, b}) (hMmax : ∀ A ∈ F, A ∩ T = {a} → A ⊆ M) (hNmax : ∀ A ∈ F, A ∩ T = {b} → A ⊆ N) (hpP : p ∈ P) (hpriv : ∀ Q ∈ F, Q ∩ T = {a, b} → p ∈ Q → Q = P) : (p ∈ M ∪ N ∧ P = M ∪ N) ∨ (p ∉ M ∪ N ∧ ∀ A ∈ F, p ∈ A → A ∩ T ⊆ {a, b} → A = P) := by
    have hInterUnion : ∀ X Y : Finset α, (X ∪ Y) ∩ T = (X ∩ T) ∪ (Y ∩ T) := by
      intro X Y
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxXY, hxT⟩
        rcases Finset.mem_union.mp hxXY with hxX | hxY
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxX, hxT⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxY, hxT⟩))
      · intro hx
        rcases Finset.mem_union.mp hx with hxX | hxY
        · rcases Finset.mem_inter.mp hxX with ⟨hxX', hxT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hxX'), hxT⟩
        · rcases Finset.mem_inter.mp hxY with ⟨hxY', hxT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hxY'), hxT⟩
    by_cases hpMN : p ∈ M ∪ N
    · left
      have hMN : M ∪ N ∈ F := hc M hM N hN
      have htrMN : (M ∪ N) ∩ T = {a, b} := by
        calc
          (M ∪ N) ∩ T = (M ∩ T) ∪ (N ∩ T) := hInterUnion M N
          _ = {a} ∪ {b} := by rw [hMtr, hNtr]
          _ = {a, b} := by rw [Finset.singleton_union]
      have hEq : M ∪ N = P := hpriv (M ∪ N) hMN htrMN hpMN
      exact ⟨hpMN, hEq.symm⟩
    · right
      have hpM : p ∉ M := by
        intro hp
        exact hpMN (Finset.mem_union.mpr (Or.inl hp))
      have hpN : p ∉ N := by
        intro hp
        exact hpMN (Finset.mem_union.mpr (Or.inr hp))
      refine ⟨hpMN, ?_⟩
      intro A hA hpA hsub
      have hb : b ∈ A ∩ T := by
        by_contra hbnot
        have hAb : A ∩ T ⊆ {a} := by
          intro x hx
          have hxab : x ∈ ({a, b} : Finset α) := hsub hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hxab
          rcases hxab with hxa | hxb
          · rw [hxa]
            simp
          · rw [hxb] at hx
            exact False.elim (hbnot hx)
        have hUnion : (A ∩ T) ∪ {a} = {a} := by
          apply Finset.Subset.antisymm
          · intro x hx
            rcases Finset.mem_union.mp hx with hxS | hxSing
            · exact hAb hxS
            · exact hxSing
          · intro x hx
            exact Finset.mem_union.mpr (Or.inr hx)
        have htrUnion : (A ∪ M) ∩ T = {a} := by
          calc
            (A ∪ M) ∩ T = (A ∩ T) ∪ (M ∩ T) := hInterUnion A M
            _ = (A ∩ T) ∪ {a} := by rw [hMtr]
            _ = {a} := hUnion
        have hAMmem : A ∪ M ∈ F := hc A hA M hM
        have hAMsub : A ∪ M ⊆ M := hMmax (A ∪ M) hAMmem htrUnion
        have hpAM : p ∈ A ∪ M := Finset.mem_union.mpr (Or.inl hpA)
        exact hpM (hAMsub hpAM)
      have ha : a ∈ A ∩ T := by
        by_contra hanot
        have hAa : A ∩ T ⊆ {b} := by
          intro x hx
          have hxab : x ∈ ({a, b} : Finset α) := hsub hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hxab
          rcases hxab with hxa | hxb
          · rw [hxa] at hx
            exact False.elim (hanot hx)
          · rw [hxb]
            simp
        have hUnion : (A ∩ T) ∪ {b} = {b} := by
          apply Finset.Subset.antisymm
          · intro x hx
            rcases Finset.mem_union.mp hx with hxS | hxSing
            · exact hAa hxS
            · exact hxSing
          · intro x hx
            exact Finset.mem_union.mpr (Or.inr hx)
        have htrUnion : (A ∪ N) ∩ T = {b} := by
          calc
            (A ∪ N) ∩ T = (A ∩ T) ∪ (N ∩ T) := hInterUnion A N
            _ = (A ∩ T) ∪ {b} := by rw [hNtr]
            _ = {b} := hUnion
        have hANmem : A ∪ N ∈ F := hc A hA N hN
        have hANsub : A ∪ N ⊆ N := hNmax (A ∪ N) hANmem htrUnion
        have hpAN : p ∈ A ∪ N := Finset.mem_union.mpr (Or.inl hpA)
        exact hpN (hANsub hpAN)
      have htraceA : A ∩ T = {a, b} := by
        apply Finset.Subset.antisymm hsub
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxb
        · rw [hxa]
          exact ha
        · rw [hxb]
          exact hb
      exact hpriv A hA htraceA hpA
end D03
namespace D02
theorem dual_helly_private_outside_triple_collapses_below_coatom (C : Finset (Finset α)) (U S T : Finset α) (M : Finset (Finset α)) (p : Finset α → α) (hC : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C) (hsubU : ∀ A ∈ C, A ⊆ U) (hTcard : T.card = 3) (hS : S = U \ T) (hSmem : S ∈ C) (hMsub : M ⊆ C) (hM2 : 2 ≤ M.card) (hMempty : ∀ x : α, ∃ A ∈ M, x ∉ A) (hpriv : ∀ A ∈ M, p A ∉ A ∧ ∀ B ∈ M, B ≠ A → p A ∈ B) (hnoT : ∀ A ∈ M, p A ∉ T) : ∃ N : Finset (Finset α), N ⊆ C ∧ N.card = M.card ∧ (∀ B ∈ N, B ⊆ S) ∧ (∀ x : α, ∃ B ∈ N, x ∉ B) ∧ (∀ B ∈ N, ∃ x : α, x ∈ S ∧ x ∉ B ∧ ∀ E ∈ N, E ≠ B → x ∈ E) := by
    let f : Finset α → Finset α := fun A => A ∩ S
    let N : Finset (Finset α) := M.image f
    have hfinj : Set.InjOn f ↑M := by
      intro A hA B hB hAB
      by_contra hne
      have hpAnotA : p A ∉ A := (hpriv A hA).1
      have hpAB : p A ∈ B := (hpriv A hA).2 B hB (Ne.symm hne)
      have hpAT : p A ∉ T := hnoT A hA
      have hpAU : p A ∈ U := hsubU B (hMsub hB) hpAB
      have hpAS : p A ∈ S := by
        rw [hS]
        exact Finset.mem_sdiff.mpr ⟨hpAU, hpAT⟩
      have hpBf : p A ∈ f B := by
        change p A ∈ B ∩ S
        exact Finset.mem_inter.mpr ⟨hpAB, hpAS⟩
      have hpAf : p A ∈ f A := by
        rw [hAB]
        exact hpBf
      change p A ∈ A ∩ S at hpAf
      exact hpAnotA (Finset.mem_inter.mp hpAf).1
    have hattach_inj : Function.Injective (fun A : {x : Finset α // x ∈ M} => f A.1) := by
      intro A B hAB
      apply Subtype.ext
      exact hfinj A.2 B.2 hAB
    have hcard_attach : (M.attach.image (fun A : {x : Finset α // x ∈ M} => f A.1)).card = M.attach.card :=
      Finset.card_image_of_injective M.attach hattach_inj
    have himg : M.attach.image (fun A : {x : Finset α // x ∈ M} => f A.1) = N := by
      ext B
      constructor
      · intro hB
        rw [Finset.mem_image] at hB
        rw [Finset.mem_image]
        rcases hB with ⟨A, hA, hAB⟩
        exact ⟨A.1, A.2, hAB⟩
      · intro hB
        change B ∈ M.image f at hB
        rw [Finset.mem_image] at hB
        rw [Finset.mem_image]
        rcases hB with ⟨A, hAM, hAB⟩
        exact ⟨⟨A, hAM⟩, Finset.mem_attach M ⟨A, hAM⟩, hAB⟩
    have hcardN : N.card = M.card := by
      rw [himg] at hcard_attach
      rw [Finset.card_attach] at hcard_attach
      exact hcard_attach
    refine ⟨N, ?_, hcardN, ?_, ?_, ?_⟩
    · intro B hB
      change B ∈ M.image f at hB
      rw [Finset.mem_image] at hB
      rcases hB with ⟨A, hAM, hAB⟩
      rw [← hAB]
      exact hC A (hMsub hAM) S hSmem
    · intro B hB
      change B ∈ M.image f at hB
      rw [Finset.mem_image] at hB
      rcases hB with ⟨A, hAM, hAB⟩
      rw [← hAB]
      intro x hx
      change x ∈ A ∩ S at hx
      exact (Finset.mem_inter.mp hx).2
    · intro x
      rcases hMempty x with ⟨A, hAM, hxA⟩
      refine ⟨f A, ?_, ?_⟩
      · change f A ∈ M.image f
        rw [Finset.mem_image]
        exact ⟨A, hAM, rfl⟩
      · intro hx
        change x ∈ A ∩ S at hx
        exact hxA (Finset.mem_inter.mp hx).1
    · intro B hB
      change B ∈ M.image f at hB
      rw [Finset.mem_image] at hB
      rcases hB with ⟨A, hAM, hAB⟩
      have hAother : ∃ Q ∈ M, Q ≠ A := by
        by_contra hnoother
        have hall : ∀ Q ∈ M, Q = A := by
          intro Q hQM
          by_contra hQA
          exact hnoother ⟨Q, hQM, hQA⟩
        have hsub : M ⊆ ({A} : Finset (Finset α)) := by
          intro Q hQM
          exact Finset.mem_singleton.mpr (hall Q hQM)
        have hcardle : M.card ≤ 1 := by
          calc
            M.card ≤ ({A} : Finset (Finset α)).card := Finset.card_le_card hsub
            _ = 1 := Finset.card_singleton A
        omega
      rcases hAother with ⟨Q, hQM, hQA⟩
      have hpAnotA : p A ∉ A := (hpriv A hAM).1
      have hpAQ : p A ∈ Q := (hpriv A hAM).2 Q hQM hQA
      have hpAT : p A ∉ T := hnoT A hAM
      have hpAU : p A ∈ U := hsubU Q (hMsub hQM) hpAQ
      have hpAS : p A ∈ S := by
        rw [hS]
        exact Finset.mem_sdiff.mpr ⟨hpAU, hpAT⟩
      refine ⟨p A, hpAS, ?_, ?_⟩
      · intro hpAB
        have hpAf : p A ∈ f A := by
          rw [hAB]
          exact hpAB
        change p A ∈ A ∩ S at hpAf
        exact hpAnotA (Finset.mem_inter.mp hpAf).1
      · intro E hEN hneEB
        change E ∈ M.image f at hEN
        rw [Finset.mem_image] at hEN
        rcases hEN with ⟨R, hRM, hRE⟩
        have hRA : R ≠ A := by
          intro hRAeq
          apply hneEB
          rw [← hRE, hRAeq, hAB]
        have hpAR : p A ∈ R := (hpriv A hAM).2 R hRM hRA
        have hpAfR : p A ∈ f R := by
          change p A ∈ R ∩ S
          exact Finset.mem_inter.mpr ⟨hpAR, hpAS⟩
        rw [hRE] at hpAfR
        exact hpAfR
end D02
namespace D09
theorem singleton_trace_variation_common_to_other_singleton_fibers (F : Finset (Finset α)) (T A A' Uab Uac Ubc : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTeq : T = {a, b, c}) (h3 : T.card = 3) (hab : (F.filter (fun D => D ∩ T = {a, b})).image (fun D => D \ T) = {Uab}) (hac : (F.filter (fun D => D ∩ T = {a, c})).image (fun D => D \ T) = {Uac}) (hbc : (F.filter (fun D => D ∩ T = {b, c})).image (fun D => D \ T) = {Ubc}) (hA : A ∈ F) (hAtrace : A ∩ T = {a}) (hA' : A' ∈ F) (hA'trace : A' ∩ T = {a}) (hnw : ¬ Winner F) : ∀ Y ∈ F, Y ∩ T = {b} → ∀ Z ∈ F, Z ∩ T = {c} → ((A \ T) \ (A' \ T)) ∪ ((A' \ T) \ (A \ T)) ⊆ (Y \ T) ∩ (Z \ T) := by
    intro Y hYF hYtr Z hZF hZtr
    have inter_union_eq : ∀ D E : Finset α, (D ∪ E) ∩ T = (D ∩ T) ∪ (E ∩ T) := by
      intro D E
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxU, hxT⟩
        rcases Finset.mem_union.mp hxU with hxD | hxE
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxD, hxT⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxE, hxT⟩))
      · intro hx
        rcases Finset.mem_union.mp hx with hxD | hxE
        · rcases Finset.mem_inter.mp hxD with ⟨hxD, hxT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hxD), hxT⟩
        · rcases Finset.mem_inter.mp hxE with ⟨hxE, hxT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hxE), hxT⟩
    have diff_union_eq : ∀ D E : Finset α, (D ∪ E) \ T = (D \ T) ∪ (E \ T) := by
      intro D E
      ext x
      constructor
      · intro hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxT⟩
        rcases Finset.mem_union.mp hxU with hxD | hxE
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxD, hxT⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxE, hxT⟩))
      · intro hx
        rcases Finset.mem_union.mp hx with hxD | hxE
        · rcases Finset.mem_sdiff.mp hxD with ⟨hxD, hxT⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hxD), hxT⟩
        · rcases Finset.mem_sdiff.mp hxE with ⟨hxE, hxT⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hxE), hxT⟩
    have union_trace_pair_b : ∀ D ∈ F, D ∩ T = {a} → (D ∪ Y) ∩ T = {a, b} := by
      intro D hDF hDtr
      rw [inter_union_eq, hDtr, hYtr]
      ext x
      simp
    have union_trace_pair_c : ∀ D ∈ F, D ∩ T = {a} → (D ∪ Z) ∩ T = {a, c} := by
      intro D hDF hDtr
      rw [inter_union_eq, hDtr, hZtr]
      ext x
      simp
    have hUY : ∀ D ∈ F, D ∩ T = {a} → (D \ T) ∪ (Y \ T) = Uab := by
      intro D hDF hDtr
      have hmem : D ∪ Y ∈ F.filter (fun E => E ∩ T = {a, b}) := by
        rw [Finset.mem_filter]
        exact ⟨hc D hDF Y hYF, union_trace_pair_b D hDF hDtr⟩
      have himg : (D ∪ Y) \ T ∈ (F.filter (fun E => E ∩ T = {a, b})).image (fun E => E \ T) := by
        exact Finset.mem_image.mpr ⟨D ∪ Y, hmem, rfl⟩
      rw [hab] at himg
      have hEq : (D ∪ Y) \ T = Uab := by
        simpa using himg
      rw [diff_union_eq] at hEq
      exact hEq
    have hUZ : ∀ D ∈ F, D ∩ T = {a} → (D \ T) ∪ (Z \ T) = Uac := by
      intro D hDF hDtr
      have hmem : D ∪ Z ∈ F.filter (fun E => E ∩ T = {a, c}) := by
        rw [Finset.mem_filter]
        exact ⟨hc D hDF Z hZF, union_trace_pair_c D hDF hDtr⟩
      have himg : (D ∪ Z) \ T ∈ (F.filter (fun E => E ∩ T = {a, c})).image (fun E => E \ T) := by
        exact Finset.mem_image.mpr ⟨D ∪ Z, hmem, rfl⟩
      rw [hac] at himg
      have hEq : (D ∪ Z) \ T = Uac := by
        simpa using himg
      rw [diff_union_eq] at hEq
      exact hEq
    have sym_sub : ∀ (D U : Finset α),
        (A \ T) ∪ (D \ T) = U →
        (A' \ T) ∪ (D \ T) = U →
        ((A \ T) \ (A' \ T)) ∪ ((A' \ T) \ (A \ T)) ⊆ D \ T := by
      intro D U h1 h2 x hx
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_sdiff.mp hx1 with ⟨hxA, hxA'not⟩
        have hxT : x ∉ T := (Finset.mem_sdiff.mp hxA).2
        by_cases hxD : x ∈ D
        · exact Finset.mem_sdiff.mpr ⟨hxD, hxT⟩
        · exfalso
          have hxDnot : x ∉ D \ T := by
            intro hxDT
            exact hxD (Finset.mem_sdiff.mp hxDT).1
          have hxU : x ∈ U := by
            rw [← h1]
            exact Finset.mem_union.mpr (Or.inl hxA)
          have hxUnion : x ∈ (A' \ T) ∪ (D \ T) := by
            rw [h2]
            exact hxU
          rcases Finset.mem_union.mp hxUnion with hxA' | hxD'
          · exact hxA'not hxA'
          · exact hxDnot hxD'
      · rcases Finset.mem_sdiff.mp hx2 with ⟨hxA', hxA_not⟩
        have hxT : x ∉ T := (Finset.mem_sdiff.mp hxA').2
        by_cases hxD : x ∈ D
        · exact Finset.mem_sdiff.mpr ⟨hxD, hxT⟩
        · exfalso
          have hxDnot : x ∉ D \ T := by
            intro hxDT
            exact hxD (Finset.mem_sdiff.mp hxDT).1
          have hxU : x ∈ U := by
            rw [← h2]
            exact Finset.mem_union.mpr (Or.inl hxA')
          have hxUnion : x ∈ (A \ T) ∪ (D \ T) := by
            rw [h1]
            exact hxU
          rcases Finset.mem_union.mp hxUnion with hxA | hxD'
          · exact hxA_not hxA
          · exact hxDnot hxD'
    have hsubY : ((A \ T) \ (A' \ T)) ∪ ((A' \ T) \ (A \ T)) ⊆ Y \ T :=
      sym_sub Y Uab (hUY A hA hAtrace) (hUY A' hA' hA'trace)
    have hsubZ : ((A \ T) \ (A' \ T)) ∪ ((A' \ T) \ (A \ T)) ⊆ Z \ T :=
      sym_sub Z Uac (hUZ A hA hAtrace) (hUZ A' hA' hA'trace)
    exact Finset.subset_inter hsubY hsubZ
end D09
namespace D08
theorem maximal_pair_absorber_join_or_pair_submember_or_private_point (F : Finset (Finset α)) (T M N P : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hM : M ∈ F) (hN : N ∈ F) (hMtr : M ∩ T = {a}) (hNtr : N ∩ T = {b}) (hMmax : ∀ A ∈ F, A ∩ T = {a} → A ⊆ M) (hNmax : ∀ A ∈ F, A ∩ T = {b} → A ⊆ N) (hnotNM : ¬ N \ T ⊆ M \ T) (hnotMN : ¬ M \ T ⊆ N \ T) (hP : P ∈ F) (hPtrace : P ∩ T = {a, b}) (hPmax : ∀ Q ∈ F, Q ∩ T ⊆ {a, b} → Q ⊆ P) : M \ T ⊂ P \ T ∧ N \ T ⊂ P \ T ∧ (P = M ∪ N ∨ (∃ Q ∈ F, Q ∩ T = {a, b} ∧ Q ⊂ P) ∨ (∃ p ∈ P, p ∉ M ∪ N ∧ (∀ Q ∈ F, Q ∩ T ⊆ {a, b} → (p ∈ Q ↔ Q = P)))) := by
    have hMtrSub : M ∩ T ⊆ {a, b} := by
      rw [hMtr]
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    have hNtrSub : N ∩ T ⊆ {a, b} := by
      rw [hNtr]
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    have hMsubP : M ⊆ P := hPmax M hM hMtrSub
    have hNsubP : N ⊆ P := hPmax N hN hNtrSub
    have hMdiffSub : M \ T ⊆ P \ T := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxM, hxT⟩
      exact Finset.mem_sdiff.mpr ⟨hMsubP hxM, hxT⟩
    have hNdiffSub : N \ T ⊆ P \ T := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxT⟩
      exact Finset.mem_sdiff.mpr ⟨hNsubP hxN, hxT⟩
    have hMne : M \ T ≠ P \ T := by
      intro heq
      apply hnotNM
      intro x hx
      rw [heq]
      exact hNdiffSub hx
    have hNne : N \ T ≠ P \ T := by
      intro heq
      apply hnotMN
      intro x hx
      rw [heq]
      exact hMdiffSub hx
    have hMstrict : M \ T ⊂ P \ T := Finset.ssubset_iff_subset_ne.mpr ⟨hMdiffSub, hMne⟩
    have hNstrict : N \ T ⊂ P \ T := Finset.ssubset_iff_subset_ne.mpr ⟨hNdiffSub, hNne⟩
    have hD09 := D09.pair_absorber_strict_split_or_private_point F T P a b c hc hT hTset hab hac hbc hP hPtrace hPmax
    have hclass : P = M ∪ N ∨ (∃ Q ∈ F, Q ∩ T = {a, b} ∧ Q ⊂ P) ∨ (∃ p ∈ P, p ∉ M ∪ N ∧ (∀ Q ∈ F, Q ∩ T ⊆ {a, b} → (p ∈ Q ↔ Q = P))) := by
      rcases hD09 with hsplit | hpriv
      · rcases hsplit with ⟨A, hA, B, hB, hAproper, hBproper, hAB, hTraceUnion⟩
        have hAsubP : A ⊆ P := (Finset.ssubset_iff_subset_ne.mp hAproper).1
        have hBsubP : B ⊆ P := (Finset.ssubset_iff_subset_ne.mp hBproper).1
        have hAtrSub : A ∩ T ⊆ {a, b} := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxA, hxT⟩
          have hxPT : x ∈ P ∩ T := Finset.mem_inter.mpr ⟨hAsubP hxA, hxT⟩
          rw [hPtrace] at hxPT
          exact hxPT
        have hBtrSub : B ∩ T ⊆ {a, b} := by
          intro x hx
          rcases Finset.mem_inter.mp hx with ⟨hxB, hxT⟩
          have hxPT : x ∈ P ∩ T := Finset.mem_inter.mpr ⟨hBsubP hxB, hxT⟩
          rw [hPtrace] at hxPT
          exact hxPT
        by_cases hAab : A ∩ T = {a, b}
        · exact Or.inr (Or.inl ⟨A, hA, hAab, hAproper⟩)
        · by_cases hBab : B ∩ T = {a, b}
          · exact Or.inr (Or.inl ⟨B, hB, hBab, hBproper⟩)
          · have hAnotboth : ¬ (a ∈ A ∩ T ∧ b ∈ A ∩ T) := by
              intro hboth
              apply hAab
              apply Finset.Subset.antisymm hAtrSub
              intro x hx
              rw [Finset.mem_insert] at hx
              rcases hx with rfl | hx2
              · exact hboth.1
              · rw [Finset.mem_singleton] at hx2
                rw [hx2]
                exact hboth.2
            have hBnotboth : ¬ (a ∈ B ∩ T ∧ b ∈ B ∩ T) := by
              intro hboth
              apply hBab
              apply Finset.Subset.antisymm hBtrSub
              intro x hx
              rw [Finset.mem_insert] at hx
              rcases hx with rfl | hx2
              · exact hboth.1
              · rw [Finset.mem_singleton] at hx2
                rw [hx2]
                exact hboth.2
            have haU : a ∈ (A ∩ T) ∪ (B ∩ T) := by
              rw [hTraceUnion]
              exact Finset.mem_insert.mpr (Or.inl rfl)
            have hbU : b ∈ (A ∩ T) ∪ (B ∩ T) := by
              rw [hTraceUnion]
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
            have haCases : a ∈ A ∩ T ∨ a ∈ B ∩ T := Finset.mem_union.mp haU
            have hbCases : b ∈ A ∩ T ∨ b ∈ B ∩ T := Finset.mem_union.mp hbU
            rcases haCases with haA | haB
            · rcases hbCases with hbA | hbB
              · exact False.elim (hAnotboth ⟨haA, hbA⟩)
              · have hbAnot : b ∉ A ∩ T := by
                  intro hbA'
                  exact hAnotboth ⟨haA, hbA'⟩
                have haBnot : a ∉ B ∩ T := by
                  intro haB'
                  exact hBnotboth ⟨haB', hbB⟩
                have hAeq : A ∩ T = {a} := by
                  apply Finset.Subset.antisymm
                  · intro x hx
                    have hxsub := hAtrSub hx
                    rw [Finset.mem_insert] at hxsub
                    rcases hxsub with rfl | hx2
                    · exact Finset.mem_singleton.mpr rfl
                    · rw [Finset.mem_singleton] at hx2
                      rw [hx2] at hx
                      exact False.elim (hbAnot hx)
                  · intro x hx
                    rw [Finset.mem_singleton] at hx
                    rw [hx]
                    exact haA
                have hBeq : B ∩ T = {b} := by
                  apply Finset.Subset.antisymm
                  · intro x hx
                    have hxsub := hBtrSub hx
                    rw [Finset.mem_insert] at hxsub
                    rcases hxsub with rfl | hx2
                    · exact False.elim (haBnot hx)
                    · rw [Finset.mem_singleton] at hx2
                      rw [hx2]
                      exact Finset.mem_singleton.mpr rfl
                  · intro x hx
                    rw [Finset.mem_singleton] at hx
                    rw [hx]
                    exact hbB
                have hAsubM : A ⊆ M := hMmax A hA hAeq
                have hBsubN : B ⊆ N := hNmax B hB hBeq
                apply Or.inl
                apply Finset.Subset.antisymm
                · intro x hxP
                  have hxAB : x ∈ A ∪ B := by
                    rw [hAB]
                    exact hxP
                  rcases Finset.mem_union.mp hxAB with hxA | hxB
                  · exact Finset.mem_union.mpr (Or.inl (hAsubM hxA))
                  · exact Finset.mem_union.mpr (Or.inr (hBsubN hxB))
                · intro x hxMN
                  rcases Finset.mem_union.mp hxMN with hxM | hxN
                  · exact hMsubP hxM
                  · exact hNsubP hxN
            · rcases hbCases with hbA | hbB
              · have haAnot : a ∉ A ∩ T := by
                  intro haA'
                  exact hAnotboth ⟨haA', hbA⟩
                have hbBnot : b ∉ B ∩ T := by
                  intro hbB'
                  exact hBnotboth ⟨haB, hbB'⟩
                have hAeq : A ∩ T = {b} := by
                  apply Finset.Subset.antisymm
                  · intro x hx
                    have hxsub := hAtrSub hx
                    rw [Finset.mem_insert] at hxsub
                    rcases hxsub with rfl | hx2
                    · exact False.elim (haAnot hx)
                    · rw [Finset.mem_singleton] at hx2
                      rw [hx2]
                      exact Finset.mem_singleton.mpr rfl
                  · intro x hx
                    rw [Finset.mem_singleton] at hx
                    rw [hx]
                    exact hbA
                have hBeq : B ∩ T = {a} := by
                  apply Finset.Subset.antisymm
                  · intro x hx
                    have hxsub := hBtrSub hx
                    rw [Finset.mem_insert] at hxsub
                    rcases hxsub with rfl | hx2
                    · exact Finset.mem_singleton.mpr rfl
                    · rw [Finset.mem_singleton] at hx2
                      rw [hx2] at hx
                      exact False.elim (hbBnot hx)
                  · intro x hx
                    rw [Finset.mem_singleton] at hx
                    rw [hx]
                    exact haB
                have hAsubN : A ⊆ N := hNmax A hA hAeq
                have hBsubM : B ⊆ M := hMmax B hB hBeq
                apply Or.inl
                apply Finset.Subset.antisymm
                · intro x hxP
                  have hxAB : x ∈ A ∪ B := by
                    rw [hAB]
                    exact hxP
                  rcases Finset.mem_union.mp hxAB with hxA | hxB
                  · exact Finset.mem_union.mpr (Or.inr (hAsubN hxA))
                  · exact Finset.mem_union.mpr (Or.inl (hBsubM hxB))
                · intro x hxMN
                  rcases Finset.mem_union.mp hxMN with hxM | hxN
                  · exact hMsubP hxM
                  · exact hNsubP hxN
              · exact False.elim (hBnotboth ⟨haB, hbB⟩)
      · rcases hpriv with ⟨p, hpP, hpiff⟩
        have hMPne : M ≠ P := by
          intro hMP
          have hbP : b ∈ P ∩ T := by
            rw [hPtrace]
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          have hbM : b ∈ M ∩ T := by
            rw [hMP]
            exact hbP
          rw [hMtr] at hbM
          have hba : b = a := Finset.mem_singleton.mp hbM
          exact hab hba.symm
        have hNPne : N ≠ P := by
          intro hNP
          have haP : a ∈ P ∩ T := by
            rw [hPtrace]
            exact Finset.mem_insert.mpr (Or.inl rfl)
          have haN : a ∈ N ∩ T := by
            rw [hNP]
            exact haP
          rw [hNtr] at haN
          have hab' : a = b := Finset.mem_singleton.mp haN
          exact hab hab'
        have hpMnot : p ∉ M := by
          intro hpM
          have hMeq : M = P := (hpiff M hM hMtrSub).mp hpM
          exact hMPne hMeq
        have hpNnot : p ∉ N := by
          intro hpN
          have hNeq : N = P := (hpiff N hN hNtrSub).mp hpN
          exact hNPne hNeq
        have hpMNnot : p ∉ M ∪ N := by
          intro hpMN
          rcases Finset.mem_union.mp hpMN with hpM | hpN
          · exact hpMnot hpM
          · exact hpNnot hpN
        exact Or.inr (Or.inr ⟨p, hpP, hpMNnot, hpiff⟩)
    exact ⟨hMstrict, hNstrict, hclass⟩
end D08
namespace D01
theorem cyclic_pointwise_trace_containment_under_pair_trace_absence (F : Finset (Finset α)) (T X Y Z : Finset α) (a b c : α) (hc : UC F) (hT : T = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hXY : X ∪ Y ∪ {a, b} ∉ F) (hYZ : Y ∪ Z ∪ {b, c} ∉ F) (hZX : Z ∪ X ∪ {c, a} ∉ F) : ((∀ A ∈ F, A \ T = X → a ∈ A → c ∈ A) ∨ (∀ B ∈ F, B \ T = Y → b ∈ B → c ∈ B)) ∧ ((∀ B ∈ F, B \ T = Y → b ∈ B → a ∈ B) ∨ (∀ C ∈ F, C \ T = Z → c ∈ C → a ∈ C)) ∧ ((∀ C ∈ F, C \ T = Z → c ∈ C → b ∈ C) ∨ (∀ A ∈ F, A \ T = X → a ∈ A → b ∈ A)) := by
    classical
    have h1 : (∀ A ∈ F, A \ T = X → a ∈ A → c ∈ A) ∨ (∀ B ∈ F, B \ T = Y → b ∈ B → c ∈ B) := by
      by_cases hP : ∀ A ∈ F, A \ T = X → a ∈ A → c ∈ A
      · exact Or.inl hP
      · right
        push_neg at hP
        rcases hP with ⟨A, hAF, hAX, haA, hcA⟩
        by_cases hQ : ∀ B ∈ F, B \ T = Y → b ∈ B → c ∈ B
        · exact hQ
        · exfalso
          push_neg at hQ
          rcases hQ with ⟨B, hBF, hBY, hbB, hcB⟩
          have hmem : A ∪ B ∈ F := hc A hAF B hBF
          have hunion : A ∪ B = X ∪ Y ∪ {a, b} := by
            apply Finset.ext
            intro z
            constructor
            · intro hz
              rcases Finset.mem_union.mp hz with hzA | hzB
              · by_cases hzT : z ∈ T
                · rw [hT] at hzT
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
                  rcases hzT with hza | hzb | hzc
                  · simp [hza]
                  · simp [hzb]
                  · exact False.elim (hcA (hzc ▸ hzA))
                · have hzAX : z ∈ A \ T := Finset.mem_sdiff.mpr ⟨hzA, hzT⟩
                  rw [hAX] at hzAX
                  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hzAX)))
              · by_cases hzT : z ∈ T
                · rw [hT] at hzT
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
                  rcases hzT with hza | hzb | hzc
                  · simp [hza]
                  · simp [hzb]
                  · exact False.elim (hcB (hzc ▸ hzB))
                · have hzBY : z ∈ B \ T := Finset.mem_sdiff.mpr ⟨hzB, hzT⟩
                  rw [hBY] at hzBY
                  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hzBY)))
            · intro hz
              rcases Finset.mem_union.mp hz with hzXY | hzab
              · rcases Finset.mem_union.mp hzXY with hzX | hzY
                · have hzAX : z ∈ A \ T := by rw [hAX]; exact hzX
                  exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hzAX).1)
                · have hzBY : z ∈ B \ T := by rw [hBY]; exact hzY
                  exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hzBY).1)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hzab
                rcases hzab with hza | hzb
                · rw [hza]
                  exact Finset.mem_union.mpr (Or.inl haA)
                · rw [hzb]
                  exact Finset.mem_union.mpr (Or.inr hbB)
          rw [hunion] at hmem
          exact hXY hmem
    have h2 : (∀ B ∈ F, B \ T = Y → b ∈ B → a ∈ B) ∨ (∀ C ∈ F, C \ T = Z → c ∈ C → a ∈ C) := by
      by_cases hP : ∀ B ∈ F, B \ T = Y → b ∈ B → a ∈ B
      · exact Or.inl hP
      · right
        push_neg at hP
        rcases hP with ⟨B, hBF, hBY, hbB, haB⟩
        by_cases hQ : ∀ C ∈ F, C \ T = Z → c ∈ C → a ∈ C
        · exact hQ
        · exfalso
          push_neg at hQ
          rcases hQ with ⟨C, hCF, hCZ, hcC, haC⟩
          have hmem : B ∪ C ∈ F := hc B hBF C hCF
          have hunion : B ∪ C = Y ∪ Z ∪ {b, c} := by
            apply Finset.ext
            intro z
            constructor
            · intro hz
              rcases Finset.mem_union.mp hz with hzB | hzC
              · by_cases hzT : z ∈ T
                · rw [hT] at hzT
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
                  rcases hzT with hza | hzb | hzc
                  · rw [hza] at hzB
                    exact False.elim (haB hzB)
                  · simp [hzb]
                  · simp [hzc]
                · have hzBY : z ∈ B \ T := Finset.mem_sdiff.mpr ⟨hzB, hzT⟩
                  rw [hBY] at hzBY
                  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hzBY)))
              · by_cases hzT : z ∈ T
                · rw [hT] at hzT
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
                  rcases hzT with hza | hzb | hzc
                  · rw [hza] at hzC
                    exact False.elim (haC hzC)
                  · simp [hzb]
                  · simp [hzc]
                · have hzCZ : z ∈ C \ T := Finset.mem_sdiff.mpr ⟨hzC, hzT⟩
                  rw [hCZ] at hzCZ
                  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hzCZ)))
            · intro hz
              rcases Finset.mem_union.mp hz with hzYZ | hzbc
              · rcases Finset.mem_union.mp hzYZ with hzY | hzZ
                · have hzBY : z ∈ B \ T := by rw [hBY]; exact hzY
                  exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hzBY).1)
                · have hzCZ : z ∈ C \ T := by rw [hCZ]; exact hzZ
                  exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hzCZ).1)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hzbc
                rcases hzbc with hzb | hzc
                · rw [hzb]
                  exact Finset.mem_union.mpr (Or.inl hbB)
                · rw [hzc]
                  exact Finset.mem_union.mpr (Or.inr hcC)
          rw [hunion] at hmem
          exact hYZ hmem
    have h3 : (∀ C ∈ F, C \ T = Z → c ∈ C → b ∈ C) ∨ (∀ A ∈ F, A \ T = X → a ∈ A → b ∈ A) := by
      by_cases hP : ∀ C ∈ F, C \ T = Z → c ∈ C → b ∈ C
      · exact Or.inl hP
      · right
        push_neg at hP
        rcases hP with ⟨C, hCF, hCZ, hcC, hbC⟩
        by_cases hQ : ∀ A ∈ F, A \ T = X → a ∈ A → b ∈ A
        · exact hQ
        · exfalso
          push_neg at hQ
          rcases hQ with ⟨A, hAF, hAX, haA, hbA⟩
          have hmem : C ∪ A ∈ F := hc C hCF A hAF
          have hunion : C ∪ A = Z ∪ X ∪ {c, a} := by
            apply Finset.ext
            intro z
            constructor
            · intro hz
              rcases Finset.mem_union.mp hz with hzC | hzA
              · by_cases hzT : z ∈ T
                · rw [hT] at hzT
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
                  rcases hzT with hza | hzb | hzc
                  · simp [hza]
                  · rw [hzb] at hzC
                    exact False.elim (hbC hzC)
                  · simp [hzc]
                · have hzCZ : z ∈ C \ T := Finset.mem_sdiff.mpr ⟨hzC, hzT⟩
                  rw [hCZ] at hzCZ
                  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hzCZ)))
              · by_cases hzT : z ∈ T
                · rw [hT] at hzT
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
                  rcases hzT with hza | hzb | hzc
                  · simp [hza]
                  · rw [hzb] at hzA
                    exact False.elim (hbA hzA)
                  · simp [hzc]
                · have hzAX : z ∈ A \ T := Finset.mem_sdiff.mpr ⟨hzA, hzT⟩
                  rw [hAX] at hzAX
                  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hzAX)))
            · intro hz
              rcases Finset.mem_union.mp hz with hzZX | hzca
              · rcases Finset.mem_union.mp hzZX with hzZ | hzX
                · have hzCZ : z ∈ C \ T := by rw [hCZ]; exact hzZ
                  exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hzCZ).1)
                · have hzAX : z ∈ A \ T := by rw [hAX]; exact hzX
                  exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mp hzAX).1)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hzca
                rcases hzca with hzc | hza
                · rw [hzc]
                  exact Finset.mem_union.mpr (Or.inl hcC)
                · rw [hza]
                  exact Finset.mem_union.mpr (Or.inr haA)
          rw [hunion] at hmem
          exact hZX hmem
    exact ⟨h1, ⟨h2, h3⟩⟩
end D01
namespace D07
theorem no_proper_hall_obstruction_forces_two_disjoint_neighbors (F : Finset (Finset α)) (T : Finset α) (t : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (ht : t ∈ T) (hnw : ¬ Winner F) (hproper : ∀ S : Finset (Finset α), S ⊂ F.filter (fun A => t ∉ A) → S.card ≤ (F.filter (fun B => t ∈ B ∧ ∃ A ∈ S, A ∩ B = ∅)).card) : (F.filter (fun B => t ∈ B ∧ ∃ A ∈ F.filter (fun A => t ∉ A), A ∩ B = ∅)) = F.filter (fun B => t ∈ B) ∧ (F.filter (fun B => t ∈ B ∧ ∃ A ∈ F.filter (fun A => t ∉ A), A ∩ B = ∅)).card + 1 = (F.filter (fun A => t ∉ A)).card ∧ F.card = 2 * (F.filter (fun B => t ∈ B)).card + 1 ∧ ∀ B ∈ F.filter (fun B => t ∈ B), ∃ A1 ∈ F.filter (fun A => t ∉ A), ∃ A2 ∈ F.filter (fun A => t ∉ A), A1 ≠ A2 ∧ A1 ∩ B = ∅ ∧ A2 ∩ B = ∅ := by
    classical
    set X : Finset (Finset α) := F.filter (fun A => t ∉ A) with hX
    set Y : Finset (Finset α) := F.filter (fun A => t ∈ A) with hY
    have hfreq : freq F t = Y.card := by
      rw [freq, hY]
    have hnot : ¬ F.card ≤ 2 * freq F t := by
      intro h
      exact hnw ⟨t, h⟩
    have hlt : 2 * freq F t < F.card := Nat.lt_of_not_ge hnot
    have hpart : Y.card + X.card = F.card := by
      rw [hY, hX]
      exact Finset.card_filter_add_card_filter_not (s := F) (p := fun A => t ∈ A)
    have hYX : Y.card < X.card := by
      omega
    have hXpos : 0 < X.card := by
      omega
    have hproperX : ∀ S : Finset (Finset α), S ⊂ X →
        S.card ≤ (F.filter (fun B => t ∈ B ∧ ∃ A ∈ S, A ∩ B = ∅)).card := by
      intro S hS
      exact hproper S hS
    have hssub : ∀ A ∈ X, X.erase A ⊂ X := by
      intro A hA
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro C hC
        rw [Finset.mem_erase] at hC
        exact hC.2
      · intro hEq
        have hmem : A ∈ X.erase A := by
          rw [hEq]
          exact hA
        rw [Finset.mem_erase] at hmem
        exact hmem.1 rfl
    have hEraseEq : ∀ A ∈ X,
        (F.filter (fun B => t ∈ B ∧ ∃ C ∈ X.erase A, C ∩ B = ∅)) = Y := by
      intro A hA
      have hge := hproperX (X.erase A) (hssub A hA)
      rw [Finset.card_erase_of_mem hA] at hge
      have hNsub :
          (F.filter (fun B => t ∈ B ∧ ∃ C ∈ X.erase A, C ∩ B = ∅)) ⊆ Y := by
        intro B hB
        rw [Finset.mem_filter] at hB
        rw [hY, Finset.mem_filter]
        exact ⟨hB.1, hB.2.1⟩
      have hle :
          (F.filter (fun B => t ∈ B ∧ ∃ C ∈ X.erase A, C ∩ B = ∅)).card ≤ Y.card :=
        Finset.card_le_card hNsub
      exact Finset.eq_of_subset_of_card_le hNsub (by omega)
    obtain ⟨A0, hA0⟩ := Finset.card_pos.mp hXpos
    have hNfullSub :
        (F.filter (fun B => t ∈ B ∧ ∃ A ∈ X, A ∩ B = ∅)) ⊆ Y := by
      intro B hB
      rw [Finset.mem_filter] at hB
      rw [hY, Finset.mem_filter]
      exact ⟨hB.1, hB.2.1⟩
    have hNeraseSubFull :
        (F.filter (fun B => t ∈ B ∧ ∃ C ∈ X.erase A0, C ∩ B = ∅)) ⊆
          (F.filter (fun B => t ∈ B ∧ ∃ A ∈ X, A ∩ B = ∅)) := by
      intro B hB
      rw [Finset.mem_filter] at hB
      obtain ⟨hBF, hBtAnd⟩ := hB
      obtain ⟨hBt, hExists⟩ := hBtAnd
      obtain ⟨C, hCerase, hdisj⟩ := hExists
      have hCX : C ∈ X := (Finset.mem_erase.mp hCerase).2
      rw [Finset.mem_filter]
      refine ⟨hBF, ?_⟩
      exact ⟨hBt, ⟨C, hCX, hdisj⟩⟩
    have hNfullEq :
        (F.filter (fun B => t ∈ B ∧ ∃ A ∈ X, A ∩ B = ∅)) = Y := by
      apply Finset.eq_of_subset_of_card_le hNfullSub
      have hYsub : Y ⊆ F.filter (fun B => t ∈ B ∧ ∃ A ∈ X, A ∩ B = ∅) := by
        rw [← hEraseEq A0 hA0]
        exact hNeraseSubFull
      exact Finset.card_le_card hYsub
    have hXcard : X.card = Y.card + 1 := by
      have hge := hproperX (X.erase A0) (hssub A0 hA0)
      rw [Finset.card_erase_of_mem hA0] at hge
      rw [hEraseEq A0 hA0] at hge
      omega
    have htwo : ∀ B ∈ Y, ∃ A1 ∈ X, ∃ A2 ∈ X,
        A1 ≠ A2 ∧ A1 ∩ B = ∅ ∧ A2 ∩ B = ∅ := by
      intro B hB
      have hBNfull :
          B ∈ F.filter (fun B => t ∈ B ∧ ∃ A ∈ X, A ∩ B = ∅) := by
        rw [hNfullEq]
        exact hB
      rw [Finset.mem_filter] at hBNfull
      obtain ⟨hBF, hBtAnd⟩ := hBNfull
      obtain ⟨hBt, hExists⟩ := hBtAnd
      obtain ⟨A1, hA1, hdisj1⟩ := hExists
      have hBErase :
          B ∈ F.filter (fun B => t ∈ B ∧ ∃ C ∈ X.erase A1, C ∩ B = ∅) := by
        rw [hEraseEq A1 hA1]
        exact hB
      rw [Finset.mem_filter] at hBErase
      obtain ⟨hBF', hBtAnd'⟩ := hBErase
      obtain ⟨hBt', hExists'⟩ := hBtAnd'
      obtain ⟨A2, hA2erase, hdisj2⟩ := hExists'
      have hA2parts := Finset.mem_erase.mp hA2erase
      have hA2ne : A2 ≠ A1 := hA2parts.1
      have hA2X : A2 ∈ X := hA2parts.2
      refine ⟨A1, hA1, A2, hA2X, ?_⟩
      refine ⟨Ne.symm hA2ne, ?_⟩
      exact ⟨hdisj1, hdisj2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hNfullEq
    · rw [hNfullEq]
      omega
    · omega
    · exact htwo
end D07
namespace D10
theorem nonerasable_singleton_generator_rank_and_strict_double_deletion (F : Finset (Finset α)) (T M R : Finset α) (u x w z : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (hTmem : T ∈ F) (hTcard : T.card = 3) (hRmem : R ∈ F) (huR : u ∈ R) (hRtrace : R ∩ T = {x}) (hRsub : R ⊆ (M.erase w).erase z) (hRdel : R.erase u ∉ F) (hP0del : (((M.erase w).erase z).erase u) ∈ F) : 4 ≤ R.card ∧ R ⊂ (M.erase w).erase z ∧ 5 ≤ ((M.erase w).erase z).card := by
    have hRneT : R ≠ T := by
      intro hRT
      have hinter : R ∩ T = T := by
        rw [hRT]
        exact Finset.inter_self T
      have hTeq : T = {x} := by
        rw [← hinter]
        exact hRtrace
      have hcard1 : T.card = 1 := by
        rw [hTeq]
        exact Finset.card_singleton x
      omega
    have hRnonempty : R.Nonempty := ⟨u, huR⟩
    have hRnotle : ¬ R.card ≤ 3 := by
      intro hle
      have hReqT : R = T :=
        Frankl.incidence_minimizer_no_exterior_unique_small_member F hc hbad hmin T hTmem hTcard hno R hRmem hRnonempty hle
      exact hRneT hReqT
    have hRcard : 4 ≤ R.card := by omega
    have hRneP0 : R ≠ (M.erase w).erase z := by
      intro hEq
      rw [hEq] at hRdel
      exact hRdel hP0del
    have hRssub : R ⊂ (M.erase w).erase z := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨hRsub, hRneP0⟩
    have hlt : R.card < ((M.erase w).erase z).card :=
      Finset.card_lt_card hRssub
    have hP0card : 5 ≤ ((M.erase w).erase z).card := by omega
    exact ⟨hRcard, hRssub, hP0card⟩
end D10
namespace D04
theorem distinct_singleton_traces_force_pair_trace_at_max_row (F : Finset (Finset α)) (T D A C : Finset α) (t u : α) (hc : UC F) (hD : D ∈ F) (hDT : D ∩ T = ∅) (hDmax : ∀ B ∈ F, B ∩ T = ∅ → B ⊆ D) (hA : A ∈ F) (hAE : (A \ T) ∈ F) (hAt : A ∩ T = {t}) (hC : C ∈ F) (hCE : (C \ T) ∈ F) (hCt : C ∩ T = {u}) (htu : t ≠ u) : ∃ B ∈ F, B \ T = D ∧ B ∩ T = {t, u} := by
    have hAsub : A \ T ⊆ D := by
      apply hDmax (A \ T) hAE
      ext x
      simp
    have hCsub : C \ T ⊆ D := by
      apply hDmax (C \ T) hCE
      ext x
      simp
    have htAT : t ∈ A ∩ T := by
      rw [hAt]
      simp
    have htA : t ∈ A := (Finset.mem_inter.mp htAT).1
    have htT : t ∈ T := (Finset.mem_inter.mp htAT).2
    have huCT : u ∈ C ∩ T := by
      rw [hCt]
      simp
    have huC : u ∈ C := (Finset.mem_inter.mp huCT).1
    have huT : u ∈ T := (Finset.mem_inter.mp huCT).2
    have hAD : A ∪ D = D ∪ {t} := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxA | hxD
        · by_cases hxT : x ∈ T
          · have hxI : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
            rw [hAt] at hxI
            have hxt : x = t := by simpa using hxI
            exact Finset.mem_union.mpr (Or.inr (by simpa using hxt))
          · have hxDs : x ∈ A \ T := Finset.mem_sdiff.mpr ⟨hxA, hxT⟩
            exact Finset.mem_union.mpr (Or.inl (hAsub hxDs))
        · exact Finset.mem_union.mpr (Or.inl hxD)
      · intro hx
        rcases Finset.mem_union.mp hx with hxD | hxt
        · exact Finset.mem_union.mpr (Or.inr hxD)
        · have hxeq : x = t := by simpa using hxt
          rw [hxeq]
          exact Finset.mem_union.mpr (Or.inl htA)
    have hCD : C ∪ D = D ∪ {u} := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxC | hxD
        · by_cases hxT : x ∈ T
          · have hxI : x ∈ C ∩ T := Finset.mem_inter.mpr ⟨hxC, hxT⟩
            rw [hCt] at hxI
            have hxu : x = u := by simpa using hxI
            exact Finset.mem_union.mpr (Or.inr (by simpa using hxu))
          · have hxDs : x ∈ C \ T := Finset.mem_sdiff.mpr ⟨hxC, hxT⟩
            exact Finset.mem_union.mpr (Or.inl (hCsub hxDs))
        · exact Finset.mem_union.mpr (Or.inl hxD)
      · intro hx
        rcases Finset.mem_union.mp hx with hxD | hxu
        · exact Finset.mem_union.mpr (Or.inr hxD)
        · have hxeq : x = u := by simpa using hxu
          rw [hxeq]
          exact Finset.mem_union.mpr (Or.inl huC)
    have hDt_mem : D ∪ {t} ∈ F := by
      have h := hc A hA D hD
      rw [hAD] at h
      exact h
    have hDu_mem : D ∪ {u} ∈ F := by
      have h := hc C hC D hD
      rw [hCD] at h
      exact h
    have hUnionMem : (D ∪ {t}) ∪ (D ∪ {u}) ∈ F := hc (D ∪ {t}) hDt_mem (D ∪ {u}) hDu_mem
    have hEq : (D ∪ {t}) ∪ (D ∪ {u}) = D ∪ ({t, u} : Finset α) := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with h1 | h2
        · rcases Finset.mem_union.mp h1 with hD | ht
          · exact Finset.mem_union.mpr (Or.inl hD)
          · have hxt : x = t := by simpa using ht
            exact Finset.mem_union.mpr (Or.inr (by simp [hxt]))
        · rcases Finset.mem_union.mp h2 with hD | hu
          · exact Finset.mem_union.mpr (Or.inl hD)
          · have hxu : x = u := by simpa using hu
            exact Finset.mem_union.mpr (Or.inr (by simp [hxu]))
      · intro hx
        rcases Finset.mem_union.mp hx with hD | htu
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hD)))
        · have htu' : x = t ∨ x = u := by simpa using htu
          rcases htu' with hxt | hxu
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (by simp [hxt]))))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (by simp [hxu]))))
    have hBmem : D ∪ ({t, u} : Finset α) ∈ F := by
      have h := hUnionMem
      rw [hEq] at h
      exact h
    have hDnotT : ∀ x, x ∈ D → x ∉ T := by
      intro x hxD hxT
      have hxI : x ∈ D ∩ T := Finset.mem_inter.mpr ⟨hxD, hxT⟩
      rw [hDT] at hxI
      simpa using hxI
    have hBdiff : (D ∪ ({t, u} : Finset α)) \ T = D := by
      ext x
      constructor
      · intro hx
        have hx' := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp hx'.1 with hxD | htu
        · exact hxD
        · have htu' : x = t ∨ x = u := by simpa using htu
          rcases htu' with hxt | hxu
          · rw [hxt] at hx'
            exact False.elim (hx'.2 htT)
          · rw [hxu] at hx'
            exact False.elim (hx'.2 huT)
      · intro hxD
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hxD), hDnotT x hxD⟩
    have hBinter : (D ∪ ({t, u} : Finset α)) ∩ T = ({t, u} : Finset α) := by
      ext x
      constructor
      · intro hx
        have hx' := Finset.mem_inter.mp hx
        rcases Finset.mem_union.mp hx'.1 with hxD | htu
        · exact False.elim (hDnotT x hxD hx'.2)
        · exact htu
      · intro htu
        have htuT : x ∈ T := by
          have htu' : x = t ∨ x = u := by simpa using htu
          rcases htu' with hxt | hxu
          · rw [hxt]
            exact htT
          · rw [hxu]
            exact huT
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr htu), htuT⟩
    exact ⟨D ∪ ({t, u} : Finset α), hBmem, hBdiff, hBinter⟩
end D04
namespace D06
theorem c_free_union_d_collision_yields_c_join_dichotomy (F : Finset (Finset α)) (T C D Mc A B : Finset α) (c : α) (hc : UC F) (hC : C ∈ F) (hD : D ∈ F) (hsub : C ⊂ D) (hdiff : D \ C = {c}) (hTsubD : T ⊂ D) (hMc : Mc ∈ F) (hcMc : c ∉ Mc) (hmaxc : ∀ Q ∈ F, c ∉ Q → Q ⊆ Mc) (hA : A ∈ F) (hB : B ∈ F) (hcA : c ∉ A) (hcB : c ∉ B) (hAB : A ≠ B) (heq : A ∪ D = B ∪ D) : ∃ E : Finset α, E ∈ F ∧ c ∉ E ∧ E ⊆ Mc ∧ E ∪ {c} ∈ F ∧ A ∪ C = E ∧ B ∪ C = E ∧ ((E = C ∧ (A ⊂ C ∨ B ⊂ C)) ∨ (C ⊂ E ∧ T ⊂ (E ∪ {c}))) := by
    have hcDiff : c ∈ D \ C := by
      rw [hdiff]
      exact Finset.mem_singleton.mpr rfl
    have hcD : c ∈ D := (Finset.mem_sdiff.mp hcDiff).1
    have hcC : c ∉ C := (Finset.mem_sdiff.mp hcDiff).2
    have hCsubD : C ⊆ D := (Finset.ssubset_iff_subset_ne.mp hsub).1
    have hDeq : D = C ∪ {c} := by
      apply Finset.ext
      intro x
      constructor
      · intro hxD
        by_cases hxC : x ∈ C
        · exact Finset.mem_union.mpr (Or.inl hxC)
        · have hxDiff : x ∈ D \ C := Finset.mem_sdiff.mpr ⟨hxD, hxC⟩
          rw [hdiff] at hxDiff
          exact Finset.mem_union.mpr (Or.inr hxDiff)
      · intro hx
        rcases Finset.mem_union.mp hx with hxC | hxc
        · exact hCsubD hxC
        · have hxeq : x = c := Finset.mem_singleton.mp hxc
          rw [hxeq]
          exact hcD
    have hUnionD_A : A ∪ D = (A ∪ C) ∪ {c} := by
      rw [hDeq]
      exact (Finset.union_assoc A C {c}).symm
    have hUnionD_B : B ∪ D = (B ∪ C) ∪ {c} := by
      rw [hDeq]
      exact (Finset.union_assoc B C {c}).symm
    have hJoinSingletonEq : (A ∪ C) ∪ {c} = (B ∪ C) ∪ {c} := by
      rw [← hUnionD_A, ← hUnionD_B]
      exact heq
    have hABeq : A ∪ C = B ∪ C := by
      apply Finset.ext
      intro x
      by_cases hxc : x = c
      · subst x
        constructor
        · intro hx
          rcases Finset.mem_union.mp hx with hxA | hxC
          · exact (hcA hxA).elim
          · exact (hcC hxC).elim
        · intro hx
          rcases Finset.mem_union.mp hx with hxB | hxC
          · exact (hcB hxB).elim
          · exact (hcC hxC).elim
      · have hmem : x ∈ (A ∪ C) ∪ {c} ↔ x ∈ (B ∪ C) ∪ {c} := by
          rw [hJoinSingletonEq]
        constructor
        · intro hx
          have hx' : x ∈ (A ∪ C) ∪ {c} := Finset.mem_union.mpr (Or.inl hx)
          have hy' : x ∈ (B ∪ C) ∪ {c} := hmem.mp hx'
          rcases Finset.mem_union.mp hy' with hy | hxc'
          · exact hy
          · exact (hxc (Finset.mem_singleton.mp hxc')).elim
        · intro hy
          have hy' : x ∈ (B ∪ C) ∪ {c} := Finset.mem_union.mpr (Or.inl hy)
          have hx' : x ∈ (A ∪ C) ∪ {c} := hmem.mpr hy'
          rcases Finset.mem_union.mp hx' with hx | hxc'
          · exact hx
          · exact (hxc (Finset.mem_singleton.mp hxc')).elim
    have hE : A ∪ C ∈ F := hc A hA C hC
    have hcE : c ∉ A ∪ C := by
      intro hx
      rcases Finset.mem_union.mp hx with hxA | hxC
      · exact hcA hxA
      · exact hcC hxC
    have hEsubMc : A ∪ C ⊆ Mc := hmaxc (A ∪ C) hE hcE
    have hEcF : (A ∪ C) ∪ {c} ∈ F := by
      rw [← hUnionD_A]
      exact hc A hA D hD
    have hdich :
        ((A ∪ C = C) ∧ (A ⊂ C ∨ B ⊂ C)) ∨
          (C ⊂ A ∪ C ∧ T ⊂ (A ∪ C) ∪ {c}) := by
      by_cases hEeqC : A ∪ C = C
      · left
        constructor
        · exact hEeqC
        · have hAsubC : A ⊆ C := by
            intro x hx
            have hxU : x ∈ A ∪ C := Finset.mem_union.mpr (Or.inl hx)
            rw [hEeqC] at hxU
            exact hxU
          have hBCeqC : B ∪ C = C := by
            rw [← hABeq]
            exact hEeqC
          have hBsubC : B ⊆ C := by
            intro x hx
            have hxU : x ∈ B ∪ C := Finset.mem_union.mpr (Or.inl hx)
            rw [hBCeqC] at hxU
            exact hxU
          by_cases hAstrict : A ⊂ C
          · exact Or.inl hAstrict
          · right
            have hAeqC : A = C := by
              by_contra hAne
              have hnCsubA : ¬ C ⊆ A := by
                intro hCsubA
                exact hAne (Finset.Subset.antisymm hAsubC hCsubA)
              exact hAstrict ⟨hAsubC, hnCsubA⟩
            have hBneC : B ≠ C := by
              intro hBeq
              exact hAB (hAeqC.trans hBeq.symm)
            have hnCsubB : ¬ C ⊆ B := by
              intro hCsubB
              exact hBneC (Finset.Subset.antisymm hBsubC hCsubB)
            exact ⟨hBsubC, hnCsubB⟩
      · right
        have hCsubU : C ⊆ A ∪ C := by
          intro x hx
          exact Finset.mem_union.mpr (Or.inr hx)
        have hCneU : C ≠ A ∪ C := by
          intro hCU
          exact hEeqC hCU.symm
        have hnUsubC : ¬ A ∪ C ⊆ C := by
          intro hUsubC
          exact hCneU (Finset.Subset.antisymm hCsubU hUsubC)
        have hCstrictU : C ⊂ A ∪ C := ⟨hCsubU, hnUsubC⟩
        have hDsubUc : D ⊆ (A ∪ C) ∪ {c} := by
          rw [hDeq]
          intro x hx
          rcases Finset.mem_union.mp hx with hxC | hxc
          · exact Finset.mem_union.mpr
              (Or.inl (Finset.mem_union.mpr (Or.inr hxC)))
          · exact Finset.mem_union.mpr (Or.inr hxc)
        have hTsubD' : T ⊆ D := (Finset.ssubset_iff_subset_ne.mp hTsubD).1
        have hTneD : T ≠ D := (Finset.ssubset_iff_subset_ne.mp hTsubD).2
        have hTsubUc : T ⊆ (A ∪ C) ∪ {c} :=
          fun x hx => hDsubUc (hTsubD' hx)
        have hTneUc : T ≠ (A ∪ C) ∪ {c} := by
          intro hTEq
          have hDsubT : D ⊆ T := by
            rw [hTEq]
            exact hDsubUc
          exact hTneD (Finset.Subset.antisymm hTsubD' hDsubT)
        have hnUcsubT : ¬ (A ∪ C) ∪ {c} ⊆ T := by
          intro hUcsubT
          exact hTneUc (Finset.Subset.antisymm hTsubUc hUcsubT)
        exact ⟨hCstrictU, ⟨hTsubUc, hnUcsubT⟩⟩
    refine ⟨A ∪ C, hE, hcE, hEsubMc, hEcF, rfl, hABeq.symm, hdich⟩
end D06
namespace D03
theorem private_confinement_forces_c_avoider_absorber_and_frequency_relation (F : Finset (Finset α)) (T M N P : Finset α) (a b c p : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hM : M ∈ F) (hN : N ∈ F) (hP : P ∈ F) (hMtr : M ∩ T = {a}) (hNtr : N ∩ T = {b}) (hPtr : P ∩ T = {a, b}) (hpP : p ∈ P) (hpnot : p ∉ M ∪ N) (hconf : ∀ A ∈ F, p ∈ A → A ∩ T ⊆ {a, b} → A = P) : (∀ A ∈ F, c ∉ A → A ⊆ P) ∧ P ∪ {c} ∈ F ∧ (F.filter (fun A => c ∉ A ∧ p ∈ A)).card = 1 ∧ (F.filter (fun A => c ∉ A)).card ≤ (F.filter (fun A => p ∉ A)).card + 1 := by
    have htrace_of_cfree : ∀ A : Finset α, c ∉ A → A ∩ T ⊆ {a, b} := by
      intro A hcA x hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxT⟩
      have hxc : x ≠ c := by
        intro hxc
        apply hcA
        rw [hxc] at hxA
        exact hxA
      rw [hTset] at hxT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with hxa | hxb | hxc'
      · rw [hxa]
        simp
      · rw [hxb]
        simp
      · exact False.elim (hxc hxc')
    have hcP : c ∉ P := by
      intro hcPmem
      have hcT : c ∈ T := by
        rw [hTset]
        simp
      have hcInter : c ∈ P ∩ T := Finset.mem_inter.mpr ⟨hcPmem, hcT⟩
      rw [hPtr] at hcInter
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcInter
      rcases hcInter with hca | hcb
      · exact hac hca.symm
      · exact hbc hcb.symm
    have haP : a ∈ P := by
      have haInter : a ∈ P ∩ T := by
        rw [hPtr]
        simp
      exact (Finset.mem_inter.mp haInter).1
    have hbP : b ∈ P := by
      have hbInter : b ∈ P ∩ T := by
        rw [hPtr]
        simp
      exact (Finset.mem_inter.mp hbInter).1
    have hAbsorb : ∀ A ∈ F, c ∉ A → A ⊆ P := by
      intro A hA hcA
      have hAP : A ∪ P ∈ F := hc A hA P hP
      have hpAP : p ∈ A ∪ P := Finset.mem_union.mpr (Or.inr hpP)
      have htraceAP : (A ∪ P) ∩ T ⊆ {a, b} := by
        apply htrace_of_cfree
        intro hcUnion
        rcases Finset.mem_union.mp hcUnion with hcA' | hcP'
        · exact hcA hcA'
        · exact hcP hcP'
      have hEq : A ∪ P = P := hconf (A ∪ P) hAP hpAP htraceAP
      intro x hx
      have hxUnion : x ∈ A ∪ P := Finset.mem_union.mpr (Or.inl hx)
      rw [hEq] at hxUnion
      exact hxUnion
    have hPT : P ∪ T ∈ F := hc P hP T hT
    have hUnionEq : P ∪ T = P ∪ {c} := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxP | hxT
        · exact Finset.mem_union.mpr (Or.inl hxP)
        · rw [hTset] at hxT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with hxa | hxb | hxc
          · rw [hxa]
            exact Finset.mem_union.mpr (Or.inl haP)
          · rw [hxb]
            exact Finset.mem_union.mpr (Or.inl hbP)
          · rw [hxc]
            exact Finset.mem_union.mpr (Or.inr (by simp))
      · intro hx
        rcases Finset.mem_union.mp hx with hxP | hxc
        · exact Finset.mem_union.mpr (Or.inl hxP)
        · have hxc' : x = c := by simpa using hxc
          rw [hxc']
          exact Finset.mem_union.mpr (Or.inr (by rw [hTset]; simp))
    have hUnit : P ∪ {c} ∈ F := by
      rw [← hUnionEq]
      exact hPT
    have hfilter_eq : F.filter (fun A => c ∉ A ∧ p ∈ A) = {P} := by
      ext A
      constructor
      · intro hA
        rw [Finset.mem_filter] at hA
        rcases hA with ⟨hAF, hcond⟩
        rcases hcond with ⟨hcA, hpA⟩
        have hEq : A = P := hconf A hAF hpA (htrace_of_cfree A hcA)
        rw [hEq]
        simp
      · intro hA
        rw [Finset.mem_singleton] at hA
        rw [hA]
        rw [Finset.mem_filter]
        exact ⟨hP, ⟨hcP, hpP⟩⟩
    have hUniqueCard : (F.filter (fun A => c ∉ A ∧ p ∈ A)).card = 1 := by
      rw [hfilter_eq]
      simp
    have hsub_filter : F.filter (fun A => c ∉ A) ⊆ insert P (F.filter (fun A => p ∉ A)) := by
      intro A hA
      rw [Finset.mem_filter] at hA
      rcases hA with ⟨hAF, hcA⟩
      by_cases hpA : p ∈ A
      · have hEq : A = P := hconf A hAF hpA (htrace_of_cfree A hcA)
        rw [hEq]
        exact Finset.mem_insert.mpr (Or.inl rfl)
      · exact Finset.mem_insert.mpr (Or.inr (by
          rw [Finset.mem_filter]
          exact ⟨hAF, hpA⟩))
    have hIneq : (F.filter (fun A => c ∉ A)).card ≤ (F.filter (fun A => p ∉ A)).card + 1 := by
      calc
        (F.filter (fun A => c ∉ A)).card ≤ (insert P (F.filter (fun A => p ∉ A))).card := Finset.card_le_card hsub_filter
        _ ≤ (F.filter (fun A => p ∉ A)).card + 1 := Finset.card_insert_le P (F.filter (fun A => p ∉ A))
    exact ⟨hAbsorb, hUnit, hUniqueCard, hIneq⟩
end D03
namespace D02
theorem co3_unique_private_cover_trace_subset (C M : Finset (Finset α)) (T : Finset α) (p : Finset α → α) (A0 D : Finset α) (hD : D ∈ C) (hcof : ∀ E ∈ C, ∃ A ∈ M, E ⊆ A) (hpriv : ∀ A ∈ M, p A ∉ A ∧ ∀ B ∈ M, B ≠ A → p A ∈ B) (hcont : ∀ A ∈ M, A ≠ A0 → p A ∈ D) : D ∩ T ⊆ A0 ∩ T := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxD, hxT⟩
    rcases hcof D hD with ⟨A, hAM, hDA⟩
    have hAeq : A = A0 := by
      by_contra hne
      have hpAD : p A ∈ D := hcont A hAM hne
      have hpAA : p A ∈ A := hDA hpAD
      exact (hpriv A hAM).1 hpAA
    have hxA : x ∈ A := hDA hxD
    have hxA0 : x ∈ A0 := by
      rw [← hAeq]
      exact hxA
    exact Finset.mem_inter.mpr ⟨hxA0, hxT⟩
end D02
namespace D01
theorem coincident_singleton_pair_unions_dual_pair_absorber_dichotomy (F : Finset (Finset α)) (T Ma Mb Mc Pab Pac : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hMa : Ma ∈ F) (hMb : Mb ∈ F) (hMc : Mc ∈ F) (hMatr : Ma ∩ T = {a}) (hMbtr : Mb ∩ T = {b}) (hMctr : Mc ∩ T = {c}) (hMamax : ∀ A ∈ F, A ∩ T = {a} → A ⊆ Ma) (hMbmax : ∀ A ∈ F, A ∩ T = {b} → A ⊆ Mb) (hMcmax : ∀ A ∈ F, A ∩ T = {c} → A ⊆ Mc) (hnotbMa : ¬ (Mb \ T) ⊆ (Ma \ T)) (hnotaMb : ¬ (Ma \ T) ⊆ (Mb \ T)) (hnotcMa : ¬ (Mc \ T) ⊆ (Ma \ T)) (hnotaMc : ¬ (Ma \ T) ⊆ (Mc \ T)) (hPab : Pab ∈ F) (hPabtr : Pab ∩ T = {a, b}) (hPabmax : ∀ Q ∈ F, Q ∩ T ⊆ {a, b} → Q ⊆ Pab) (hPac : Pac ∈ F) (hPactr : Pac ∩ T = {a, c}) (hPacmax : ∀ Q ∈ F, Q ∩ T ⊆ {a, c} → Q ⊆ Pac) (hXeq : (Ma \ T) ∪ (Mb \ T) = (Ma \ T) ∪ (Mc \ T)) : (∃ Q ∈ F, Q ∩ T = {a, b} ∧ Q ⊂ Pab) ∨ (∃ p ∈ Pab, (p ∉ (Ma ∪ Mb)) ∧ (∀ Q ∈ F, Q ∩ T ⊆ {a, b} → (p ∈ Q ↔ Q = Pab))) ∨ (∃ Q ∈ F, Q ∩ T = {a, c} ∧ Q ⊂ Pac) ∨ (∃ p ∈ Pac, (p ∉ (Ma ∪ Mc)) ∧ (∀ Q ∈ F, Q ∩ T ⊆ {a, c} → (p ∈ Q ↔ Q = Pac))) ∨ (Pab = Ma ∪ Mb ∧ Pac = Ma ∪ Mc ∧ (Pab ∪ Pac) ∈ F ∧ T ⊆ (Pab ∪ Pac) ∧ (Pab ∪ Pac) \ T = Pab \ T) := by
    have hDab := D08.maximal_pair_absorber_join_or_pair_submember_or_private_point F T Ma Mb Pab a b c hc hT hTset hab hac hbc hMa hMb hMatr hMbtr hMamax hMbmax hnotbMa hnotaMb hPab hPabtr hPabmax
    have hTset2 : T = {a, c, b} := by
      rw [hTset]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases hx with hxa | hxb | hxc
        · exact Or.inl hxa
        · exact Or.inr (Or.inr hxb)
        · exact Or.inr (Or.inl hxc)
      · intro hx
        rcases hx with hxa | hxc | hxb
        · exact Or.inl hxa
        · exact Or.inr (Or.inr hxc)
        · exact Or.inr (Or.inl hxb)
    have hDac := D08.maximal_pair_absorber_join_or_pair_submember_or_private_point F T Ma Mc Pac a c b hc hT hTset2 hac hab hbc.symm hMa hMc hMatr hMctr hMamax hMcmax hnotcMa hnotaMc hPac hPactr hPacmax
    obtain ⟨_, _, hAltAb⟩ := hDab
    obtain ⟨_, _, hAltAc⟩ := hDac
    rcases hAltAb with hEqab | hSubab | hPrivab
    · rcases hAltAc with hEqac | hSubac | hPrivac
      · have hUnionMem : Pab ∪ Pac ∈ F := hc Pab hPab Pac hPac
        have haPab : a ∈ Pab := by
          have haI : a ∈ Pab ∩ T := by
            rw [hPabtr]
            simp
          exact (Finset.mem_inter.mp haI).1
        have hbPab : b ∈ Pab := by
          have hbI : b ∈ Pab ∩ T := by
            rw [hPabtr]
            simp
          exact (Finset.mem_inter.mp hbI).1
        have hcPac : c ∈ Pac := by
          have hcI : c ∈ Pac ∩ T := by
            rw [hPactr]
            simp
          exact (Finset.mem_inter.mp hcI).1
        have hTsub : T ⊆ Pab ∪ Pac := by
          intro x hx
          have hx' : x = a ∨ x = b ∨ x = c := by
            rw [hTset] at hx
            simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
          rcases hx' with hxa | hxb | hxc
          · rw [hxa]
            exact Finset.mem_union.mpr (Or.inl haPab)
          · rw [hxb]
            exact Finset.mem_union.mpr (Or.inl hbPab)
          · rw [hxc]
            exact Finset.mem_union.mpr (Or.inr hcPac)
        have hOut : (Pab ∪ Pac) \ T = Pab \ T := by
          apply Finset.ext
          intro x
          constructor
          · intro hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxnotT⟩
            rcases Finset.mem_union.mp hxU with hxPab | hxPac
            · exact Finset.mem_sdiff.mpr ⟨hxPab, hxnotT⟩
            · rw [hEqac] at hxPac
              rcases Finset.mem_union.mp hxPac with hxMa | hxMc
              · have hxP : x ∈ Pab := by
                  rw [hEqab]
                  exact Finset.mem_union.mpr (Or.inl hxMa)
                exact Finset.mem_sdiff.mpr ⟨hxP, hxnotT⟩
              · have hxMcT : x ∈ Mc \ T := Finset.mem_sdiff.mpr ⟨hxMc, hxnotT⟩
                have hxR : x ∈ (Ma \ T) ∪ (Mc \ T) := Finset.mem_union.mpr (Or.inr hxMcT)
                have hxL : x ∈ (Ma \ T) ∪ (Mb \ T) := by
                  rw [hXeq]
                  exact hxR
                rcases Finset.mem_union.mp hxL with hxMaT | hxMbT
                · have hxMa' : x ∈ Ma := (Finset.mem_sdiff.mp hxMaT).1
                  have hxP : x ∈ Pab := by
                    rw [hEqab]
                    exact Finset.mem_union.mpr (Or.inl hxMa')
                  exact Finset.mem_sdiff.mpr ⟨hxP, hxnotT⟩
                · have hxMb' : x ∈ Mb := (Finset.mem_sdiff.mp hxMbT).1
                  have hxP : x ∈ Pab := by
                    rw [hEqab]
                    exact Finset.mem_union.mpr (Or.inr hxMb')
                  exact Finset.mem_sdiff.mpr ⟨hxP, hxnotT⟩
          · intro hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxPab, hxnotT⟩
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hxPab), hxnotT⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hEqab, hEqac, hUnionMem, hTsub, hOut⟩)))
      · exact Or.inr (Or.inr (Or.inl hSubac))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hPrivac)))
    · exact Or.inl hSubab
    · exact Or.inr (Or.inl hPrivab)
end D01
namespace D05
theorem minimal_upper_triple_member_unique_complementary_cross_union (F : Finset (Finset α)) (T U A B P : Finset α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hA : A ∈ F) (hAtrace : A ∩ T = P) (hPcard : P.card = 2) (hB : B ∈ F) (hBtrace : B ∩ T = T \ P) (hUeq : A ∪ B = U) (hTU : T ⊂ U) (hUmin : ∀ V ∈ F, T ⊂ V → U ⊆ V) (hbad : ¬ Winner F) : ∀ C ∈ F, C ∩ T = B ∩ T → A ∪ C = U → C = B := by
    intro C hC hCtrace hCunion
    by_contra hneCB
    have hPsubT : P ⊆ T := by
      rw [← hAtrace]
      exact Finset.inter_subset_right
    have hCtraceQ : C ∩ T = T \ P := by
      rw [hCtrace, hBtrace]
    obtain ⟨D, hD, hDtrace, hDunion, hDmax, hDcharge⟩ :=
      complementary_trace_fiber_maximal_member_charges_collisions_to_inside_A
        F T A B P hc hT hTcard hPsubT hPcard hA hAtrace hB hBtrace
    have hC0_exists : ∃ C0, C0 ∈ F ∧ C0 ∩ T = T \ P ∧ A ∪ C0 = A ∪ B ∧ C0 ≠ D := by
      by_cases hBD : B = D
      · refine ⟨C, hC, hCtraceQ, ?_, ?_⟩
        · exact hCunion.trans hUeq.symm
        · intro hCD
          exact hneCB (hCD.trans hBD.symm)
      · refine ⟨B, hB, hBtrace, rfl, hBD⟩
    obtain ⟨C0, hC0, hC0traceQ, hC0unionB, hC0neD⟩ := hC0_exists
    obtain ⟨hC0subD, hdiffSubset, hDmeet⟩ :=
      hDcharge C0 hC0 hC0traceQ hC0unionB hC0neD
    have hC0subD' : C0 ⊆ D :=
      (Finset.ssubset_iff_subset_ne.mp hC0subD).1
    have hsame : A ∪ D = A ∪ C0 := hDunion.trans hC0unionB.symm
    have hsplit :=
      complementary_singleton_union_collision_splits_full_trace_or_hits_pair_union
        F T A D C0 P hc hT hTcard hA hPsubT hPcard hAtrace hD hC0
        hDtrace hC0traceQ (fun h => hC0neD h.symm) hsame
    have hADU : A ∪ D = U := hDunion.trans hUeq
    have hUeqAT : U = A ∪ T := by
      rcases hsplit with hbranch | hbranch2
      · calc
          U = A ∪ D := hADU.symm
          _ = A ∪ T := hbranch
      · exfalso
        rcases hbranch2 with ⟨X, hX, Y, hY, hXsub, hYsub, hXtr, hYtr, hXY⟩
        have hXsubU : X ⊂ U := by
          rw [hADU] at hXsub
          exact hXsub
        have hYsubU : Y ⊂ U := by
          rw [hADU] at hYsub
          exact hYsub
        have hTsubX : T ⊆ X := by
          intro t ht
          have htinter : t ∈ X ∩ T := by
            rw [hXtr]
            exact ht
          exact (Finset.mem_inter.mp htinter).1
        have hTsubY : T ⊆ Y := by
          intro t ht
          have htinter : t ∈ Y ∩ T := by
            rw [hYtr]
            exact ht
          exact (Finset.mem_inter.mp htinter).1
        have hXT : X = T := by
          by_contra hneXT
          have hTX : T ⊂ X :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hTsubX, fun h => hneXT h.symm⟩
          have hUsubX := hUmin X hX hTX
          have hXsubU' : X ⊆ U := (Finset.ssubset_iff_subset_ne.mp hXsubU).1
          have hXeqU : X = U := Finset.Subset.antisymm hXsubU' hUsubX
          exact (Finset.ssubset_iff_subset_ne.mp hXsubU).2 hXeqU
        have hYT : Y = T := by
          by_contra hneYT
          have hTY : T ⊂ Y :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hTsubY, fun h => hneYT h.symm⟩
          have hUsubY := hUmin Y hY hTY
          have hYsubU' : Y ⊆ U := (Finset.ssubset_iff_subset_ne.mp hYsubU).1
          have hYeqU : Y = U := Finset.Subset.antisymm hYsubU' hUsubY
          exact (Finset.ssubset_iff_subset_ne.mp hYsubU).2 hYeqU
        have hXYU : X ∪ Y = U := hXY.trans hADU
        rw [hXT, hYT] at hXYU
        have hTT : T ∪ T = T := by
          ext z
          constructor
          · intro hz
            rcases Finset.mem_union.mp hz with hzT | hzT
            · exact hzT
            · exact hzT
          · intro hz
            exact Finset.mem_union.mpr (Or.inl hz)
        have hTUeq : T = U := hTT.symm.trans hXYU
        exact (Finset.ssubset_iff_subset_ne.mp hTU).2 hTUeq
    have hTsubU : T ⊆ U := by
      rw [hUeqAT]
      exact Finset.subset_union_right
    have hDsubU : D ⊆ U := by
      have h : D ⊆ A ∪ D := Finset.subset_union_right
      rw [hADU] at h
      exact h
    obtain ⟨y, hyDmeet⟩ := hDmeet
    have hyD : y ∈ D := (Finset.mem_inter.mp hyDmeet).1
    have hyAminus : y ∈ A \ T := (Finset.mem_inter.mp hyDmeet).2
    have hyNotT : y ∉ T := (Finset.mem_sdiff.mp hyAminus).2
    have hTDUT : T ⊂ D ∪ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, ?_⟩
      intro hEq
      have hyUnion : y ∈ D ∪ T := Finset.mem_union.mpr (Or.inl hyD)
      rw [← hEq] at hyUnion
      exact hyNotT hyUnion
    have hUsubDUT := hUmin (D ∪ T) (hc D hD T hT) hTDUT
    have hDUTsubU : D ∪ T ⊆ U := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzD | hzT
      · exact hDsubU hzD
      · exact hTsubU hzT
    have hDUTeqU : D ∪ T = U := Finset.Subset.antisymm hDUTsubU hUsubDUT
    have hAminusD : A \ T ⊆ D := by
      intro z hz
      have hzA : z ∈ A := (Finset.mem_sdiff.mp hz).1
      have hzNotT : z ∉ T := (Finset.mem_sdiff.mp hz).2
      have hzAT : z ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hzA)
      have hzU : z ∈ U := by
        rw [hUeqAT]
        exact hzAT
      have hzDUT : z ∈ D ∪ T := by
        rw [hDUTeqU]
        exact hzU
      rcases Finset.mem_union.mp hzDUT with hzD | hzT
      · exact hzD
      · exact False.elim (hzNotT hzT)
    by_cases hC0subT : C0 ⊆ T
    · have hC0inter : C0 ∩ T = C0 := by
        ext z
        constructor
        · intro hz
          exact (Finset.mem_inter.mp hz).1
        · intro hz
          exact Finset.mem_inter.mpr ⟨hz, hC0subT hz⟩
      have hC0eqQ : C0 = T \ P := hC0inter.symm.trans hC0traceQ
      have hQcard : (T \ P).card = 1 := by
        rw [Finset.card_sdiff]
        have hinter : P ∩ T = P := by
          ext z
          constructor
          · intro hz
            exact (Finset.mem_inter.mp hz).1
          · intro hz
            exact Finset.mem_inter.mpr ⟨hz, hPsubT hz⟩
        rw [hinter, hTcard, hPcard]
      have hC0card : C0.card = 1 := by
        rw [hC0eqQ, hQcard]
      rcases Finset.card_eq_one.mp hC0card with ⟨x, hxC0⟩
      have hsing : ({x} : Finset α) ∈ F := by
        rw [← hxC0]
        exact hC0
      exact hbad ⟨x, singleton_abundant F hc x hsing⟩
    · have hout : ∃ z, z ∈ C0 ∧ z ∉ T := by
        by_contra hnone
        apply hC0subT
        intro z hz
        by_contra hzT
        exact hnone ⟨z, hz, hzT⟩
      obtain ⟨z, hzC0, hzNotT⟩ := hout
      have hTC0T : T ⊂ C0 ∪ T := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, ?_⟩
        intro hEq
        have hzUnion : z ∈ C0 ∪ T := Finset.mem_union.mpr (Or.inl hzC0)
        rw [← hEq] at hzUnion
        exact hzNotT hzUnion
      have hUsubC0T := hUmin (C0 ∪ T) (hc C0 hC0 T hT) hTC0T
      have hC0subU : C0 ⊆ U := Finset.Subset.trans hC0subD' hDsubU
      have hC0TsubU : C0 ∪ T ⊆ U := by
        intro w hw
        rcases Finset.mem_union.mp hw with hwC0 | hwT
        · exact hC0subU hwC0
        · exact hTsubU hwT
      have hC0TeqU : C0 ∪ T = U := Finset.Subset.antisymm hC0TsubU hUsubC0T
      have hAminusC0 : A \ T ⊆ C0 := by
        intro w hw
        have hwA : w ∈ A := (Finset.mem_sdiff.mp hw).1
        have hwNotT : w ∉ T := (Finset.mem_sdiff.mp hw).2
        have hwAT : w ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hwA)
        have hwU : w ∈ U := by
          rw [hUeqAT]
          exact hwAT
        have hwC0T : w ∈ C0 ∪ T := by
          rw [hC0TeqU]
          exact hwU
        rcases Finset.mem_union.mp hwC0T with hwC0 | hwT
        · exact hwC0
        · exact False.elim (hwNotT hwT)
      have hDsubC0 : D ⊆ C0 := by
        intro w hwD
        by_cases hwC0 : w ∈ C0
        · exact hwC0
        · have hwDiff : w ∈ D \ C0 := Finset.mem_sdiff.mpr ⟨hwD, hwC0⟩
          have hwAminus : w ∈ A \ T := hdiffSubset hwDiff
          have hwC0' : w ∈ C0 := hAminusC0 hwAminus
          exact False.elim (hwC0 hwC0')
      have hDC0eq : D = C0 := Finset.Subset.antisymm hDsubC0 hC0subD'
      exact hC0neD hDC0eq.symm
end D05
namespace D08
theorem maximal_pair_trace_submember_absorbs_singleton_joins (F : Finset (Finset α)) (T M N P Q : Finset α) (a b : α) (hc : UC F) (hM : M ∈ F) (hN : N ∈ F) (hQ : Q ∈ F) (hMtr : M ∩ T = {a}) (hNtr : N ∩ T = {b}) (hQtr : Q ∩ T = {a, b}) (hQsubP : Q ⊂ P) (hMsubP : M ⊆ P) (hNsubP : N ⊆ P) (hQmax : ∀ R ∈ F, R ∩ T = {a, b} → Q ⊂ R → R ⊆ P → R = P) : (Q ∪ M ∪ N) ∈ F ∧ (Q ∪ M ∪ N) ∩ T = {a, b} ∧ (Q ∪ M ∪ N = Q ∨ Q ∪ M ∪ N = P) := by
    have hQM : Q ∪ M ∈ F := hc Q hQ M hM
    have hR : (Q ∪ M ∪ N) ∈ F := hc (Q ∪ M) hQM N hN
    have hRtr : (Q ∪ M ∪ N) ∩ T = {a, b} := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_inter] at hx
        rcases hx with ⟨hxU, hxT⟩
        rcases Finset.mem_union.mp hxU with hxQM | hxN
        · rcases Finset.mem_union.mp hxQM with hxQ | hxM
          · have hxQT : x ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hxQ, hxT⟩
            rw [hQtr] at hxQT
            exact hxQT
          · have hxMT : x ∈ M ∩ T := Finset.mem_inter.mpr ⟨hxM, hxT⟩
            rw [hMtr] at hxMT
            rw [Finset.mem_singleton] at hxMT
            rw [hxMT]
            exact Finset.mem_insert.mpr (Or.inl rfl)
        · have hxNT : x ∈ N ∩ T := Finset.mem_inter.mpr ⟨hxN, hxT⟩
          rw [hNtr] at hxNT
          rw [Finset.mem_singleton] at hxNT
          rw [hxNT]
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
      · intro hx
        have hxQT : x ∈ Q ∩ T := by
          rw [hQtr]
          exact hx
        rcases Finset.mem_inter.mp hxQT with ⟨hxQ, hxT⟩
        have hxQ_or_M : x ∈ Q ∪ M := Finset.mem_union.mpr (Or.inl hxQ)
        have hxU : x ∈ Q ∪ M ∪ N := Finset.mem_union.mpr (Or.inl hxQ_or_M)
        exact Finset.mem_inter.mpr ⟨hxU, hxT⟩
    have hQsubPset : Q ⊆ P := (Finset.ssubset_iff_subset_ne.mp hQsubP).1
    have hQsubR : Q ⊆ Q ∪ M ∪ N := by
      intro x hx
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))
    have hQMsubP : Q ∪ M ⊆ P := Finset.union_subset hQsubPset hMsubP
    have hRsubP : Q ∪ M ∪ N ⊆ P := Finset.union_subset hQMsubP hNsubP
    have hdich : Q ∪ M ∪ N = Q ∨ Q ∪ M ∪ N = P := by
      by_cases hcase : Q ∪ M ∪ N = Q
      · exact Or.inl hcase
      · have hQneR : Q ≠ Q ∪ M ∪ N := by
          intro heq
          apply hcase
          exact heq.symm
        have hQstrict : Q ⊂ Q ∪ M ∪ N := Finset.ssubset_iff_subset_ne.mpr ⟨hQsubR, hQneR⟩
        exact Or.inr (hQmax (Q ∪ M ∪ N) hR hRtr hQstrict hRsubP)
    exact ⟨hR, hRtr, hdich⟩
end D08
namespace D10
theorem nonerasable_split_z_member_erasure_missing_below_double_deletion (F : Finset (Finset α)) (T M A B : Finset α) (u x w z : α) (hc : UC F) (hdom : ∀ C ∈ F, u ∈ C → x ∈ C) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (huM : u ∈ M) (hTM : T ⊆ M) (hQmem : M.erase w ∈ F) (hP0mem : (M.erase w).erase z ∈ F) (hQdel : (M.erase w).erase u ∈ F) (hP0del : ((M.erase w).erase z).erase u ∈ F) (hA : A ∈ F) (hB : B ∈ F) (hAtrace : A ∩ T = {x}) (hBtrace : B ∩ T = {z}) (hAB : A ∪ B = M.erase w) (hAdel : A.erase u ∉ F) (hcount : (F.filter (fun C : Finset α => x ∈ C ∧ u ∈ C ∧ C.erase u ∈ F ∧ w ∉ C)).card = 2) (hP0irr : ∀ C ∈ F, ∀ D ∈ F, C ∪ D = (M.erase w).erase z → C = (M.erase w).erase z ∨ D = (M.erase w).erase z) : B ⊆ insert z ((M.erase w).erase z) ∧ B.erase z ∉ F := by
    have hxT : x ∈ T := by
      rw [hTset]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    have hwT : w ∈ T := by
      rw [hTset]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
    have hzT : z ∈ T := by
      rw [hTset]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))
    have hzB : z ∈ B := by
      have hzInter : z ∈ B ∩ T := by
        rw [hBtrace]
        exact Finset.mem_singleton.mpr rfl
      exact (Finset.mem_inter.mp hzInter).1
    have hznotA : z ∉ A := by
      intro hzA
      have hzInter : z ∈ A ∩ T := Finset.mem_inter.mpr ⟨hzA, hzT⟩
      rw [hAtrace] at hzInter
      have hzx : z = x := Finset.mem_singleton.mp hzInter
      exact hxz hzx.symm
    have hxnotB : x ∉ B := by
      intro hxB
      have hxInter : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hxT⟩
      rw [hBtrace] at hxInter
      have hxzeq : x = z := Finset.mem_singleton.mp hxInter
      exact hxz hxzeq
    have hBsubset : B ⊆ insert z ((M.erase w).erase z) := by
      intro y hyB
      have hyQ : y ∈ M.erase w := by
        have hyAB : y ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hyB)
        rw [hAB] at hyAB
        exact hyAB
      by_cases hyz : y = z
      · rw [hyz]
        exact Finset.mem_insert.mpr (Or.inl rfl)
      · have hyP0 : y ∈ (M.erase w).erase z := Finset.mem_erase.mpr ⟨hyz, hyQ⟩
        exact Finset.mem_insert.mpr (Or.inr hyP0)
    have hBdelnot : B.erase z ∉ F := by
      intro hBdel
      have hunion : A ∪ B.erase z = (M.erase w).erase z := by
        ext y
        constructor
        · intro hy
          rcases Finset.mem_union.mp hy with hyA | hyBdel'
          · have hyAB : y ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hyA)
            have hyQ : y ∈ M.erase w := by
              rw [hAB] at hyAB
              exact hyAB
            have hyz : y ≠ z := by
              intro hyeq
              rw [hyeq] at hyA
              exact hznotA hyA
            exact Finset.mem_erase.mpr ⟨hyz, hyQ⟩
          · have hpair := Finset.mem_erase.mp hyBdel'
            have hyz : y ≠ z := hpair.1
            have hyB : y ∈ B := hpair.2
            have hyAB : y ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hyB)
            have hyQ : y ∈ M.erase w := by
              rw [hAB] at hyAB
              exact hyAB
            exact Finset.mem_erase.mpr ⟨hyz, hyQ⟩
        · intro hy
          have hpair := Finset.mem_erase.mp hy
          have hyz : y ≠ z := hpair.1
          have hyQ : y ∈ M.erase w := hpair.2
          have hyAB : y ∈ A ∪ B := by
            rw [hAB]
            exact hyQ
          rcases Finset.mem_union.mp hyAB with hyA | hyB
          · exact Finset.mem_union.mpr (Or.inl hyA)
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hyz, hyB⟩))
      have hsplit := hP0irr A hA (B.erase z) hBdel hunion
      rcases hsplit with hAeq | hBeq
      · rw [hAeq] at hAdel
        exact hAdel hP0del
      · have huw : u ≠ w := by
          intro huw
          apply huT
          rw [huw]
          exact hwT
        have huz : u ≠ z := by
          intro huz
          apply huT
          rw [huz]
          exact hzT
        have huQ : u ∈ M.erase w := Finset.mem_erase.mpr ⟨huw, huM⟩
        have huP0 : u ∈ (M.erase w).erase z := Finset.mem_erase.mpr ⟨huz, huQ⟩
        have huBdel : u ∈ B.erase z := by
          rw [hBeq]
          exact huP0
        have huB : u ∈ B := (Finset.mem_erase.mp huBdel).2
        exact hxnotB (hdom B hB huB)
    exact ⟨hBsubset, hBdelnot⟩
end D10
namespace D02
theorem trace_cover_full_member_and_unique_private_miss_bound (C M : Finset (Finset α)) (U T : Finset α) (p : Finset α → α) (hsubU : ∀ D ∈ C, D ⊆ U) (hTU : T ⊆ U) (hTcard : T.card = 3) (hno_pair : ∀ D ∈ C, (D ∩ T).card ≠ 2) (hMsub : M ⊆ C) (hMcard : 2 ≤ M.card) (hcof : ∀ D ∈ C, ∃ A ∈ M, D ⊆ A) (hpriv : ∀ A ∈ M, p A ∉ A ∧ ∀ B ∈ M, B ≠ A → p A ∈ B) (hmaj : ∀ x ∈ U, C.card < 2 * (C.filter (fun D => x ∈ D)).card) : (∃ A ∈ M, T ⊆ A) ∧ (∀ A ∈ M, T ⊆ A → (∀ B ∈ M, T ⊆ B → B = A) → p A ∉ T ∧ 2 * (C.filter (fun D => D ∩ T = T)).card < C.card) := by
    constructor
    · have hT3 := Finset.card_eq_three.mp hTcard
      rcases hT3 with ⟨a, b, c, hab, hac, hbc, hTset⟩
      have haT : a ∈ T := by rw [hTset]; simp
      have hbT : b ∈ T := by rw [hTset]; simp
      have hcT : c ∈ T := by rw [hTset]; simp
      have hDexists : ∃ D ∈ C, T ⊆ D := by
        by_contra hnoFull
        let Fa := C.filter (fun D => a ∈ D)
        let Fb := C.filter (fun D => b ∈ D)
        let Fc := C.filter (fun D => c ∈ D)
        have hno_ab : ∀ D ∈ C, a ∈ D → b ∈ D → False := by
          intro D hDC haD hbD
          by_cases hcD : c ∈ D
          · apply hnoFull
            refine ⟨D, hDC, ?_⟩
            intro x hxT
            rw [hTset] at hxT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
            rcases hxT with rfl | rfl | rfl
            · exact haD
            · exact hbD
            · exact hcD
          · have hinter : D ∩ T = ({a, b} : Finset α) := by
              ext x
              constructor
              · intro hx
                rcases Finset.mem_inter.mp hx with ⟨hxD, hxT⟩
                rw [hTset] at hxT
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
                rcases hxT with rfl | rfl | rfl
                · simp
                · simp
                · contradiction
              · intro hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨haD, by rw [hTset]; simp⟩
                · exact Finset.mem_inter.mpr ⟨hbD, by rw [hTset]; simp⟩
            have hcard2 : (D ∩ T).card = 2 := by
              rw [hinter]
              exact Finset.card_pair hab
            exact hno_pair D hDC hcard2
        have hno_ac : ∀ D ∈ C, a ∈ D → c ∈ D → False := by
          intro D hDC haD hcD
          by_cases hbD : b ∈ D
          · apply hnoFull
            refine ⟨D, hDC, ?_⟩
            intro x hxT
            rw [hTset] at hxT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
            rcases hxT with rfl | rfl | rfl
            · exact haD
            · exact hbD
            · exact hcD
          · have hinter : D ∩ T = ({a, c} : Finset α) := by
              ext x
              constructor
              · intro hx
                rcases Finset.mem_inter.mp hx with ⟨hxD, hxT⟩
                rw [hTset] at hxT
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
                rcases hxT with rfl | rfl | rfl
                · simp
                · contradiction
                · simp
              · intro hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨haD, by rw [hTset]; simp⟩
                · exact Finset.mem_inter.mpr ⟨hcD, by rw [hTset]; simp⟩
            have hcard2 : (D ∩ T).card = 2 := by
              rw [hinter]
              exact Finset.card_pair hac
            exact hno_pair D hDC hcard2
        have hno_bc : ∀ D ∈ C, b ∈ D → c ∈ D → False := by
          intro D hDC hbD hcD
          by_cases haD : a ∈ D
          · apply hnoFull
            refine ⟨D, hDC, ?_⟩
            intro x hxT
            rw [hTset] at hxT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
            rcases hxT with rfl | rfl | rfl
            · exact haD
            · exact hbD
            · exact hcD
          · have hinter : D ∩ T = ({b, c} : Finset α) := by
              ext x
              constructor
              · intro hx
                rcases Finset.mem_inter.mp hx with ⟨hxD, hxT⟩
                rw [hTset] at hxT
                simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
                rcases hxT with rfl | rfl | rfl
                · contradiction
                · simp
                · simp
              · intro hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨hbD, by rw [hTset]; simp⟩
                · exact Finset.mem_inter.mpr ⟨hcD, by rw [hTset]; simp⟩
            have hcard2 : (D ∩ T).card = 2 := by
              rw [hinter]
              exact Finset.card_pair hbc
            exact hno_pair D hDC hcard2
        have hdis_ab : Disjoint Fa Fb := by
          refine Finset.disjoint_left.mpr ?_
          intro D hDa hDb
          exact hno_ab D (Finset.mem_filter.mp hDa).1 (Finset.mem_filter.mp hDa).2 (Finset.mem_filter.mp hDb).2
        have hdis_abc : Disjoint (Fa ∪ Fb) Fc := by
          refine Finset.disjoint_left.mpr ?_
          intro D hDab hDc
          rcases Finset.mem_union.mp hDab with hDa | hDb
          · exact hno_ac D (Finset.mem_filter.mp hDa).1 (Finset.mem_filter.mp hDa).2 (Finset.mem_filter.mp hDc).2
          · exact hno_bc D (Finset.mem_filter.mp hDb).1 (Finset.mem_filter.mp hDb).2 (Finset.mem_filter.mp hDc).2
        have hsubUnion : ((Fa ∪ Fb) ∪ Fc) ⊆ C := by
          intro D hD
          rcases Finset.mem_union.mp hD with hDab | hDc
          · rcases Finset.mem_union.mp hDab with hDa | hDb
            · exact (Finset.mem_filter.mp hDa).1
            · exact (Finset.mem_filter.mp hDb).1
          · exact (Finset.mem_filter.mp hDc).1
        have hcard1 : (Fa ∪ Fb).card = Fa.card + Fb.card := Finset.card_union_of_disjoint hdis_ab
        have hcard2 : ((Fa ∪ Fb) ∪ Fc).card = (Fa ∪ Fb).card + Fc.card := Finset.card_union_of_disjoint hdis_abc
        have hle : ((Fa ∪ Fb) ∪ Fc).card ≤ C.card := Finset.card_le_card hsubUnion
        have hma : C.card < 2 * Fa.card := hmaj a (hTU haT)
        have hmb : C.card < 2 * Fb.card := hmaj b (hTU hbT)
        have hmc : C.card < 2 * Fc.card := hmaj c (hTU hcT)
        omega
      rcases hDexists with ⟨D, hDC, hTD⟩
      rcases hcof D hDC with ⟨A, hAM, hDA⟩
      exact ⟨A, hAM, hTD.trans hDA⟩
    · intro A hAM hAT hAuniq
      constructor
      · intro hpT
        exact (hpriv A hAM).1 (hAT hpT)
      · have hpAU : p A ∈ U := by
          have h1lt : 1 < M.card := by omega
          rcases Finset.one_lt_card.mp h1lt with ⟨B1, hB1, B2, hB2, hB1B2⟩
          have hex : ∃ B ∈ M, B ≠ A := by
            by_cases hB1A : B1 = A
            · refine ⟨B2, hB2, ?_⟩
              intro hB2A
              exact hB1B2 (hB1A.trans hB2A.symm)
            · exact ⟨B1, hB1, hB1A⟩
          rcases hex with ⟨B, hBM, hBA⟩
          have hpB : p A ∈ B := (hpriv A hAM).2 B hBM hBA
          have hBC : B ∈ C := hMsub hBM
          exact hsubU B hBC hpB
        let K := C.filter (fun D => D ∩ T = T)
        let Pset := C.filter (fun D => p A ∈ D)
        let Rset := C.filter (fun D => p A ∉ D)
        have hKsubR : K ⊆ Rset := by
          intro D hDK
          have hDC : D ∈ C := (Finset.mem_filter.mp hDK).1
          have htrace : D ∩ T = T := (Finset.mem_filter.mp hDK).2
          have hTD : T ⊆ D := by
            intro x hxT
            have hxInter : x ∈ D ∩ T := by rw [htrace]; exact hxT
            exact (Finset.mem_inter.mp hxInter).1
          rcases hcof D hDC with ⟨B, hBM, hDB⟩
          have hTB : T ⊆ B := hTD.trans hDB
          have hBA : B = A := hAuniq B hBM hTB
          have hDA : D ⊆ A := by
            intro x hxD
            have hxB : x ∈ B := hDB hxD
            rw [hBA] at hxB
            exact hxB
          refine Finset.mem_filter.mpr ⟨hDC, ?_⟩
          intro hpD
          have hpA : p A ∈ A := hDA hpD
          exact (hpriv A hAM).1 hpA
        have hKle : K.card ≤ Rset.card := Finset.card_le_card hKsubR
        have hdisPR : Disjoint Pset Rset := by
          refine Finset.disjoint_left.mpr ?_
          intro D hDP hDR
          exact (Finset.mem_filter.mp hDR).2 (Finset.mem_filter.mp hDP).2
        have hunionPR : Pset ∪ Rset = C := by
          ext D
          constructor
          · intro hD
            rcases Finset.mem_union.mp hD with hDP | hDR
            · exact (Finset.mem_filter.mp hDP).1
            · exact (Finset.mem_filter.mp hDR).1
          · intro hDC
            by_cases hpD : p A ∈ D
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hDC, hpD⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hDC, hpD⟩))
        have hcardPR : Pset.card + Rset.card = C.card := by
          rw [← Finset.card_union_of_disjoint hdisPR, hunionPR]
        have hmajp : C.card < 2 * Pset.card := hmaj (p A) hpAU
        change 2 * K.card < C.card
        omega
end D02
namespace D01
theorem third_pair_absorber_common_union_or_full_trace_growth (F : Finset (Finset α)) (T Ma Mb Mc Pab Pac Pbc : Finset α) (a b c : α) (hc : UC F) (hTset : T = {a, b, c}) (hMa : Ma ∈ F) (hMb : Mb ∈ F) (hMc : Mc ∈ F) (hMatr : Ma ∩ T = {a}) (hMbtr : Mb ∩ T = {b}) (hMctr : Mc ∩ T = {c}) (hPab : Pab = Ma ∪ Mb) (hPac : Pac = Ma ∪ Mc) (hPbc : Pbc ∈ F) (hPbcMax : ∀ Q ∈ F, Q ∩ T ⊆ {b, c} → Q ⊆ Pbc) (hXeq : (Ma \ T) ∪ (Mb \ T) = (Ma \ T) ∪ (Mc \ T)) : (Pbc ∪ Ma = Pab ∪ Pac) ∨ (∃ C ∈ F, T ⊆ C ∧ Pab ∪ Pac ⊂ C) := by
    have hPabmem : Pab ∈ F := by
      rw [hPab]
      exact hc Ma hMa Mb hMb
    have hPacmem : Pac ∈ F := by
      rw [hPac]
      exact hc Ma hMa Mc hMc
    have ha_inter : a ∈ Ma ∩ T := by
      rw [hMatr]
      simp
    have haMa : a ∈ Ma := (Finset.mem_inter.mp ha_inter).1
    have hb_inter : b ∈ Mb ∩ T := by
      rw [hMbtr]
      simp
    have hbMb : b ∈ Mb := (Finset.mem_inter.mp hb_inter).1
    have hc_inter : c ∈ Mc ∩ T := by
      rw [hMctr]
      simp
    have hcMc : c ∈ Mc := (Finset.mem_inter.mp hc_inter).1
    have hMbTrace : Mb ∩ T ⊆ ({b, c} : Finset α) := by
      rw [hMbtr]
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst x
      simp
    have hMcTrace : Mc ∩ T ⊆ ({b, c} : Finset α) := by
      rw [hMctr]
      intro x hx
      simp only [Finset.mem_singleton] at hx
      subst x
      simp
    have hMbSub : Mb ⊆ Pbc := hPbcMax Mb hMb hMbTrace
    have hMcSub : Mc ⊆ Pbc := hPbcMax Mc hMc hMcTrace
    have hUsub : Pab ∪ Pac ⊆ Pbc ∪ Ma := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxab | hxac
      · rw [hPab] at hxab
        rcases Finset.mem_union.mp hxab with hxMa | hxMb
        · exact Finset.mem_union.mpr (Or.inr hxMa)
        · exact Finset.mem_union.mpr (Or.inl (hMbSub hxMb))
      · rw [hPac] at hxac
        rcases Finset.mem_union.mp hxac with hxMa | hxMc
        · exact Finset.mem_union.mpr (Or.inr hxMa)
        · exact Finset.mem_union.mpr (Or.inl (hMcSub hxMc))
    have hCmem : Pbc ∪ Ma ∈ F := hc Pbc hPbc Ma hMa
    have hTsubC : T ⊆ Pbc ∪ Ma := by
      intro x hx
      rw [hTset] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxa | hxbc
      · rw [hxa]
        exact Finset.mem_union.mpr (Or.inr haMa)
      · rcases hxbc with hxb | hxc
        · rw [hxb]
          exact Finset.mem_union.mpr (Or.inl (hMbSub hbMb))
        · rw [hxc]
          exact Finset.mem_union.mpr (Or.inl (hMcSub hcMc))
    by_cases hEq : Pbc ∪ Ma = Pab ∪ Pac
    · exact Or.inl hEq
    · refine Or.inr ⟨Pbc ∪ Ma, hCmem, hTsubC, ?_⟩
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hUsub, fun h => hEq h.symm⟩
end D01
namespace D05
theorem maximal_complementary_collision_singleton_overlap_forces_unit_full_trace_gap (F : Finset (Finset α)) (T A B C P : Finset α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hP : P ⊆ T) (hPcard : P.card = 2) (hA : A ∈ F) (hAtrace : A ∩ T = P) (hB : B ∈ F) (hBtrace : B ∩ T = T \ P) (hmax : ∀ D ∈ F, D ∩ T = T \ P → A ∪ D = A ∪ B → D ⊆ B) (hC : C ∈ F) (hCtrace : C ∩ T = T \ P) (hCne : C ≠ B) (hsame : A ∪ C = A ∪ B) (hsingle : (B ∩ (A \ T)).card = 1) : ∃ y : α, y ∈ A \ T ∧ y ∈ B ∧ C = B.erase y ∧ C ∪ T ∈ F ∧ B ∪ T ∈ F ∧ A ∪ B ∈ F ∧ C ∪ T ⊂ B ∪ T ∧ (B ∪ T) \ (C ∪ T) = {y} ∧ B ∪ T ⊆ A ∪ B ∧ (A \ T ⊆ B → A ∪ B = B ∪ T) := by
    obtain ⟨B1, hB1F, hB1trace, hB1union, hB1max, hB1charge⟩ :=
      complementary_trace_fiber_maximal_member_charges_collisions_to_inside_A
        F T A C P hc hT hTcard hP hPcard hA hAtrace hC hCtrace
    have hB1unionB : A ∪ B1 = A ∪ B := hB1union.trans hsame
    have hB1subB : B1 ⊆ B := hmax B1 hB1F hB1trace hB1unionB
    have hBsubB1 : B ⊆ B1 := hB1max B hB hBtrace hsame.symm
    have hB1eqB : B1 = B := Finset.Subset.antisymm hB1subB hBsubB1
    have hCneB1 : C ≠ B1 := by
      intro hCB1
      exact hCne (hCB1.trans hB1eqB)
    obtain ⟨hCsubB1, hdiffSubset1, _⟩ :=
      hB1charge C hC hCtrace rfl hCneB1
    rw [hB1eqB] at hCsubB1 hdiffSubset1
    have hCsubB : C ⊂ B := hCsubB1
    have hdiffSubset : B \ C ⊆ A \ T := hdiffSubset1
    obtain ⟨y, hySingleton⟩ := Finset.card_eq_one.mp hsingle
    have hyIn : y ∈ B ∩ (A \ T) := by
      rw [hySingleton]
      simp
    have hyB : y ∈ B := (Finset.mem_inter.mp hyIn).1
    have hyAminus : y ∈ A \ T := (Finset.mem_inter.mp hyIn).2
    have hyAT : y ∈ A ∧ y ∉ T := Finset.mem_sdiff.mp hyAminus
    obtain ⟨z0, hz0B, hCsubEraseZ⟩ :=
      Finset.ssubset_iff_exists_subset_erase.mp hCsubB
    have hCsubsetB : C ⊆ B :=
      hCsubEraseZ.trans (Finset.erase_subset z0 B)
    have hz0notC : z0 ∉ C := by
      intro hz0C
      have hmem := hCsubEraseZ hz0C
      exact (Finset.mem_erase.mp hmem).1 rfl
    have hBCsubSingleton : B \ C ⊆ ({y} : Finset α) := by
      intro z hz
      have hzParts := Finset.mem_sdiff.mp hz
      have hzAminus : z ∈ A \ T := hdiffSubset hz
      have hzInter : z ∈ B ∩ (A \ T) :=
        Finset.mem_inter.mpr ⟨hzParts.1, hzAminus⟩
      rw [hySingleton] at hzInter
      exact hzInter
    have hz0BC : z0 ∈ B \ C :=
      Finset.mem_sdiff.mpr ⟨hz0B, hz0notC⟩
    have hz0Singleton : z0 ∈ ({y} : Finset α) := hBCsubSingleton hz0BC
    have hz0eqY : z0 = y := by
      simpa using hz0Singleton
    have hyNotC : y ∉ C := by
      rw [hz0eqY] at hz0notC
      exact hz0notC
    have hCeq : C = B.erase y := by
      ext z
      constructor
      · intro hzC
        have hzB : z ∈ B := hCsubsetB hzC
        have hzney : z ≠ y := by
          intro hzy
          rw [hzy] at hzC
          exact hyNotC hzC
        exact Finset.mem_erase.mpr ⟨hzney, hzB⟩
      · intro hz
        have hzParts := Finset.mem_erase.mp hz
        have hzB : z ∈ B := hzParts.2
        have hzney : z ≠ y := hzParts.1
        by_contra hznotC
        have hzBC : z ∈ B \ C :=
          Finset.mem_sdiff.mpr ⟨hzB, hznotC⟩
        have hzSingleton : z ∈ ({y} : Finset α) := hBCsubSingleton hzBC
        have hzy : z = y := by
          simpa using hzSingleton
        exact hzney hzy
    have hCTmem : C ∪ T ∈ F := hc C hC T hT
    have hBTmem : B ∪ T ∈ F := hc B hB T hT
    have hABmem : A ∪ B ∈ F := hc A hA B hB
    have hCTsubBT : C ∪ T ⊆ B ∪ T := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzC | hzT
      · exact Finset.mem_union.mpr (Or.inl (hCsubsetB hzC))
      · exact Finset.mem_union.mpr (Or.inr hzT)
    have hneUnion : C ∪ T ≠ B ∪ T := by
      intro heq
      have hyBT : y ∈ B ∪ T :=
        Finset.mem_union.mpr (Or.inl hyB)
      rw [← heq] at hyBT
      rcases Finset.mem_union.mp hyBT with hyC | hyT
      · exact hyNotC hyC
      · exact hyAT.2 hyT
    have hCTssubBT : C ∪ T ⊂ B ∪ T :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hCTsubBT, hneUnion⟩
    have hdiffUnion : (B ∪ T) \ (C ∪ T) = {y} := by
      ext z
      constructor
      · intro hz
        have hzParts := Finset.mem_sdiff.mp hz
        have hzBT := hzParts.1
        have hznotCT := hzParts.2
        have hznotT : z ∉ T := by
          intro hzT
          exact hznotCT (Finset.mem_union.mpr (Or.inr hzT))
        have hznotC : z ∉ C := by
          intro hzC
          exact hznotCT (Finset.mem_union.mpr (Or.inl hzC))
        have hzB : z ∈ B := by
          rcases Finset.mem_union.mp hzBT with hzB | hzT
          · exact hzB
          · exact False.elim (hznotT hzT)
        have hzBC : z ∈ B \ C :=
          Finset.mem_sdiff.mpr ⟨hzB, hznotC⟩
        exact hBCsubSingleton hzBC
      · intro hz
        have hzy : z = y := by
          simpa using hz
        rw [hzy]
        refine Finset.mem_sdiff.mpr
          ⟨Finset.mem_union.mpr (Or.inl hyB), ?_⟩
        intro hyCT
        rcases Finset.mem_union.mp hyCT with hyC | hyT
        · exact hyNotC hyC
        · exact hyAT.2 hyT
    have hBsubAB : B ⊆ A ∪ B := Finset.subset_union_right
    have hTsubAB : T ⊆ A ∪ B := by
      intro z hzT
      by_cases hzP : z ∈ P
      · have hzAinter : z ∈ A ∩ T := by
          rw [hAtrace]
          exact hzP
        exact Finset.mem_union.mpr
          (Or.inl (Finset.mem_inter.mp hzAinter).1)
      · have hzSdiff : z ∈ T \ P :=
          Finset.mem_sdiff.mpr ⟨hzT, hzP⟩
        have hzBTrace : z ∈ B ∩ T := by
          rw [hBtrace]
          exact hzSdiff
        exact Finset.mem_union.mpr
          (Or.inr (Finset.mem_inter.mp hzBTrace).1)
    have hBTsubAB : B ∪ T ⊆ A ∪ B :=
      Finset.union_subset hBsubAB hTsubAB
    have habs : A \ T ⊆ B → A ∪ B = B ∪ T := by
      intro hAminusSubB
      apply Finset.Subset.antisymm
      · apply Finset.union_subset
        · intro z hzA
          by_cases hzT : z ∈ T
          · exact Finset.mem_union.mpr (Or.inr hzT)
          · have hzAminus : z ∈ A \ T :=
              Finset.mem_sdiff.mpr ⟨hzA, hzT⟩
            exact Finset.mem_union.mpr
              (Or.inl (hAminusSubB hzAminus))
        · exact Finset.subset_union_left
      · exact hBTsubAB
    refine ⟨y, hyAminus, hyB, hCeq, hCTmem, hBTmem, hABmem,
      hCTssubBT, hdiffUnion, hBTsubAB, habs⟩
end D05
namespace D08
theorem pair_trace_cover_charges_subtrace_member_to_block (F : Finset (Finset α)) (T P Q : Finset α) (a b : α) (hc : UC F) (hQ : Q ∈ F) (hQtr : Q ∩ T = {a, b}) (hQmax : ∀ R ∈ F, R ∩ T = {a, b} → Q ⊂ R → R ⊆ P → R = P) (hPabs : ∀ R ∈ F, R ∩ T ⊆ {a, b} → R ⊆ P) : ∀ A ∈ F, A ∩ T ⊆ {a, b} → A ⊆ Q ∨ P \ Q ⊆ A := by
    intro A hA hAtr
    have hQtr_sub : Q ∩ T ⊆ ({a, b} : Finset α) := le_of_eq hQtr
    have hQsubP : Q ⊆ P := hPabs Q hQ hQtr_sub
    have hAsubP : A ⊆ P := hPabs A hA hAtr
    have hQA_mem : Q ∪ A ∈ F := hc Q hQ A hA
    have hQA_tr : (Q ∪ A) ∩ T = ({a, b} : Finset α) := by
      rw [Finset.union_inter_distrib_right, hQtr]
      exact sup_eq_left.mpr hAtr
    have hQA_subP : Q ∪ A ⊆ P := Finset.union_subset hQsubP hAsubP
    by_cases hQA : Q ∪ A = Q
    · left
      have hAsubUnion : A ⊆ Q ∪ A := Finset.subset_union_right
      rw [hQA] at hAsubUnion
      exact hAsubUnion
    · right
      have hQne : Q ≠ Q ∪ A := by
        intro h
        exact hQA h.symm
      have hQstrict : Q ⊂ Q ∪ A :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, hQne⟩
      have htop : Q ∪ A = P :=
        hQmax (Q ∪ A) hQA_mem hQA_tr hQstrict hQA_subP
      intro x hx
      have hxP : x ∈ P := (Finset.mem_sdiff.mp hx).1
      have hxnotQ : x ∉ Q := (Finset.mem_sdiff.mp hx).2
      have hxU : x ∈ Q ∪ A := by
        rw [htop]
        exact hxP
      rcases Finset.mem_union.mp hxU with hxQ | hxA
      · exact False.elim (hxnotQ hxQ)
      · exact hxA
end D08
namespace D03
theorem confinement_c_free_union_image_intersection_bound (F : Finset (Finset α)) (T P : Finset α) (c : α) (hc : UC F) (hT : T ∈ F) (hP : P ∈ F) (hcT : c ∈ T) (hcP : c ∉ P) (habs : ∀ A ∈ F, c ∉ A → A ⊆ P) (hnw : ¬ Winner F) : ((F.filter (fun B => c ∉ B)).image (fun B => B ∪ T)) ∩ ((F.filter (fun C => C ∩ T = T)).image (fun C => P ∪ C)) = {P ∪ T} ∧ 2 * ((((F.filter (fun B => c ∉ B)).image (fun B => B ∪ T)).card + ((F.filter (fun C => C ∩ T = T)).image (fun C => P ∪ C)).card) - 1) < F.card := by
    have hPTX : P ∪ T ∈ (F.filter (fun B => c ∉ B)).image (fun B => B ∪ T) := by
      rw [Finset.mem_image]
      exact ⟨P, by rw [Finset.mem_filter]; exact ⟨hP, hcP⟩, rfl⟩
    have hPTY : P ∪ T ∈ (F.filter (fun C => C ∩ T = T)).image (fun C => P ∪ C) := by
      rw [Finset.mem_image]
      exact ⟨T, by rw [Finset.mem_filter]; exact ⟨hT, by ext x; simp⟩, rfl⟩
    have hinter :
        ((F.filter (fun B => c ∉ B)).image (fun B => B ∪ T)) ∩
          ((F.filter (fun C => C ∩ T = T)).image (fun C => P ∪ C)) = {P ∪ T} := by
      ext Z
      constructor
      · intro hZ
        rw [Finset.mem_inter] at hZ
        rcases hZ with ⟨hZX, hZY⟩
        rw [Finset.mem_image] at hZX hZY
        rcases hZX with ⟨B, hB, hBZ⟩
        rcases hZY with ⟨C, hC, hCZ⟩
        rw [Finset.mem_filter] at hB hC
        rcases hB with ⟨hBF, hcB⟩
        rcases hC with ⟨hCF, hCtr⟩
        have hBP : B ⊆ P := habs B hBF hcB
        have hZT : T ⊆ Z := by
          intro x hx
          rw [← hBZ]
          exact Finset.mem_union.mpr (Or.inr hx)
        have hZP : P ⊆ Z := by
          intro x hx
          rw [← hCZ]
          exact Finset.mem_union.mpr (Or.inl hx)
        have hZsub : Z ⊆ P ∪ T := by
          intro x hx
          rw [← hBZ] at hx
          rcases Finset.mem_union.mp hx with hxB | hxT
          · exact Finset.mem_union.mpr (Or.inl (hBP hxB))
          · exact Finset.mem_union.mpr (Or.inr hxT)
        have hPTsubZ : P ∪ T ⊆ Z := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxP | hxT
          · exact hZP hxP
          · exact hZT hxT
        have hEq : Z = P ∪ T := Finset.Subset.antisymm hZsub hPTsubZ
        rw [Finset.mem_singleton]
        exact hEq
      · intro hZ
        rw [Finset.mem_singleton] at hZ
        rw [hZ]
        exact Finset.mem_inter.mpr ⟨hPTX, hPTY⟩
    have hUnionSubset :
        (((F.filter (fun B => c ∉ B)).image (fun B => B ∪ T)) ∪
          ((F.filter (fun C => C ∩ T = T)).image (fun C => P ∪ C))) ⊆
          F.filter (fun A => c ∈ A) := by
      intro Z hZ
      rw [Finset.mem_union] at hZ
      rw [Finset.mem_filter]
      rcases hZ with hZX | hZY
      · rw [Finset.mem_image] at hZX
        rcases hZX with ⟨B, hB, hBZ⟩
        rw [Finset.mem_filter] at hB
        rcases hB with ⟨hBF, hcB⟩
        constructor
        · have hmem : B ∪ T ∈ F := hc B hBF T hT
          rw [hBZ] at hmem
          exact hmem
        · have hcMem : c ∈ B ∪ T := Finset.mem_union.mpr (Or.inr hcT)
          rw [hBZ] at hcMem
          exact hcMem
      · rw [Finset.mem_image] at hZY
        rcases hZY with ⟨C, hC, hCZ⟩
        rw [Finset.mem_filter] at hC
        rcases hC with ⟨hCF, hCtr⟩
        constructor
        · have hmem : P ∪ C ∈ F := hc P hP C hCF
          rw [hCZ] at hmem
          exact hmem
        · have hcC : c ∈ C := by
            have hcInter : c ∈ C ∩ T := by
              rw [hCtr]
              exact hcT
            exact (Finset.mem_inter.mp hcInter).1
          have hcMem : c ∈ P ∪ C := Finset.mem_union.mpr (Or.inr hcC)
          rw [hCZ] at hcMem
          exact hcMem
    have hcardLe :
        (((F.filter (fun B => c ∉ B)).image (fun B => B ∪ T)) ∪
          ((F.filter (fun C => C ∩ T = T)).image (fun C => P ∪ C))).card ≤
          (F.filter (fun A => c ∈ A)).card := Finset.card_le_card hUnionSubset
    have hfreq : (F.filter (fun A => c ∈ A)).card = freq F c := rfl
    rw [hfreq] at hcardLe
    have hnotab : ¬ F.card ≤ 2 * freq F c := by
      intro hle
      exact hnw ⟨c, hle⟩
    have hstrict : 2 * freq F c < F.card := not_le.mp hnotab
    have hUnionLt :
        2 * ((((F.filter (fun B => c ∉ B)).image (fun B => B ∪ T)) ∪
          ((F.filter (fun C => C ∩ T = T)).image (fun C => P ∪ C))).card) < F.card := by
      omega
    have hsum :
        ((F.filter (fun B => c ∉ B)).image (fun B => B ∪ T)).card +
          ((F.filter (fun C => C ∩ T = T)).image (fun C => P ∪ C)).card =
        (((F.filter (fun B => c ∉ B)).image (fun B => B ∪ T)) ∪
          ((F.filter (fun C => C ∩ T = T)).image (fun C => P ∪ C))).card + 1 := by
      have h := Finset.card_union_add_card_inter
        ((F.filter (fun B => c ∉ B)).image (fun B => B ∪ T))
        ((F.filter (fun C => C ∩ T = T)).image (fun C => P ∪ C))
      rw [hinter] at h
      simpa using h.symm
    refine ⟨hinter, ?_⟩
    rw [hsum]
    rw [Nat.add_sub_cancel]
    exact hUnionLt
end D03
namespace D09
theorem triple_full_trace_multiplicity_or_common_outside_part (F : Finset (Finset α)) (T : Finset α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hnw : ¬ Winner F) : 3 ≤ (F.filter (fun A => A ∩ T = T)).card ∨ ∃ U ∈ F, T ⊂ U ∧ ∀ A ∈ F, 0 < (A ∩ T).card → (A ∩ T).card < 3 → A = (U \ T) ∪ (A ∩ T) := by
    by_cases hthree : 3 ≤ (F.filter (fun A => A ∩ T = T)).card
    · exact Or.inl hthree
    · right
      obtain ⟨D, hDF, hDout, hDtrne⟩ :=
        Frankl.Transferred.nonwinner_triple_forces_outside_row_missing_point F T hc hT hTcard hnw
      let U : Finset α := D ∪ T
      have hUmem : U ∈ F := by
        dsimp [U]
        exact hc D hDF T hT
      have hUtr : U ∩ T = T := by
        ext x
        constructor
        · intro hx
          exact (Finset.mem_inter.mp hx).2
        · intro hx
          have hxU : x ∈ U := by
            dsimp [U]
            exact Finset.mem_union.mpr (Or.inr hx)
          exact Finset.mem_inter.mpr ⟨hxU, hx⟩
      have hTsubU : T ⊆ U := by
        intro x hx
        dsimp [U]
        exact Finset.mem_union.mpr (Or.inr hx)
      have hTUneq : T ≠ U := by
        intro hTU
        obtain ⟨x, hx⟩ := hDout
        have hxD : x ∈ D := (Finset.mem_sdiff.mp hx).1
        have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
        have hxU : x ∈ U := by
          dsimp [U]
          exact Finset.mem_union.mpr (Or.inl hxD)
        have hxT' : x ∈ T := by
          rw [hTU]
          exact hxU
        exact hxT hxT'
      have hTssubU : T ⊂ U := Finset.ssubset_iff_subset_ne.mpr ⟨hTsubU, hTUneq⟩
      have hfull_eq : ∀ B ∈ F, B ∩ T = T → B = T ∨ B = U := by
        intro B hBF hBtr
        by_contra hnot
        have hBneT : B ≠ T := fun h => hnot (Or.inl h)
        have hBneU : B ≠ U := fun h => hnot (Or.inr h)
        have hTmemC : T ∈ F.filter (fun A => A ∩ T = T) := by
          rw [Finset.mem_filter]
          exact ⟨hT, by simp⟩
        have hUmemC : U ∈ F.filter (fun A => A ∩ T = T) := by
          rw [Finset.mem_filter]
          exact ⟨hUmem, hUtr⟩
        have hBmemC : B ∈ F.filter (fun A => A ∩ T = T) := by
          rw [Finset.mem_filter]
          exact ⟨hBF, hBtr⟩
        have hTnot : T ∉ ({U, B} : Finset (Finset α)) := by
          intro hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h
          · exact hTUneq h
          · exact hBneT h.symm
        have hUnot : U ∉ ({B} : Finset (Finset α)) := by
          intro hmem
          simp only [Finset.mem_singleton] at hmem
          exact hBneU hmem.symm
        have hcard3 : ({T, U, B} : Finset (Finset α)).card = 3 := by
          rw [Finset.card_insert_of_notMem hTnot]
          rw [Finset.card_insert_of_notMem hUnot]
          simp
        have hsub : ({T, U, B} : Finset (Finset α)) ⊆
            F.filter (fun A => A ∩ T = T) := by
          intro X hX
          simp only [Finset.mem_insert, Finset.mem_singleton] at hX
          rcases hX with rfl | rfl | rfl
          · exact hTmemC
          · exact hUmemC
          · exact hBmemC
        have hle : ({T, U, B} : Finset (Finset α)).card ≤
            (F.filter (fun A => A ∩ T = T)).card := Finset.card_le_card hsub
        rw [hcard3] at hle
        exact hthree hle
      refine ⟨U, hUmem, hTssubU, ?_⟩
      intro A hAF hApos hAlt
      have hAout : (A \ T).Nonempty := by
        by_contra hAnempty
        have hAsubT : A ⊆ T := by
          intro x hxA
          by_contra hxT
          exact hAnempty ⟨x, Finset.mem_sdiff.mpr ⟨hxA, hxT⟩⟩
        have hAint : A ∩ T = A := by
          ext x
          constructor
          · intro hx
            exact (Finset.mem_inter.mp hx).1
          · intro hx
            exact Finset.mem_inter.mpr ⟨hx, hAsubT hx⟩
        rw [hAint] at hApos hAlt
        have hcard12 : A.card = 1 ∨ A.card = 2 := by omega
        rcases hcard12 with hcard1 | hcard2
        · rcases Finset.card_eq_one.mp hcard1 with ⟨x, hxA⟩
          have hsing : ({x} : Finset α) ∈ F := by
            simpa [hxA] using hAF
          exact hnw ⟨x, singleton_abundant F hc x hsing⟩
        · rcases Finset.card_eq_two.mp hcard2 with ⟨x, y, hxy, hxA⟩
          have hpair : ({x, y} : Finset α) ∈ F := by
            simpa [hxA] using hAF
          rcases pair_abundant F hc x y hxy hpair with hx | hy
          · exact hnw ⟨x, hx⟩
          · exact hnw ⟨y, hy⟩
      have hBmem : A ∪ T ∈ F := hc A hAF T hT
      have hBtr : (A ∪ T) ∩ T = T := by
        ext x
        constructor
        · intro hx
          exact (Finset.mem_inter.mp hx).2
        · intro hx
          exact Finset.mem_inter.mpr
            ⟨Finset.mem_union.mpr (Or.inr hx), hx⟩
      have hnotAsubT : ¬ A ⊆ T := by
        intro hsub
        obtain ⟨x, hx⟩ := hAout
        rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxT⟩
        exact hxT (hsub hxA)
      have hBneT : A ∪ T ≠ T := by
        intro hEq
        apply hnotAsubT
        intro x hxA
        have hxU : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hxA)
        rw [hEq] at hxU
        exact hxU
      have hBfull : A ∪ T = T ∨ A ∪ T = U := hfull_eq (A ∪ T) hBmem hBtr
      have hBeqU : A ∪ T = U := by
        rcases hBfull with hEqT | hEqU
        · exact False.elim (hBneT hEqT)
        · exact hEqU
      have hdiff1 : (A ∪ T) \ T = A \ T := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxT⟩
          rcases Finset.mem_union.mp hxU with hxA | hxTmem
          · exact Finset.mem_sdiff.mpr ⟨hxA, hxT⟩
          · exact False.elim (hxT hxTmem)
        · intro hx
          rcases Finset.mem_sdiff.mp hx with ⟨hxA, hxT⟩
          exact Finset.mem_sdiff.mpr
            ⟨Finset.mem_union.mpr (Or.inl hxA), hxT⟩
      have hdiffEq : A \ T = U \ T := by
        rw [hBeqU] at hdiff1
        exact hdiff1.symm
      ext x
      constructor
      · intro hxA
        by_cases hxT : x ∈ T
        · exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_inter.mpr ⟨hxA, hxT⟩))
        · have hxU : x ∈ U := by
            have hxUn : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hxA)
            rw [hBeqU] at hxUn
            exact hxUn
          exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_sdiff.mpr ⟨hxU, hxT⟩))
      · intro hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · have hx1' : x ∈ A \ T := by
            rw [hdiffEq]
            exact hx1
          exact (Finset.mem_sdiff.mp hx1').1
        · exact (Finset.mem_inter.mp hx2).1
end D09
namespace D06
theorem maximal_c_avoider_pair_subrow_singleton_absorption_or_strict_c_gap (F : Finset (Finset α)) (T M Q : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hTcard : T.card = 3) (hM : M ∈ F) (hcM : c ∉ M) (hMtr : M ∩ T = {a, b}) (hmaxc : ∀ A ∈ F, c ∉ A → A ⊆ M) (hQ : Q ∈ F) (hQtr : Q ∩ T = {a, b}) (hQsub : Q ⊂ M) (hQmax : ∀ R ∈ F, R ∩ T = {a, b} → Q ⊂ R → R ⊆ M → R = M) (hAexists : ∃ A ∈ F, A ∩ T = {a}) (hBexists : ∃ B ∈ F, B ∩ T = {b}) : ((∀ A ∈ F, A ∩ T = {a} → A ⊆ Q) ∧ (∀ B ∈ F, B ∩ T = {b} → B ⊆ Q)) ∨ (∃ A ∈ F, ∃ B ∈ F, A ∩ T = {a} ∧ B ∩ T = {b} ∧ Q ∪ A ∪ B = M ∧ M ∪ {c} ∈ F ∧ T ⊂ M ∪ {c} ∧ (M ∪ {c}) \ M = {c}) := by
    have haInter : a ∈ M ∩ T := by
      rw [hMtr]
      simp
    have haM : a ∈ M := (Finset.mem_inter.mp haInter).1
    have hbInter : b ∈ M ∩ T := by
      rw [hMtr]
      simp
    have hbM : b ∈ M := (Finset.mem_inter.mp hbInter).1
    have hc_ne_a : c ≠ a := by
      intro hca
      have hcMmem : c ∈ M := by
        simpa [hca] using haM
      exact hcM hcMmem
    have hc_ne_b : c ≠ b := by
      intro hcb
      have hcMmem : c ∈ M := by
        simpa [hcb] using hbM
      exact hcM hcMmem
    have hcT : c ∈ T := by
      rw [hTset]
      simp
    have hPabs : ∀ R ∈ F, R ∩ T ⊆ ({a, b} : Finset α) → R ⊆ M := by
      intro R hR hRsub
      apply hmaxc R hR
      intro hcR
      have hcInter : c ∈ R ∩ T := Finset.mem_inter.mpr ⟨hcR, hcT⟩
      have hcin : c ∈ ({a, b} : Finset α) := hRsub hcInter
      simp only [Finset.mem_insert, Finset.mem_singleton] at hcin
      rcases hcin with hca | hcb
      · exact hc_ne_a hca
      · exact hc_ne_b hcb
    have hcharge : ∀ A ∈ F, A ∩ T ⊆ ({a, b} : Finset α) → A ⊆ Q ∨ M \ Q ⊆ A :=
      D08.pair_trace_cover_charges_subtrace_member_to_block F T M Q a b hc hQ hQtr hQmax hPabs
    have hTsubMc : T ⊆ M ∪ {c} := by
      intro x hxT
      rw [hTset] at hxT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
      rcases hxT with hxa | hxb | hxc
      · rw [hxa]
        exact Finset.mem_union.mpr (Or.inl haM)
      · rw [hxb]
        exact Finset.mem_union.mpr (Or.inl hbM)
      · rw [hxc]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
    have hUnionMT : M ∪ T = M ∪ {c} := by
      apply Finset.Subset.antisymm
      · intro x hx
        rcases Finset.mem_union.mp hx with hxM | hxT
        · exact Finset.mem_union.mpr (Or.inl hxM)
        · exact hTsubMc hxT
      · intro x hx
        rcases Finset.mem_union.mp hx with hxM | hxc
        · exact Finset.mem_union.mpr (Or.inl hxM)
        · have hxT : x ∈ T := by
            have hxeq : x = c := Finset.mem_singleton.mp hxc
            rw [hxeq]
            exact hcT
          exact Finset.mem_union.mpr (Or.inr hxT)
    have hMcF : M ∪ {c} ∈ F := by
      have hMT : M ∪ T ∈ F := hc M hM T hT
      rw [hUnionMT] at hMT
      exact hMT
    have hTne : T ≠ M ∪ {c} := by
      intro hTeq
      rcases (Finset.ssubset_iff.mp hQsub) with ⟨x, hxNotQ, hxInsertSub⟩
      have hxM : x ∈ M := hxInsertSub (Finset.mem_insert_self x Q)
      have hxNotT : x ∉ T := by
        intro hxT
        have hxInter : x ∈ M ∩ T := Finset.mem_inter.mpr ⟨hxM, hxT⟩
        rw [hMtr] at hxInter
        have hxQInter : x ∈ Q ∩ T := by
          rw [hQtr]
          exact hxInter
        exact hxNotQ (Finset.mem_inter.mp hxQInter).1
      have hxInUnion : x ∈ M ∪ {c} := Finset.mem_union.mpr (Or.inl hxM)
      have hxInT : x ∈ T := by
        rw [hTeq]
        exact hxInUnion
      exact hxNotT hxInT
    have hTssubMc : T ⊂ M ∪ {c} :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hTsubMc, hTne⟩
    have hDiffc : (M ∪ {c}) \ M = {c} := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        have hxS := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp hxS.1 with hxM | hxc
        · exact (hxS.2 hxM).elim
        · exact hxc
      · intro hx
        have hxeq : x = c := Finset.mem_singleton.mp hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hx), by
          intro hxM
          rw [hxeq] at hxM
          exact hcM hxM⟩
    by_cases hAll : (∀ A ∈ F, A ∩ T = {a} → A ⊆ Q) ∧ (∀ B ∈ F, B ∩ T = {b} → B ⊆ Q)
    · exact Or.inl hAll
    · right
      have hFail : (∃ A, A ∈ F ∧ A ∩ T = {a} ∧ ¬ A ⊆ Q) ∨
          (∃ B, B ∈ F ∧ B ∩ T = {b} ∧ ¬ B ⊆ Q) := by
        by_cases hAa : ∀ A ∈ F, A ∩ T = {a} → A ⊆ Q
        · have hBb : ¬ (∀ B ∈ F, B ∩ T = {b} → B ⊆ Q) := by
            intro hBb
            exact hAll ⟨hAa, hBb⟩
          have hexB : ∃ B, B ∈ F ∧ B ∩ T = {b} ∧ ¬ B ⊆ Q := by
            by_contra hNo
            apply hBb
            intro B hB hBtr
            by_contra hBsub
            exact hNo ⟨B, hB, hBtr, hBsub⟩
          exact Or.inr hexB
        · have hexA : ∃ A, A ∈ F ∧ A ∩ T = {a} ∧ ¬ A ⊆ Q := by
            by_contra hNo
            apply hAa
            intro A hA hAtr
            by_contra hAsub
            exact hNo ⟨A, hA, hAtr, hAsub⟩
          exact Or.inl hexA
      have hpair : ∃ A ∈ F, ∃ B ∈ F, A ∩ T = {a} ∧ B ∩ T = {b} ∧
          (M \ Q ⊆ A ∨ M \ Q ⊆ B) := by
        rcases hFail with ⟨A, hA, hAtr, hAnot⟩ | ⟨B, hB, hBtr, hBnot⟩
        · have hch := hcharge A hA (by rw [hAtr]; simp)
          have hdiffA : M \ Q ⊆ A := by
            rcases hch with hAsub | hdiff
            · exact (hAnot hAsub).elim
            · exact hdiff
          rcases hBexists with ⟨B, hB, hBtr⟩
          exact ⟨A, hA, B, hB, hAtr, hBtr, Or.inl hdiffA⟩
        · have hch := hcharge B hB (by rw [hBtr]; simp)
          have hdiffB : M \ Q ⊆ B := by
            rcases hch with hBsub | hdiff
            · exact (hBnot hBsub).elim
            · exact hdiff
          rcases hAexists with ⟨A, hA, hAtr⟩
          exact ⟨A, hA, B, hB, hAtr, hBtr, Or.inr hdiffB⟩
      rcases hpair with ⟨A, hA, B, hB, hAtr, hBtr, hDiffEither⟩
      have hQsubM : Q ⊆ M := (Finset.ssubset_iff_subset_ne.mp hQsub).1
      have hcA : c ∉ A := by
        intro hcA
        have hcInter : c ∈ A ∩ T := Finset.mem_inter.mpr ⟨hcA, hcT⟩
        rw [hAtr] at hcInter
        exact hc_ne_a (Finset.mem_singleton.mp hcInter)
      have hAsubM : A ⊆ M := hmaxc A hA hcA
      have hcB : c ∉ B := by
        intro hcB
        have hcInter : c ∈ B ∩ T := Finset.mem_inter.mpr ⟨hcB, hcT⟩
        rw [hBtr] at hcInter
        exact hc_ne_b (Finset.mem_singleton.mp hcInter)
      have hBsubM : B ⊆ M := hmaxc B hB hcB
      have hUnionEqM : Q ∪ A ∪ B = M := by
        apply Finset.Subset.antisymm
        · exact Finset.union_subset (Finset.union_subset hQsubM hAsubM) hBsubM
        · intro x hxM
          by_cases hxQ : x ∈ Q
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hxQ)))
          · have hxDiff : x ∈ M \ Q := Finset.mem_sdiff.mpr ⟨hxM, hxQ⟩
            rcases hDiffEither with hAcont | hBcont
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (hAcont hxDiff))))
            · exact Finset.mem_union.mpr (Or.inr (hBcont hxDiff))
      exact ⟨A, hA, B, hB, hAtr, hBtr, hUnionEqM, hMcF, hTssubMc, hDiffc⟩
end D06
namespace D10
theorem nonerasable_z_split_member_has_strict_full_trace_factor_below_M (F : Finset (Finset α)) (T M B : Finset α) (u x w z : α) (hc : UC F) (hbad : ¬ Winner F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (hM : M ∈ F) (hTM : T ⊆ M) (hB : B ∈ F) (hBtrace : B ∩ T = {z}) (hBsub : B ⊆ M.erase w) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (huT : u ∉ T) (huM : u ∈ M) : T ⊂ B ∪ T ∧ B ∪ T ⊂ M ∧ B ∪ T ∈ F ∧ u ∉ B ∪ T ∧ (M.erase w) ∪ (B ∪ T) = M := by
    have hxT : x ∈ T := by
      rw [hTset]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    have hwT : w ∈ T := by
      rw [hTset]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
    have hzT : z ∈ T := by
      rw [hTset]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))))
    have hzB : z ∈ B := by
      have hzInter : z ∈ B ∩ T := by
        rw [hBtrace]
        exact Finset.mem_singleton.mpr rfl
      exact (Finset.mem_inter.mp hzInter).1
    have hxnB : x ∉ B := by
      intro hxB
      have hxInter : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hxT⟩
      rw [hBtrace] at hxInter
      have hxzeq : x = z := Finset.mem_singleton.mp hxInter
      exact hxz hxzeq
    have hBTmem : B ∪ T ∈ F := hc B hB T hTmem
    have hnotu : u ∉ B ∪ T := by
      intro hmem
      rcases Finset.mem_union.mp hmem with huB | huT'
      · have hxB := hdom B hB huB
        exact hxnB hxB
      · exact huT huT'
    have hTsub : T ⊆ B ∪ T := by
      intro y hyT
      exact Finset.mem_union.mpr (Or.inr hyT)
    have hTne : T ≠ B ∪ T := by
      intro heq
      have hBsubT : B ⊆ T := by
        intro y hyB
        have hyUnion : y ∈ B ∪ T := Finset.mem_union.mpr (Or.inl hyB)
        rw [← heq] at hyUnion
        exact hyUnion
      have hBeq : B = {z} := by
        ext y
        constructor
        · intro hyB
          have hyT := hBsubT hyB
          have hyInter : y ∈ B ∩ T := Finset.mem_inter.mpr ⟨hyB, hyT⟩
          rw [hBtrace] at hyInter
          exact Finset.mem_singleton.mpr (Finset.mem_singleton.mp hyInter)
        · intro hySing
          have hyz : y = z := Finset.mem_singleton.mp hySing
          rw [hyz]
          exact hzB
      have hsing : ({z} : Finset α) ∈ F := by
        rw [← hBeq]
        exact hB
      have hzAb : Abundant F z := singleton_abundant F hc z hsing
      exact hbad ⟨z, hzAb⟩
    have hTssub : T ⊂ B ∪ T := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨hTsub, hTne⟩
    have hBTsubM : B ∪ T ⊆ M := by
      intro y hy
      rcases Finset.mem_union.mp hy with hyB | hyT
      · have hyErase := hBsub hyB
        exact (Finset.mem_erase.mp hyErase).2
      · exact hTM hyT
    have hBTneM : B ∪ T ≠ M := by
      intro heq
      have huUnion : u ∈ B ∪ T := by
        rw [heq]
        exact huM
      exact hnotu huUnion
    have hBTssubM : B ∪ T ⊂ M := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨hBTsubM, hBTneM⟩
    have hunionEq : (M.erase w) ∪ (B ∪ T) = M := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_union.mp hy with hyErase | hyBT
        · exact (Finset.mem_erase.mp hyErase).2
        · exact hBTsubM hyBT
      · intro hyM
        by_cases hyw : y = w
        · rw [hyw]
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hwT)))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hyw, hyM⟩))
    exact ⟨hTssub, hBTssubM, hBTmem, hnotu, hunionEq⟩
end D10
namespace D08
theorem maximal_pair_block_splits_singleton_supports_into_collapse_or_full_cover (F : Finset (Finset α)) (T M N P Q : Finset α) (a b : α) (hc : UC F) (hM : M ∈ F) (hN : N ∈ F) (hQ : Q ∈ F) (hMtr : M ∩ T = {a}) (hNtr : N ∩ T = {b}) (hQtr : Q ∩ T = {a, b}) (hMmax : ∀ A ∈ F, A ∩ T = {a} → A ⊆ M) (hNmax : ∀ A ∈ F, A ∩ T = {b} → A ⊆ N) (hPabs : ∀ R ∈ F, R ∩ T ⊆ {a, b} → R ⊆ P) (hQlt : Q ⊂ P) (hQmax : ∀ R ∈ F, R ∩ T = {a, b} → Q ⊂ R → R ⊆ P → R = P) : (Q ∪ M ∪ N = Q ∧ (∀ A ∈ F, A ∩ T = {a} → A ⊆ Q) ∧ (∀ A ∈ F, A ∩ T = {b} → A ⊆ Q)) ∨ (Q ∪ M ∪ N = P ∧ (P \ Q ⊆ M ∨ P \ Q ⊆ N)) := by
    have hMtr_sub : M ∩ T ⊆ ({a, b} : Finset α) := by
      rw [hMtr]
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst x
      rw [Finset.mem_insert]
      exact Or.inl rfl
    have hNtr_sub : N ∩ T ⊆ ({a, b} : Finset α) := by
      rw [hNtr]
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst x
      rw [Finset.mem_insert]
      exact Or.inr (Finset.mem_singleton.mpr rfl)
    have hMsubP : M ⊆ P := hPabs M hM hMtr_sub
    have hNsubP : N ⊆ P := hPabs N hN hNtr_sub
    have hjoin := maximal_pair_trace_submember_absorbs_singleton_joins F T M N P Q a b hc hM hN hQ hMtr hNtr hQtr hQlt hMsubP hNsubP hQmax
    rcases hjoin with ⟨hQMNmem, hQMNtr, hcase⟩
    rcases hcase with hcollapse | hcover
    · left
      have hMsubQ : M ⊆ Q := by
        have h : M ⊆ Q ∪ M ∪ N := Finset.subset_union_right.trans Finset.subset_union_left
        rw [hcollapse] at h
        exact h
      have hNsubQ : N ⊆ Q := by
        have h : N ⊆ Q ∪ M ∪ N := Finset.subset_union_right
        rw [hcollapse] at h
        exact h
      refine ⟨hcollapse, ?_, ?_⟩
      · intro A hA hAtr
        exact (hMmax A hA hAtr).trans hMsubQ
      · intro A hA hAtr
        exact (hNmax A hA hAtr).trans hNsubQ
    · right
      have hcharge := pair_trace_cover_charges_subtrace_member_to_block F T P Q a b hc hQ hQtr hQmax hPabs
      have hMcharge : M ⊆ Q ∨ P \ Q ⊆ M := hcharge M hM hMtr_sub
      have hNcharge : N ⊆ Q ∨ P \ Q ⊆ N := hcharge N hN hNtr_sub
      refine ⟨hcover, ?_⟩
      rcases hMcharge with hMsubQ | hMcover
      · rcases hNcharge with hNsubQ | hNcover
        · have hunion_subQ : Q ∪ M ∪ N ⊆ Q := by
            intro x hx
            rw [Finset.mem_union] at hx
            rcases hx with hx1 | hxN
            · rw [Finset.mem_union] at hx1
              rcases hx1 with hxQ | hxM
              · exact hxQ
              · exact hMsubQ hxM
            · exact hNsubQ hxN
          have hQsubUnion : Q ⊆ Q ∪ M ∪ N := by
            intro x hx
            rw [Finset.mem_union]
            left
            rw [Finset.mem_union]
            left
            exact hx
          have hEqQ : Q ∪ M ∪ N = Q := subset_antisymm hunion_subQ hQsubUnion
          have hQeqP : Q = P := hEqQ.symm.trans hcover
          exact False.elim ((ne_of_lt hQlt) hQeqP)
        · exact Or.inr hNcover
      · exact Or.inl hMcover
end D08
namespace D03
theorem independent_union_trace_complement_pair_bound (F : Finset (Finset α)) (T : Finset α) (hc : UC F) (hcard : T.card = 3) (hnw : ¬ Winner F) :
        (∑ t ∈ T, (F.filter (fun A => t ∉ A)).card ^ 2 ≤
          3 * (((F.product F).filter (fun p => p.1 ∪ p.2 ∈ F ∧ ∃ t ∈ T, t ∉ p.1 ∪ p.2)).card)) ∧
        F.card ^ 2 <
          4 * (((F.product F).filter (fun p => p.1 ∪ p.2 ∈ F ∧ ∃ t ∈ T, t ∉ p.1 ∪ p.2)).card) := by
    let N : ℕ := ((F.product F).filter (fun p : Finset α × Finset α =>
      p.1 ∪ p.2 ∈ F ∧ ∃ t ∈ T, t ∉ p.1 ∪ p.2)).card
    have hsubsetN : ∀ t ∈ T,
        (F.filter (fun A => t ∉ A)).card ^ 2 ≤ N := by
      intro t ht
      let At : Finset (Finset α) := F.filter (fun A => t ∉ A)
      let G : Finset (Finset α × Finset α) := At.product At
      have hGcard : G.card = At.card ^ 2 := by
        simpa [G, sq] using (Finset.card_product At At)
      have hGsub : G ⊆ (F.product F).filter (fun p : Finset α × Finset α =>
          p.1 ∪ p.2 ∈ F ∧ ∃ s ∈ T, s ∉ p.1 ∪ p.2) := by
        intro p hp
        have hp' : p ∈ At.product At := by simpa [G] using hp
        have hp12 : p.1 ∈ At ∧ p.2 ∈ At := Finset.mem_product.mp hp'
        have h1 : p.1 ∈ F ∧ t ∉ p.1 := Finset.mem_filter.mp hp12.1
        have h2 : p.2 ∈ F ∧ t ∉ p.2 := Finset.mem_filter.mp hp12.2
        apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_product.mpr ⟨h1.1, h2.1⟩
        · constructor
          · exact hc p.1 h1.1 p.2 h2.1
          · refine ⟨t, ht, ?_⟩
            intro hmem
            rcases Finset.mem_union.mp hmem with h | h
            · exact h1.2 h
            · exact h2.2 h
      have hGle := Finset.card_le_card hGsub
      rw [hGcard] at hGle
      exact hGle
    rcases Finset.card_eq_three.mp hcard with ⟨a, b, c, hab, hac, hbc, hTabc⟩
    have haT : a ∈ T := by rw [hTabc]; simp
    have hbT : b ∈ T := by rw [hTabc]; simp
    have hcT : c ∈ T := by rw [hTabc]; simp
    have haN := hsubsetN a haT
    have hbN := hsubsetN b hbT
    have hcN := hsubsetN c hcT
    have hfirst : (∑ t ∈ T, (F.filter (fun A => t ∉ A)).card ^ 2) ≤ 3 * N := by
      rw [hTabc]
      simp [hab, hac, hbc]
      omega
    have hsecond : F.card ^ 2 < 4 * N := by
      have hnotAb : ¬ Abundant F a := by
        intro habund
        exact hnw ⟨a, habund⟩
      unfold Abundant at hnotAb
      have h2f : 2 * freq F a < F.card := Nat.lt_of_not_ge hnotAb
      let Aa : Finset (Finset α) := F.filter (fun A => a ∉ A)
      have hdisj : Disjoint (F.filter (fun A => a ∈ A)) Aa := by
        rw [Finset.disjoint_left]
        intro A hA1 hA2
        have hA1' := Finset.mem_filter.mp hA1
        have hA2' := Finset.mem_filter.mp hA2
        exact hA2'.2 hA1'.2
      have hunion : (F.filter (fun A => a ∈ A)) ∪ Aa = F := by
        ext A
        constructor
        · intro hA
          rcases Finset.mem_union.mp hA with h1 | h2
          · exact (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_filter.mp h2).1
        · intro hA
          apply Finset.mem_union.mpr
          by_cases haA : a ∈ A
          · left
            exact Finset.mem_filter.mpr ⟨hA, haA⟩
          · right
            exact Finset.mem_filter.mpr ⟨hA, haA⟩
      have hpart : freq F a + Aa.card = F.card := by
        have hcu := Finset.card_union_of_disjoint hdisj
        rw [hunion] at hcu
        change (F.filter (fun A => a ∈ A)).card + Aa.card = F.card
        exact hcu.symm
      have hCpos : 0 < F.card := by omega
      have hC_lt : F.card < 2 * Aa.card := by omega
      have h2pos : 0 < 2 * Aa.card := by omega
      have hmul : F.card * F.card < (2 * Aa.card) * (2 * Aa.card) :=
        mul_lt_mul_of_pos hC_lt hC_lt hCpos h2pos
      have hsq : F.card ^ 2 < (2 * Aa.card) ^ 2 := by
        rw [sq, sq]
        exact hmul
      have hpow : (2 * Aa.card) ^ 2 = 4 * Aa.card ^ 2 := by
        rw [mul_pow]
        rfl
      have hlt : F.card ^ 2 < 4 * Aa.card ^ 2 := by
        simpa [hpow] using hsq
      have hleN : Aa.card ^ 2 ≤ N := by
        simpa [Aa] using haN
      have h4le : 4 * Aa.card ^ 2 ≤ 4 * N :=
        Nat.mul_le_mul_left 4 hleN
      exact lt_of_lt_of_le hlt h4le
    exact ⟨hfirst, hsecond⟩
end D03
namespace D10
theorem singleton_and_z_split_join_erasure_forces_maximal_union (F : Finset (Finset α)) (T M R B : Finset α) (u x w z : α) (hc : UC F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hwz : w ≠ z) (hRmem : R ∈ F) (hBmem : B ∈ F) (huR : u ∈ R) (hRtrace : R ∩ T = {x}) (hBtrace : B ∩ T = {z}) (hRsub : R ⊆ M) (hBsub : B ⊆ M) (hTM : T ⊆ M) (hnostrict : ∀ A ∈ F, u ∈ A → A.erase u ∈ F → w ∉ A → ¬ A ∪ T ⊂ M) : ((R ∪ B).erase u) ∉ F ∨ (R ∪ B) ∪ T = M := by
    have hwT : w ∈ T := by
      rw [hTset]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
    have hwR : w ∉ R := by
      intro hwRmem
      have hwInter : w ∈ R ∩ T := Finset.mem_inter.mpr ⟨hwRmem, hwT⟩
      rw [hRtrace] at hwInter
      have hwx : w = x := Finset.mem_singleton.mp hwInter
      exact hxw hwx.symm
    have hwB : w ∉ B := by
      intro hwBmem
      have hwInter : w ∈ B ∩ T := Finset.mem_inter.mpr ⟨hwBmem, hwT⟩
      rw [hBtrace] at hwInter
      have hwzEq : w = z := Finset.mem_singleton.mp hwInter
      exact hwz hwzEq
    have hwUnion : w ∉ R ∪ B := by
      intro hwMem
      rcases Finset.mem_union.mp hwMem with hwMemR | hwMemB
      · exact hwR hwMemR
      · exact hwB hwMemB
    have hUnionMem : R ∪ B ∈ F := hc R hRmem B hBmem
    have huUnion : u ∈ R ∪ B := Finset.mem_union.mpr (Or.inl huR)
    have hUnionSubM : R ∪ B ⊆ M := Finset.union_subset hRsub hBsub
    have hJoinSubM : (R ∪ B) ∪ T ⊆ M := Finset.union_subset hUnionSubM hTM
    by_cases hdel : (R ∪ B).erase u ∈ F
    · right
      have hnotStrict : ¬ (R ∪ B) ∪ T ⊂ M :=
        hnostrict (R ∪ B) hUnionMem huUnion hdel hwUnion
      by_contra hne
      exact hnotStrict ((Finset.ssubset_iff_subset_ne).mpr ⟨hJoinSubM, hne⟩)
    · left
      exact hdel
end D10
namespace D09
theorem absent_pair_trace_forces_three_full_trace_members (F : Finset (Finset α)) (T : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hTset : T = {a, b, c}) (hnw : ¬ Winner F) (hab : (F.filter (fun A => A ∩ T = {a, b})) = ∅) (hac : ∃ A ∈ F, A ∩ T = {a, c}) (hbc : ∃ B ∈ F, B ∩ T = {b, c}) : 3 ≤ (F.filter (fun A => A ∩ T = T)).card := by
    have hab_ne : a ≠ b := by
      intro h
      have hcard : ({b, c} : Finset α).card = 3 := by
        simpa [hTset, h] using hTcard
      have hle : ({b, c} : Finset α).card ≤ 2 := by
        simpa using (Finset.card_insert_le b ({c} : Finset α))
      omega
    have hac_ne : a ≠ c := by
      intro h
      have hcard : ({b, c} : Finset α).card = 3 := by
        simpa [hTset, h] using hTcard
      have hle : ({b, c} : Finset α).card ≤ 2 := by
        simpa using (Finset.card_insert_le b ({c} : Finset α))
      omega
    have hbc_ne : b ≠ c := by
      intro h
      have hcard : ({a, c} : Finset α).card = 3 := by
        simpa [hTset, h] using hTcard
      have hle : ({a, c} : Finset α).card ≤ 2 := by
        simpa using (Finset.card_insert_le a ({c} : Finset α))
      omega
    rcases Frankl.D09.triple_full_trace_multiplicity_or_common_outside_part F T hc hT hTcard hnw with hthree | hcommon
    · exact hthree
    · rcases hcommon with ⟨U, hUF, hTU, hcollapse⟩
      rcases hac with ⟨Aac, hAacF, hAacTr⟩
      rcases hbc with ⟨Abc, hAbcF, hAbcTr⟩
      have hnoab : ∀ A ∈ F, A ∩ T ≠ {a, b} := by
        intro A hAF htr
        have hmem : A ∈ F.filter (fun X => X ∩ T = {a, b}) := by
          rw [Finset.mem_filter]
          exact ⟨hAF, htr⟩
        rw [hab] at hmem
        simp at hmem
      let Cfilter : Finset (Finset α) := F.filter (fun A => c ∈ A)
      let Nc : Finset (Finset α) := F.filter (fun A => c ∉ A)
      have htri : ∀ A, A ∈ Nc → A ∩ T = ∅ ∨ A ∩ T = {a} ∨ A ∩ T = {b} := by
        intro A hAN
        have hAN' := Finset.mem_filter.mp hAN
        have hAF := hAN'.1
        have hcA := hAN'.2
        have hSsub : A ∩ T ⊆ ({a, b} : Finset α) := by
          intro x hx
          have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
          have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
          rw [hTset] at hxT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
          rcases hxT with rfl | rfl | rfl
          · simp
          · simp
          · exact (hcA hxA).elim
        by_cases ha : a ∈ A ∩ T
        · by_cases hb : b ∈ A ∩ T
          · exfalso
            apply hnoab A hAF
            ext x
            constructor
            · intro hx
              exact hSsub hx
            · intro hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ha
              · exact hb
          · right
            left
            ext x
            constructor
            · intro hx
              have hx' := hSsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
              rcases hx' with rfl | rfl
              · simp
              · exact (hb hx).elim
            · intro hx
              simp only [Finset.mem_singleton] at hx
              rw [hx]
              exact ha
        · by_cases hb : b ∈ A ∩ T
          · right
            right
            ext x
            constructor
            · intro hx
              have hx' := hSsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
              rcases hx' with rfl | rfl
              · exact (ha hx).elim
              · simp
            · intro hx
              simp only [Finset.mem_singleton] at hx
              rw [hx]
              exact hb
          · left
            ext x
            constructor
            · intro hx
              have hx' := hSsub hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
              rcases hx' with rfl | rfl
              · exact (ha hx).elim
              · exact (hb hx).elim
            · intro hx
              simp at hx
      have huniq_a : ∀ A ∈ F, ∀ B ∈ F, A ∩ T = {a} → B ∩ T = {a} → A = B := by
        intro A hAF B hBF hAtr hBtr
        have hAeq := hcollapse A hAF (by rw [hAtr]; simp) (by rw [hAtr]; simp)
        have hBeq := hcollapse B hBF (by rw [hBtr]; simp) (by rw [hBtr]; simp)
        rw [hAtr] at hAeq
        rw [hBtr] at hBeq
        exact hAeq.trans hBeq.symm
      have huniq_b : ∀ A ∈ F, ∀ B ∈ F, A ∩ T = {b} → B ∩ T = {b} → A = B := by
        intro A hAF B hBF hAtr hBtr
        have hAeq := hcollapse A hAF (by rw [hAtr]; simp) (by rw [hAtr]; simp)
        have hBeq := hcollapse B hBF (by rw [hBtr]; simp) (by rw [hBtr]; simp)
        rw [hAtr] at hAeq
        rw [hBtr] at hBeq
        exact hAeq.trans hBeq.symm
      have hT_ne_ac : T ≠ {a, c} := by
        intro hEq
        have hbT : b ∈ T := by simp [hTset]
        have hbR : b ∈ ({a, c} : Finset α) := by
          rw [← hEq]
          exact hbT
        simp only [Finset.mem_insert, Finset.mem_singleton] at hbR
        rcases hbR with hba | hbc
        · exact hab_ne hba.symm
        · exact hbc_ne hbc
      have hT_ne_bc : T ≠ {b, c} := by
        intro hEq
        have haT : a ∈ T := by simp [hTset]
        have haR : a ∈ ({b, c} : Finset α) := by
          rw [← hEq]
          exact haT
        simp only [Finset.mem_insert, Finset.mem_singleton] at haR
        rcases haR with hab' | hac'
        · exact hab_ne hab'
        · exact hac_ne hac'
      have hac_ne_bc : ({a, c} : Finset α) ≠ {b, c} := by
        intro hEq
        have haR : a ∈ ({a, c} : Finset α) := by simp
        rw [hEq] at haR
        simp only [Finset.mem_insert, Finset.mem_singleton] at haR
        rcases haR with hab' | hac'
        · exact hab_ne hab'
        · exact hac_ne hac'
      let f : Finset α → Finset α := fun A =>
        if A ∩ T = ∅ then A ∪ T else if A ∩ T = {a} then Aac else Abc
      have hf0 : ∀ A, A ∩ T = ∅ → f A = A ∪ T := by
        intro A h
        simp [f, h]
      have hf1 : ∀ A, A ∩ T = {a} → f A = Aac := by
        intro A h
        have h0 : A ∩ T ≠ ∅ := by
          rw [h]
          simp
        simp [f, h0, h]
      have hfb : ∀ A, A ∩ T = {b} → f A = Abc := by
        intro A h
        have h0 : A ∩ T ≠ ∅ := by
          rw [h]
          simp
        have h1 : A ∩ T ≠ {a} := by
          rw [h]
          intro hEq
          have hb : b ∈ ({a} : Finset α) := by
            rw [← hEq]
            simp
          simp only [Finset.mem_singleton] at hb
          exact hab_ne hb.symm
        simp [f, h0, h1]
      have hf_maps : Set.MapsTo f ↑Nc ↑Cfilter := by
        intro A hAN
        have hAN' := Finset.mem_filter.mp hAN
        have hAF := hAN'.1
        dsimp [f]
        split_ifs
        · have hmemF : A ∪ T ∈ F := hc A hAF T hT
          have hcU : c ∈ A ∪ T := Finset.mem_union.mpr (Or.inr (by simp [hTset]))
          exact Finset.mem_filter.mpr ⟨hmemF, hcU⟩
        · have hcInt : c ∈ Aac ∩ T := by
            rw [hAacTr]
            simp
          have hcAac : c ∈ Aac := (Finset.mem_inter.mp hcInt).1
          exact Finset.mem_filter.mpr ⟨hAacF, hcAac⟩
        · have hcInt : c ∈ Abc ∩ T := by
            rw [hAbcTr]
            simp
          have hcAbc : c ∈ Abc := (Finset.mem_inter.mp hcInt).1
          exact Finset.mem_filter.mpr ⟨hAbcF, hcAbc⟩
      have hf_inj : Set.InjOn f ↑Nc := by
        intro A hAN B hBN heq
        have hAF := (Finset.mem_filter.mp hAN).1
        have hBF := (Finset.mem_filter.mp hBN).1
        have hAtri := htri A hAN
        have hBtri := htri B hBN
        rcases hAtri with hA0 | hA1 | hAb
        · rcases hBtri with hB0 | hB1 | hBb
          · have heq' : A ∪ T = B ∪ T := by
              rw [hf0 A hA0, hf0 B hB0] at heq
              exact heq
            ext x
            constructor
            · intro hxA
              have hxU : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hxA)
              rw [heq'] at hxU
              rcases Finset.mem_union.mp hxU with hxB | hxT
              · exact hxB
              · have hxI : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
                rw [hA0] at hxI
                simpa using hxI
            · intro hxB
              have hxU : x ∈ B ∪ T := Finset.mem_union.mpr (Or.inl hxB)
              rw [← heq'] at hxU
              rcases Finset.mem_union.mp hxU with hxA | hxT
              · exact hxA
              · have hxI : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hxT⟩
                rw [hB0] at hxI
                simpa using hxI
          · have heq' : A ∪ T = Aac := by
              rw [hf0 A hA0, hf1 B hB1] at heq
              exact heq
            have htrace : (A ∪ T) ∩ T = Aac ∩ T := by rw [heq']
            have hleft : (A ∪ T) ∩ T = T := by
              ext x
              simp
            rw [hleft, hAacTr] at htrace
            exfalso
            exact hT_ne_ac htrace
          · have heq' : A ∪ T = Abc := by
              rw [hf0 A hA0, hfb B hBb] at heq
              exact heq
            have htrace : (A ∪ T) ∩ T = Abc ∩ T := by rw [heq']
            have hleft : (A ∪ T) ∩ T = T := by
              ext x
              simp
            rw [hleft, hAbcTr] at htrace
            exfalso
            exact hT_ne_bc htrace
        · rcases hBtri with hB0 | hB1 | hBb
          · have heq' : Aac = B ∪ T := by
              rw [hf1 A hA1, hf0 B hB0] at heq
              exact heq
            have htrace : Aac ∩ T = (B ∪ T) ∩ T := by rw [heq']
            have hright : (B ∪ T) ∩ T = T := by
              ext x
              simp
            rw [hAacTr, hright] at htrace
            exfalso
            exact hT_ne_ac htrace.symm
          · exact huniq_a A hAF B hBF hA1 hB1
          · have heq' : Aac = Abc := by
              rw [hf1 A hA1, hfb B hBb] at heq
              exact heq
            have htrace : Aac ∩ T = Abc ∩ T := by rw [heq']
            rw [hAacTr, hAbcTr] at htrace
            exfalso
            exact hac_ne_bc htrace
        · rcases hBtri with hB0 | hB1 | hBb
          · have heq' : Abc = B ∪ T := by
              rw [hfb A hAb, hf0 B hB0] at heq
              exact heq
            have htrace : Abc ∩ T = (B ∪ T) ∩ T := by rw [heq']
            have hright : (B ∪ T) ∩ T = T := by
              ext x
              simp
            rw [hAbcTr, hright] at htrace
            exfalso
            exact hT_ne_bc htrace.symm
          · have heq' : Abc = Aac := by
              rw [hfb A hAb, hf1 B hB1] at heq
              exact heq
            have htrace : Abc ∩ T = Aac ∩ T := by rw [heq']
            rw [hAbcTr, hAacTr] at htrace
            exfalso
            exact hac_ne_bc htrace.symm
          · exact huniq_b A hAF B hBF hAb hBb
      have hcard_le : Nc.card ≤ Cfilter.card :=
        Finset.card_le_card_of_injOn f hf_maps hf_inj
      have hdisj : Disjoint Nc Cfilter := by
        rw [Finset.disjoint_left]
        intro X hXN hXC
        exact (Finset.mem_filter.mp hXN).2 (Finset.mem_filter.mp hXC).2
      have hpartition : Nc ∪ Cfilter = F := by
        ext X
        constructor
        · intro hX
          rcases Finset.mem_union.mp hX with hXN | hXC
          · exact (Finset.mem_filter.mp hXN).1
          · exact (Finset.mem_filter.mp hXC).1
        · intro hXF
          by_cases hcX : c ∈ X
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hXF, hcX⟩))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hXF, hcX⟩))
      have hsum : Nc.card + Cfilter.card = F.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hpartition]
      have hCeq : Cfilter.card = freq F c := rfl
      have hAb : Abundant F c := by
        unfold Abundant
        omega
      exfalso
      exact hnw ⟨c, hAb⟩
end D09
namespace D07
theorem exists_minimal_deficient_disjointness_core_with_double_preimages (F : Finset (Finset α)) (t : α) (S0 : Finset (Finset α)) (hS0 : S0 ⊆ F.filter (fun A => t ∉ A)) (hne : S0.Nonempty) (hdef : (F.filter (fun B => t ∈ B ∧ ∃ A ∈ S0, A ∩ B = ∅)).card < S0.card) : ∃ S : Finset (Finset α), S ⊆ S0 ∧ S.Nonempty ∧ (F.filter (fun B => t ∈ B ∧ ∃ A ∈ S, A ∩ B = ∅)).card + 1 = S.card ∧ (∀ R : Finset (Finset α), R ⊂ S → R.card ≤ (F.filter (fun B => t ∈ B ∧ ∃ A ∈ R, A ∩ B = ∅)).card) ∧ (∀ C ∈ F.filter (fun B => t ∈ B ∧ ∃ A ∈ S, A ∩ B = ∅), ∃ A1 ∈ S, ∃ A2 ∈ S, A1 ≠ A2 ∧ A1 ∩ C = ∅ ∧ A2 ∩ C = ∅) := by
    classical
    let N : Finset (Finset α) → Finset (Finset α) :=
      fun S => F.filter (fun B => t ∈ B ∧ ∃ A ∈ S, A ∩ B = ∅)
    have hNmono : ∀ {S R : Finset (Finset α)}, S ⊆ R → N S ⊆ N R := by
      intro S R hSR B hB
      rw [Finset.mem_filter] at hB ⊢
      rcases hB with ⟨hBF, htB, A, hAS, hdisj⟩
      exact ⟨hBF, htB, A, hSR hAS, hdisj⟩
    let p : ℕ → Prop := fun n =>
      ∃ S : Finset (Finset α), S ⊆ S0 ∧ S.Nonempty ∧ (N S).card < S.card ∧ S.card = n
    have hp : ∃ n, p n := by
      refine ⟨S0.card, S0, ?_, hne, hdef, rfl⟩
      intro x hx
      exact hx
    let n := Nat.find hp
    have hspec := Nat.find_spec hp
    rcases hspec with ⟨S, hSsub, hSne, hSdef, hScard⟩
    have hSminCard : ∀ R : Finset (Finset α),
        R ⊆ S0 → R.Nonempty → (N R).card < R.card → n ≤ R.card := by
      intro R hRsub hRne hRdef
      exact Nat.find_min' hp ⟨R, hRsub, hRne, hRdef, rfl⟩
    have hproper : ∀ R : Finset (Finset α), R ⊂ S → R.card ≤ (N R).card := by
      intro R hRsub
      have hRsubS0 : R ⊆ S0 := by
        intro x hx
        exact hSsub ((Finset.ssubset_iff_subset_ne.mp hRsub).1 hx)
      by_cases hRne : R.Nonempty
      · by_contra hle
        have hRdef : (N R).card < R.card := by omega
        have hnle : n ≤ R.card := hSminCard R hRsubS0 hRne hRdef
        have hRlt : R.card < S.card := Finset.card_lt_card hRsub
        omega
      · have hnotpos : ¬ 0 < R.card := fun hpos => hRne (Finset.card_pos.mp hpos)
        have hRzero : R.card = 0 := by omega
        omega
    have hdefeq : (N S).card + 1 = S.card := by
      have hlt := hSdef
      have hSpos : 0 < S.card := Finset.card_pos.mpr hSne
      by_contra hneq
      obtain ⟨A, hA⟩ := hSne
      let R := S.erase A
      have hRproper : R ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          exact (Finset.mem_erase.mp hx).2
        · intro hEq
          have hmem : A ∈ S.erase A := by
            change A ∈ R
            rw [hEq]
            exact hA
          exact (Finset.mem_erase.mp hmem).1 rfl
      have hRcard : R.card = S.card - 1 := Finset.card_erase_of_mem hA
      have hNRsub : N R ⊆ N S := by
        apply hNmono
        intro x hx
        exact (Finset.mem_erase.mp hx).2
      have hNRle : (N R).card ≤ (N S).card := Finset.card_le_card hNRsub
      have hproperIneq : R.card ≤ (N R).card := hproper R hRproper
      omega
    refine ⟨S, hSsub, hSne, hdefeq, hproper, ?_⟩
    intro C hC
    rw [Finset.mem_filter] at hC
    rcases hC with ⟨hCF, htC, A0, hA0S, hdisj0⟩
    by_contra hno
    have huniq : ∀ A ∈ S, A ∩ C = ∅ → A = A0 := by
      intro A hAS hdisj
      by_contra hne
      apply hno
      exact ⟨A, hAS, A0, hA0S, hne, hdisj, hdisj0⟩
    let R := S.erase A0
    have hRproper : R ⊂ S := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        exact (Finset.mem_erase.mp hx).2
      · intro hEq
        have hmem : A0 ∈ S.erase A0 := by
          change A0 ∈ R
          rw [hEq]
          exact hA0S
        exact (Finset.mem_erase.mp hmem).1 rfl
    have hRcard : R.card = S.card - 1 := Finset.card_erase_of_mem hA0S
    have hCmemNS : C ∈ N S := by
      rw [Finset.mem_filter]
      exact ⟨hCF, htC, A0, hA0S, hdisj0⟩
    have hNRsubErase : N R ⊆ (N S).erase C := by
      intro B hB
      rw [Finset.mem_filter] at hB
      rcases hB with ⟨hBF, htB, A, hAR, hdisjA⟩
      have hAS : A ∈ S := (Finset.mem_erase.mp hAR).2
      have hANe : A ≠ A0 := (Finset.mem_erase.mp hAR).1
      have hBmemNS : B ∈ N S := by
        rw [Finset.mem_filter]
        exact ⟨hBF, htB, A, hAS, hdisjA⟩
      have hBC : B ≠ C := by
        intro hEq
        have hdisjC : A ∩ C = ∅ := by
          have htmp := hdisjA
          rw [hEq] at htmp
          exact htmp
        exact hANe (huniq A hAS hdisjC)
      rw [Finset.mem_erase]
      exact ⟨hBC, hBmemNS⟩
    have hNRle : (N R).card ≤ ((N S).erase C).card := Finset.card_le_card hNRsubErase
    have hEraseCard : ((N S).erase C).card = (N S).card - 1 := Finset.card_erase_of_mem hCmemNS
    have hNpos : 0 < (N S).card := Finset.card_pos.mpr ⟨C, hCmemNS⟩
    have hproperIneq : R.card ≤ (N R).card := hproper R hRproper
    omega
end D07
namespace D08
theorem full_cover_pair_block_yields_singleton_trace_match_or_full_trace_reduction (F : Finset (Finset α)) (T P Q M : Finset α) (a b : α) (hc : UC F) (hQ : Q ∈ F) (hQtr : Q ∩ T = {a, b}) (hPtr : P ∩ T = {a, b}) (hQmax : ∀ R ∈ F, R ∩ T = {a, b} → Q ⊂ R → R ⊆ P → R = P) (hM : M ∈ F) (hMtr : M ∩ T = {a}) (hPabs : ∀ R ∈ F, R ∩ T ⊆ {a, b} → R ⊆ P) (hQltP : Q ⊂ P) (hblock : P \ Q ⊆ M) : (M ∪ T = P ∪ T ∧ P = M ∪ {b}) ∨ (M ∪ T ⊂ P ∪ T ∧ Q ∪ T ⊂ P ∪ T ∧ (Q ∪ T) ∪ (M ∪ T) = P ∪ T) := by
    have hQsubP : Q ⊆ P := (Finset.ssubset_iff_subset_ne.mp hQltP).1
    have hMtr_sub : M ∩ T ⊆ ({a, b} : Finset α) := by
      rw [hMtr]
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      simp
    have hMsubP : M ⊆ P := hPabs M hM hMtr_sub
    have hQMmem : Q ∪ M ∈ F := hc Q hQ M hM
    have hQMtr : (Q ∪ M) ∩ T = {a, b} := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxQM, hxT⟩
        rcases Finset.mem_union.mp hxQM with hxQ | hxM
        · have hxQT : x ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hxQ, hxT⟩
          rw [hQtr] at hxQT
          exact hxQT
        · have hxMT : x ∈ M ∩ T := Finset.mem_inter.mpr ⟨hxM, hxT⟩
          rw [hMtr] at hxMT
          rw [Finset.mem_singleton] at hxMT
          rw [hxMT]
          simp
      · intro hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hxa | hxb
        · rw [hxa]
          have haQT : a ∈ Q ∩ T := by
            rw [hQtr]
            simp
          rcases Finset.mem_inter.mp haQT with ⟨haQ, haT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haQ), haT⟩
        · rw [hxb]
          have hbQT : b ∈ Q ∩ T := by
            rw [hQtr]
            simp
          rcases Finset.mem_inter.mp hbQT with ⟨hbQ, hbT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hbQ), hbT⟩
    obtain ⟨p, hpQ, hpins⟩ := Finset.ssubset_iff.mp hQltP
    have hpP : p ∈ P := hpins (by simp)
    have hpPQ : p ∈ P \ Q := Finset.mem_sdiff.mpr ⟨hpP, hpQ⟩
    have hpM : p ∈ M := hblock hpPQ
    have hQssubQM : Q ⊂ Q ∪ M := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_left, ?_⟩
      intro heq
      have hpQM : p ∈ Q ∪ M := Finset.mem_union.mpr (Or.inr hpM)
      rw [← heq] at hpQM
      exact hpQ hpQM
    have hQMsubP : Q ∪ M ⊆ P := Finset.union_subset hQsubP hMsubP
    have hQM : Q ∪ M = P := hQmax (Q ∪ M) hQMmem hQMtr hQssubQM hQMsubP
    by_cases hEq : M ∪ T = P ∪ T
    · left
      refine ⟨hEq, ?_⟩
      apply subset_antisymm
      · intro x hxP
        have hxMT : x ∈ M ∪ T := by
          have hxPT : x ∈ P ∪ T := Finset.mem_union.mpr (Or.inl hxP)
          rw [← hEq] at hxPT
          exact hxPT
        rcases Finset.mem_union.mp hxMT with hxM | hxT
        · exact Finset.mem_union.mpr (Or.inl hxM)
        · have hxPT : x ∈ P ∩ T := Finset.mem_inter.mpr ⟨hxP, hxT⟩
          rw [hPtr] at hxPT
          rw [Finset.mem_insert, Finset.mem_singleton] at hxPT
          rcases hxPT with hxa | hxb
          · rw [hxa]
            have haM : a ∈ M := by
              have haMT : a ∈ M ∩ T := by
                rw [hMtr]
                simp
              exact (Finset.mem_inter.mp haMT).1
            exact Finset.mem_union.mpr (Or.inl haM)
          · rw [hxb]
            exact Finset.mem_union.mpr (Or.inr (by simp))
      · intro x hx
        rcases Finset.mem_union.mp hx with hxM | hxb
        · exact hMsubP hxM
        · have hbP : b ∈ P := by
            have hbPT : b ∈ P ∩ T := by
              rw [hPtr]
              simp
            exact (Finset.mem_inter.mp hbPT).1
          rw [Finset.mem_singleton] at hxb
          rw [hxb]
          exact hbP
    · right
      have hMsub : M ∪ T ⊆ P ∪ T := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxM | hxT
        · exact Finset.mem_union.mpr (Or.inl (hMsubP hxM))
        · exact Finset.mem_union.mpr (Or.inr hxT)
      have hMssub : M ∪ T ⊂ P ∪ T := Finset.ssubset_iff_subset_ne.mpr ⟨hMsub, hEq⟩
      have hQsubPT : Q ∪ T ⊆ P ∪ T := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxQ | hxT
        · exact Finset.mem_union.mpr (Or.inl (hQsubP hxQ))
        · exact Finset.mem_union.mpr (Or.inr hxT)
      have hQne : Q ∪ T ≠ P ∪ T := by
        intro heqQ
        have hPsubQ : P ⊆ Q := by
          intro x hxP
          have hxPT : x ∈ P ∪ T := Finset.mem_union.mpr (Or.inl hxP)
          rw [← heqQ] at hxPT
          rcases Finset.mem_union.mp hxPT with hxQ | hxT
          · exact hxQ
          · have hxPIT : x ∈ P ∩ T := Finset.mem_inter.mpr ⟨hxP, hxT⟩
            rw [hPtr] at hxPIT
            have hxQIT : x ∈ Q ∩ T := by
              rw [hQtr]
              exact hxPIT
            exact (Finset.mem_inter.mp hxQIT).1
        have hPQ : P = Q := subset_antisymm hPsubQ hQsubP
        have hQneP : Q ≠ P := (Finset.ssubset_iff_subset_ne.mp hQltP).2
        exact hQneP hPQ.symm
      have hQssub : Q ∪ T ⊂ P ∪ T := Finset.ssubset_iff_subset_ne.mpr ⟨hQsubPT, hQne⟩
      have hunion : (Q ∪ T) ∪ (M ∪ T) = P ∪ T := by
        have htemp : (Q ∪ T) ∪ (M ∪ T) = (Q ∪ M) ∪ T := by
          ext x
          simp only [Finset.mem_union]
          constructor
          · intro h
            rcases h with hleft | hright
            · rcases hleft with hxQ | hxT
              · exact Or.inl (Or.inl hxQ)
              · exact Or.inr hxT
            · rcases hright with hxM | hxT
              · exact Or.inl (Or.inr hxM)
              · exact Or.inr hxT
          · intro h
            rcases h with hleft | hxT
            · rcases hleft with hxQ | hxM
              · exact Or.inl (Or.inl hxQ)
              · exact Or.inr (Or.inl hxM)
            · exact Or.inl (Or.inr hxT)
        rw [hQM] at htemp
        exact htemp
      exact ⟨hMssub, hQssub, hunion⟩
end D08
namespace D08
theorem strict_pair_cover_fiber_over_Q_charged_to_singleton_b (F : Finset (Finset α)) (T P Q M A : Finset α) (a b : α) (hc : UC F) (hM : M ∈ F) (hQ : Q ∈ F) (hA : A ∈ F) (hab : a ≠ b) (hMtr : M ∩ T = {a}) (hQtr : Q ∩ T = {a, b}) (hQM : Q ∪ M = P) (hstrict : M ∪ T ⊂ P ∪ T) (hMmax : ∀ C ∈ F, C ∩ T = {a} → C ⊆ M) (hAsub : A ∩ T ⊆ {a, b}) (hsame : A ∪ T = Q ∪ T) : A = Q ∨ A ∩ T = {b} := by
    by_cases hb : b ∈ A ∩ T
    · by_cases ha : a ∈ A ∩ T
      · left
        have hAtrace : A ∩ T = {a, b} := by
          apply Finset.ext
          intro x
          constructor
          · intro hx
            have hxab : x ∈ ({a, b} : Finset α) := hAsub hx
            rw [Finset.mem_insert, Finset.mem_singleton] at hxab
            rcases hxab with hxa | hxb
            · rw [hxa]
              exact Finset.mem_insert.mpr (Or.inl rfl)
            · rw [hxb]
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          · intro hx
            rw [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxa | hxb
            · rw [hxa]
              exact ha
            · rw [hxb]
              exact hb
        have htraceEq : A ∩ T = Q ∩ T := by
          rw [hAtrace, hQtr]
        have hAeqQ : A = Q := by
          apply Finset.ext
          intro x
          constructor
          · intro hx
            by_cases hxT : x ∈ T
            · have hxAT : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
              rw [htraceEq] at hxAT
              exact (Finset.mem_inter.mp hxAT).1
            · have hxU : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hx)
              rw [hsame] at hxU
              rcases Finset.mem_union.mp hxU with hxQ | hxT'
              · exact hxQ
              · exact False.elim (hxT hxT')
          · intro hx
            by_cases hxT : x ∈ T
            · have hxQT : x ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
              rw [← htraceEq] at hxQT
              exact (Finset.mem_inter.mp hxQT).1
            · have hxU : x ∈ Q ∪ T := Finset.mem_union.mpr (Or.inl hx)
              rw [← hsame] at hxU
              rcases Finset.mem_union.mp hxU with hxA | hxT'
              · exact hxA
              · exact False.elim (hxT hxT')
        exact hAeqQ
      · right
        apply Finset.ext
        intro x
        constructor
        · intro hx
          have hxab : x ∈ ({a, b} : Finset α) := hAsub hx
          rw [Finset.mem_insert, Finset.mem_singleton] at hxab
          rcases hxab with hxa | hxb
          · exfalso
            apply ha
            rw [← hxa]
            exact hx
          · rw [Finset.mem_singleton]
            exact hxb
        · intro hx
          rw [Finset.mem_singleton] at hx
          rw [hx]
          exact hb
    · exfalso
      have hsubA : A ∩ T ⊆ {a} := by
        intro x hx
        have hxab : x ∈ ({a, b} : Finset α) := hAsub hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hxab
        rcases hxab with hxa | hxb
        · rw [Finset.mem_singleton]
          exact hxa
        · exfalso
          apply hb
          rw [← hxb]
          exact hx
      have hAMmem : A ∪ M ∈ F := hc A hA M hM
      have hAMtr : (A ∪ M) ∩ T = {a} := by
        apply Finset.ext
        intro x
        constructor
        · intro hx
          rcases Finset.mem_inter.mp hx with ⟨hxAM, hxT⟩
          rcases Finset.mem_union.mp hxAM with hxA | hxM
          · have hxAT : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
            exact hsubA hxAT
          · have hxMT : x ∈ M ∩ T := Finset.mem_inter.mpr ⟨hxM, hxT⟩
            rw [hMtr] at hxMT
            exact hxMT
        · intro hx
          rw [Finset.mem_singleton] at hx
          rw [hx]
          have haMT : a ∈ M ∩ T := by
            rw [hMtr]
            exact Finset.mem_singleton.mpr rfl
          rcases Finset.mem_inter.mp haMT with ⟨haM, haT⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr haM), haT⟩
      have hAMsubM : A ∪ M ⊆ M := hMmax (A ∪ M) hAMmem hAMtr
      have hAsubM : A ⊆ M := by
        intro x hxA
        exact hAMsubM (Finset.mem_union.mpr (Or.inl hxA))
      have hPT : P ∪ T = M ∪ T := by
        rw [← hQM]
        apply Finset.ext
        intro x
        constructor
        · intro hx
          rcases Finset.mem_union.mp hx with hxQM | hxT
          · rcases Finset.mem_union.mp hxQM with hxQ | hxM
            · have hxU : x ∈ Q ∪ T := Finset.mem_union.mpr (Or.inl hxQ)
              rw [← hsame] at hxU
              rcases Finset.mem_union.mp hxU with hxA | hxT'
              · exact Finset.mem_union.mpr (Or.inl (hAsubM hxA))
              · exact Finset.mem_union.mpr (Or.inr hxT')
            · exact Finset.mem_union.mpr (Or.inl hxM)
          · exact Finset.mem_union.mpr (Or.inr hxT)
        · intro hx
          rcases Finset.mem_union.mp hx with hxM | hxT
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hxM)))
          · exact Finset.mem_union.mpr (Or.inr hxT)
      have hne : M ∪ T ≠ P ∪ T := (Finset.ssubset_iff_subset_ne.mp hstrict).2
      exact hne hPT.symm
end D08
namespace D09
theorem absent_pair_incomparable_absorbers_full_trace_multiplicity (F : Finset (Finset α)) (T M N : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTeq : T = {a, b, c}) (hcard : T.card = 3) (hM : M ∈ F) (hMtrace : M ∩ T = {a, c}) (hN : N ∈ F) (hNtrace : N ∩ T = {b, c}) (hMmax : ∀ A ∈ F, A ∩ T ⊆ {a, c} → A ⊆ M) (hNmax : ∀ A ∈ F, A ∩ T ⊆ {b, c} → A ⊆ N) (hnoab : ∀ A ∈ F, A ∩ T ≠ {a, b}) : (¬ (∃ A ∈ F, A ∩ T = {a} ∧ (∃ B ∈ F, B ∩ T = {b}))) ∧ (∀ A ∈ F, (A ∩ T = ∅ ∨ A ∩ T = {c}) → A \ T ⊆ (M \ T) ∩ (N \ T)) ∧ ((M \ T ⊆ N \ T) ∨ (N \ T ⊆ M \ T) ∨ (¬ (M \ T ⊆ N \ T) ∧ ¬ (N \ T ⊆ M \ T) ∧ 4 ≤ (F.filter (fun A => A ∩ T = T)).card ∧ ((∃ A ∈ F, (A ∩ T = ∅ ∨ A ∩ T = {c}) ∧ (A \ T).Nonempty) → 5 ≤ (F.filter (fun A => A ∩ T = T)).card))) := by
    have hNoSingle : ¬ (∃ A ∈ F, A ∩ T = {a} ∧ (∃ B ∈ F, B ∩ T = {b})) := by
      rintro ⟨A, hAF, hAtr, B, hBF, hBtr⟩
      have hUnionF : A ∪ B ∈ F := hc A hAF B hBF
      have hTrace : (A ∪ B) ∩ T = ({a, b} : Finset α) := by
        calc
          (A ∪ B) ∩ T = (A ∩ T) ∪ (B ∩ T) := Finset.union_inter_distrib_right A B T
          _ = ({a} : Finset α) ∪ ({b} : Finset α) := by rw [hAtr, hBtr]
          _ = ({a, b} : Finset α) := by
            ext x
            simp
      exact hnoab (A ∪ B) hUnionF hTrace
    have hConfine : ∀ A ∈ F, (A ∩ T = ∅ ∨ A ∩ T = {c}) → A \ T ⊆ (M \ T) ∩ (N \ T) := by
      intro A hAF htr
      have hsubAC : A ∩ T ⊆ ({a, c} : Finset α) := by
        rcases htr with h0 | hcset
        · rw [h0]
          exact Finset.empty_subset _
        · rw [hcset]
          intro x hx
          rw [Finset.mem_singleton] at hx
          rw [hx]
          simp
      have hsubBC : A ∩ T ⊆ ({b, c} : Finset α) := by
        rcases htr with h0 | hcset
        · rw [h0]
          exact Finset.empty_subset _
        · rw [hcset]
          intro x hx
          rw [Finset.mem_singleton] at hx
          rw [hx]
          simp
      have hAM : A ⊆ M := hMmax A hAF hsubAC
      have hAN : A ⊆ N := hNmax A hAF hsubBC
      intro x hx
      have hxA : x ∈ A := (Finset.mem_sdiff.mp hx).1
      have hxT : x ∉ T := (Finset.mem_sdiff.mp hx).2
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hAM hxA, hxT⟩, Finset.mem_sdiff.mpr ⟨hAN hxA, hxT⟩⟩
    have hThird : (M \ T ⊆ N \ T) ∨ (N \ T ⊆ M \ T) ∨ (¬ (M \ T ⊆ N \ T) ∧ ¬ (N \ T ⊆ M \ T) ∧ 4 ≤ (F.filter (fun A => A ∩ T = T)).card ∧ ((∃ A ∈ F, (A ∩ T = ∅ ∨ A ∩ T = {c}) ∧ (A \ T).Nonempty) → 5 ≤ (F.filter (fun A => A ∩ T = T)).card)) := by
      by_cases hMN : M \ T ⊆ N \ T
      · exact Or.inl hMN
      · by_cases hNM : N \ T ⊆ M \ T
        · exact Or.inr (Or.inl hNM)
        · have hnotMN : ∃ x, x ∈ M \ T ∧ x ∉ N \ T := by
            by_contra h
            apply hMN
            intro x hx
            by_contra hxN
            exact h ⟨x, hx, hxN⟩
          have hnotNM : ∃ x, x ∈ N \ T ∧ x ∉ M \ T := by
            by_contra h
            apply hNM
            intro x hx
            by_contra hxM
            exact h ⟨x, hx, hxM⟩
          obtain ⟨xM, hxMmem, hxMnotN⟩ := hnotMN
          obtain ⟨xN, hxNmem, hxNnotM⟩ := hnotNM
          have hxM : xM ∈ M := (Finset.mem_sdiff.mp hxMmem).1
          have hxMT : xM ∉ T := (Finset.mem_sdiff.mp hxMmem).2
          have hxN : xN ∈ N := (Finset.mem_sdiff.mp hxNmem).1
          have hxNT : xN ∉ T := (Finset.mem_sdiff.mp hxNmem).2
          have hMTF : M ∪ T ∈ F := hc M hM T hT
          have hNTF : N ∪ T ∈ F := hc N hN T hT
          have hMNF : M ∪ N ∈ F := hc M hM N hN
          have hMTtrace : (M ∪ T) ∩ T = T := by
            ext x
            constructor
            · intro hx
              exact (Finset.mem_inter.mp hx).2
            · intro hx
              exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hx), hx⟩
          have hNTtrace : (N ∪ T) ∩ T = T := by
            ext x
            constructor
            · intro hx
              exact (Finset.mem_inter.mp hx).2
            · intro hx
              exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hx), hx⟩
          have hMNtrace : (M ∪ N) ∩ T = T := by
            calc
              (M ∪ N) ∩ T = (M ∩ T) ∪ (N ∩ T) := Finset.union_inter_distrib_right M N T
              _ = ({a, c} : Finset α) ∪ ({b, c} : Finset α) := by rw [hMtrace, hNtrace]
              _ = T := by
                rw [hTeq]
                ext x
                simp [or_assoc, or_left_comm, or_comm]
          let Q : Finset (Finset α) := F.filter (fun A => A ∩ T = T)
          have hTQ : T ∈ Q := by
            simp only [Q, Finset.mem_filter]
            exact ⟨hT, Finset.inter_self T⟩
          have hMTQ : M ∪ T ∈ Q := by
            simp only [Q, Finset.mem_filter]
            exact ⟨hMTF, hMTtrace⟩
          have hNTQ : N ∪ T ∈ Q := by
            simp only [Q, Finset.mem_filter]
            exact ⟨hNTF, hNTtrace⟩
          have hMNQ : M ∪ N ∈ Q := by
            simp only [Q, Finset.mem_filter]
            exact ⟨hMNF, hMNtrace⟩
          have hMTneT : M ∪ T ≠ T := by
            intro hEq
            have hx : xM ∈ M ∪ T := Finset.mem_union.mpr (Or.inl hxM)
            rw [hEq] at hx
            exact hxMT hx
          have hNTneT : N ∪ T ≠ T := by
            intro hEq
            have hx : xN ∈ N ∪ T := Finset.mem_union.mpr (Or.inl hxN)
            rw [hEq] at hx
            exact hxNT hx
          have hMNneT : M ∪ N ≠ T := by
            intro hEq
            have hx : xM ∈ M ∪ N := Finset.mem_union.mpr (Or.inl hxM)
            rw [hEq] at hx
            exact hxMT hx
          have hMTneNT : M ∪ T ≠ N ∪ T := by
            intro hEq
            have hx : xM ∈ M ∪ T := Finset.mem_union.mpr (Or.inl hxM)
            rw [hEq] at hx
            rcases Finset.mem_union.mp hx with hxNmem | hxTmem
            · exact hxMnotN (Finset.mem_sdiff.mpr ⟨hxNmem, hxMT⟩)
            · exact hxMT hxTmem
          have hMNneMT : M ∪ N ≠ M ∪ T := by
            intro hEq
            have hx : xN ∈ M ∪ N := Finset.mem_union.mpr (Or.inr hxN)
            rw [hEq] at hx
            rcases Finset.mem_union.mp hx with hxMmem | hxTmem
            · exact hxNnotM (Finset.mem_sdiff.mpr ⟨hxMmem, hxNT⟩)
            · exact hxNT hxTmem
          have hMNneNT : M ∪ N ≠ N ∪ T := by
            intro hEq
            have hx : xM ∈ M ∪ N := Finset.mem_union.mpr (Or.inl hxM)
            rw [hEq] at hx
            rcases Finset.mem_union.mp hx with hxNmem | hxTmem
            · exact hxMnotN (Finset.mem_sdiff.mpr ⟨hxNmem, hxMT⟩)
            · exact hxMT hxTmem
          let S4 : Finset (Finset α) := {M ∪ N, M ∪ T, N ∪ T, T}
          have hS4sub : S4 ⊆ Q := by
            intro X hX
            simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hX
            rcases hX with rfl | rfl | rfl | rfl
            · exact hMNQ
            · exact hMTQ
            · exact hNTQ
            · exact hTQ
          have hS4card : S4.card = 4 := by
            simp [S4, hMNneMT, hMNneNT, hMNneT, hMTneNT, hMTneT, hNTneT]
          have h4 : 4 ≤ Q.card := by
            have hle : S4.card ≤ Q.card := Finset.card_le_card hS4sub
            simpa [hS4card] using hle
          have hfive : (∃ A ∈ F, (A ∩ T = ∅ ∨ A ∩ T = {c}) ∧ (A \ T).Nonempty) → 5 ≤ Q.card := by
            intro hexA
            obtain ⟨A, hAF, hAtr, hAnonempty⟩ := hexA
            have hAsubInter : A \ T ⊆ (M \ T) ∩ (N \ T) := hConfine A hAF hAtr
            have hAsubM : A \ T ⊆ M \ T := by
              intro x hx
              exact (Finset.mem_inter.mp (hAsubInter hx)).1
            have hAsubN : A \ T ⊆ N \ T := by
              intro x hx
              exact (Finset.mem_inter.mp (hAsubInter hx)).2
            obtain ⟨z, hz⟩ := hAnonempty
            have hATF : A ∪ T ∈ F := hc A hAF T hT
            have hATtrace : (A ∪ T) ∩ T = T := by
              ext x
              constructor
              · intro hx
                exact (Finset.mem_inter.mp hx).2
              · intro hx
                exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hx), hx⟩
            have hATQ : A ∪ T ∈ Q := by
              simp only [Q, Finset.mem_filter]
              exact ⟨hATF, hATtrace⟩
            have hxMnotAUT : xM ∉ A ∪ T := by
              intro hxU
              rcases Finset.mem_union.mp hxU with hxA | hxTin
              · have hxAdiff : xM ∈ A \ T := Finset.mem_sdiff.mpr ⟨hxA, hxMT⟩
                exact hxMnotN (hAsubN hxAdiff)
              · exact hxMT hxTin
            have hxNnotAUT : xN ∉ A ∪ T := by
              intro hxU
              rcases Finset.mem_union.mp hxU with hxA | hxTin
              · have hxAdiff : xN ∈ A \ T := Finset.mem_sdiff.mpr ⟨hxA, hxNT⟩
                exact hxNnotM (hAsubM hxAdiff)
              · exact hxNT hxTin
            have hATneMN : A ∪ T ≠ M ∪ N := by
              intro hEq
              have hx : xM ∈ M ∪ N := Finset.mem_union.mpr (Or.inl hxM)
              rw [← hEq] at hx
              exact hxMnotAUT hx
            have hATneMT : A ∪ T ≠ M ∪ T := by
              intro hEq
              have hx : xM ∈ M ∪ T := Finset.mem_union.mpr (Or.inl hxM)
              rw [← hEq] at hx
              exact hxMnotAUT hx
            have hATneNT : A ∪ T ≠ N ∪ T := by
              intro hEq
              have hx : xN ∈ N ∪ T := Finset.mem_union.mpr (Or.inl hxN)
              rw [← hEq] at hx
              exact hxNnotAUT hx
            have hATneT : A ∪ T ≠ T := by
              intro hEq
              have hzU : z ∈ A ∪ T := Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hz).1)
              rw [hEq] at hzU
              exact (Finset.mem_sdiff.mp hz).2 hzU
            let S5 : Finset (Finset α) := {A ∪ T, M ∪ N, M ∪ T, N ∪ T, T}
            have hS5sub : S5 ⊆ Q := by
              intro X hX
              simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hX
              rcases hX with rfl | rfl | rfl | rfl | rfl
              · exact hATQ
              · exact hMNQ
              · exact hMTQ
              · exact hNTQ
              · exact hTQ
            have hS5card : S5.card = 5 := by
              simp [S5, hATneMN, hATneMT, hATneNT, hATneT, hMNneMT, hMNneNT, hMNneT, hMTneNT, hMTneT, hNTneT]
            have hle : S5.card ≤ Q.card := Finset.card_le_card hS5sub
            simpa [hS5card] using hle
          have h4' : 4 ≤ (F.filter (fun A => A ∩ T = T)).card := by
            simpa [Q] using h4
          have hfive' : (∃ A ∈ F, (A ∩ T = ∅ ∨ A ∩ T = {c}) ∧ (A \ T).Nonempty) → 5 ≤ (F.filter (fun A => A ∩ T = T)).card := by
            simpa [Q] using hfive
          exact Or.inr (Or.inr ⟨hMN, hNM, h4', hfive'⟩)
    exact ⟨hNoSingle, hConfine, hThird⟩
end D09
namespace D02
theorem unique_full_private_trace_dichotomy (C M : Finset (Finset α)) (T A : Finset α) (p : Finset α → α) (hTcard : T.card = 3) (hno_pair : ∀ D ∈ C, (D ∩ T).card ≠ 2) (hcof : ∀ D ∈ C, ∃ Q ∈ M, D ⊆ Q) (hpriv : ∀ Q ∈ M, p Q ∉ Q ∧ ∀ R ∈ M, R ≠ Q → p Q ∈ R) (hA : A ∈ M) (hTA : T ⊆ A) (huniq : ∀ B ∈ M, T ⊆ B → B = A) : (∀ D ∈ C, p A ∈ D → (D ∩ T).card ≤ 1) ∧ (∀ D ∈ C, D ∩ T = T → p A ∉ D) := by
    constructor
    · intro D hDC hpAD
      rcases hcof D hDC with ⟨Q, hQM, hDQ⟩
      have hpAQ : p A ∈ Q := hDQ hpAD
      have hnotA : p A ∉ A := (hpriv A hA).1
      have hQneA : Q ≠ A := by
        intro hQA
        exact hnotA (by simpa [hQA] using hpAQ)
      have hnotTQ : ¬ T ⊆ Q := by
        intro hTQ
        exact hQneA (huniq Q hQM hTQ)
      have hsub : D ∩ T ⊆ T := by
        intro x hx
        exact (Finset.mem_inter.mp hx).2
      have hle3 : (D ∩ T).card ≤ 3 := by
        calc
          (D ∩ T).card ≤ T.card := Finset.card_le_card hsub
          _ = 3 := hTcard
      have hne2 : (D ∩ T).card ≠ 2 := hno_pair D hDC
      have hne3 : (D ∩ T).card ≠ 3 := by
        intro hc3
        have hcardle : T.card ≤ (D ∩ T).card := by omega
        have heq : D ∩ T = T :=
          (Finset.subset_iff_eq_of_card_le hcardle).mp hsub
        have hTsubD : T ⊆ D := by
          intro x hxT
          have hxI : x ∈ D ∩ T := by simpa [heq] using hxT
          exact (Finset.mem_inter.mp hxI).1
        exact hnotTQ (fun x hx => hDQ (hTsubD hx))
      omega
    · intro D hDC hDT
      rcases hcof D hDC with ⟨Q, hQM, hDQ⟩
      have hTsubD : T ⊆ D := by
        intro x hxT
        have hxI : x ∈ D ∩ T := by simpa [hDT] using hxT
        exact (Finset.mem_inter.mp hxI).1
      have hTsubQ : T ⊆ Q := fun x hx => hDQ (hTsubD hx)
      have hQA : Q = A := huniq Q hQM hTsubQ
      have hDsubA : D ⊆ A := by
        intro x hx
        have hxQ : x ∈ Q := hDQ hx
        exact hQA ▸ hxQ
      intro hpAD
      exact (hpriv A hA).1 (hDsubA hpAD)
end D02
namespace D03
theorem no_winner_triple_forces_global_x_free_absorber_and_frequency_dominance (F : Finset (Finset α)) (T : Finset α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hnw : ¬ Winner F) : ∃ x : α, ∃ M : Finset α, x ∉ T ∧ M ∈ F ∧ x ∉ M ∧ T ⊂ M ∧ (∀ A ∈ F, x ∉ A → A ⊆ M) ∧ (∀ y : α, y ∉ M → freq F y ≤ freq F x) := by
    classical
    rcases Frankl.Transferred.nonwinner_triple_forces_outside_row_missing_point F T hc hT hTcard hnw with ⟨A, hAF, hAout, hAneT⟩
    have hAoutA : (A \ T).Nonempty := hAout
    have hstrict : ∃ x : α, x ∉ T ∧ ∃ E : Finset α, E ∈ F ∧ T ⊂ E ∧ x ∉ E := by
      by_contra hcon
      have hfull : ∀ x : α, x ∉ T → ∀ E : Finset α, E ∈ F → T ⊂ E → x ∈ E := by
        intro x hxT E hEF hTE
        by_contra hxE
        exact hcon ⟨x, hxT, E, hEF, hTE, hxE⟩
      rcases hAout with ⟨u, hu⟩
      have huA : u ∈ A := (Finset.mem_sdiff.mp hu).1
      have huT : u ∉ T := (Finset.mem_sdiff.mp hu).2
      have h_union_strict : ∀ B : Finset α, (B \ T).Nonempty → T ⊂ B ∪ T := by
        intro B hBout
        rcases hBout with ⟨v, hv⟩
        have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
        have hvT : v ∉ T := (Finset.mem_sdiff.mp hv).2
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro t ht
          exact Finset.mem_union_right B ht
        · intro hEq
          have hvU : v ∈ B ∪ T := Finset.mem_union_left T hvB
          rw [← hEq] at hvU
          exact hvT hvU
      have hallOutsideMembers : ∀ B : Finset α, B ∈ F → (B \ T).Nonempty → ∀ x : α, x ∉ T → x ∈ B := by
        intro B hBF hBout x hxT
        have hBU : T ⊂ B ∪ T := h_union_strict B hBout
        have hxU : x ∈ B ∪ T := hfull x hxT (B ∪ T) (hc B hBF T hT) hBU
        rcases Finset.mem_union.mp hxU with hxB | hxTmem
        · exact hxB
        · exact absurd hxTmem hxT
      have hAUF : A ∪ T ∈ F := hc A hAF T hT
      have hAUout : ((A ∪ T) \ T).Nonempty :=
        ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_union_left T huA, huT⟩⟩
      have hAEne : A ≠ A ∪ T := by
        intro hEq
        have hTsubA : T ⊆ A := by
          intro t ht
          have htU : t ∈ A ∪ T := Finset.mem_union_right A ht
          rw [← hEq] at htU
          exact htU
        exact hAneT (Finset.inter_eq_right.mpr hTsubA)
      let Out : Finset (Finset α) := F.filter (fun B => (B \ T).Nonempty)
      let In : Finset (Finset α) := F.filter (fun B => ¬ (B \ T).Nonempty)
      have hOutge : 2 ≤ Out.card := by
        have hpairsub : ({A, A ∪ T} : Finset (Finset α)) ⊆ Out := by
          intro B hB
          simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hAF, hAoutA⟩
          · exact Finset.mem_filter.mpr ⟨hAUF, hAUout⟩
        have hpaircard : ({A, A ∪ T} : Finset (Finset α)).card = 2 := by
          have hAEne' : A ∪ T ≠ A := Ne.symm hAEne
          simp [hAEne, hAEne']
        have hle := Finset.card_le_card hpairsub
        omega
      have hIn_cases : ∀ B : Finset α, B ∈ In → B = ∅ ∨ B = T := by
        intro B hBIn
        have hBF : B ∈ F := (Finset.mem_filter.mp hBIn).1
        have hnotOut : ¬ (B \ T).Nonempty := (Finset.mem_filter.mp hBIn).2
        have hBsub : B ⊆ T := by
          intro b hb
          by_contra hbT
          exact hnotOut ⟨b, Finset.mem_sdiff.mpr ⟨hb, hbT⟩⟩
        by_cases hBempty : B = ∅
        · exact Or.inl hBempty
        · right
          by_contra hBneT
          have hBssub : B ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, hBneT⟩
          have hcardlt : B.card < 3 := by
            have hlt := Finset.card_lt_card hBssub
            rwa [hTcard] at hlt
          have hcardpos : 0 < B.card :=
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBempty)
          have hcard12 : B.card = 1 ∨ B.card = 2 := by omega
          rcases hcard12 with hc1 | hc2
          · rcases Finset.card_eq_one.mp hc1 with ⟨a, hBa⟩
            rw [hBa] at hBF
            exact hnw ⟨a, singleton_abundant F hc a hBF⟩
          · rcases Finset.card_eq_two.mp hc2 with ⟨a, b, hab, hBab⟩
            rw [hBab] at hBF
            rcases pair_abundant F hc a b hab hBF with ha | hb
            · exact hnw ⟨a, ha⟩
            · exact hnw ⟨b, hb⟩
      have hInsub : In ⊆ insert T ({∅} : Finset (Finset α)) := by
        intro B hBIn
        rcases hIn_cases B hBIn with hB0 | hBT
        · simp [hB0]
        · simp [hBT]
      have hInle : In.card ≤ 2 := by
        have h1 := Finset.card_le_card hInsub
        have h2 := Finset.card_insert_le T ({∅} : Finset (Finset α))
        have h3 : ({∅} : Finset (Finset α)).card = 1 := Finset.card_singleton ∅
        omega
      have hfreq : freq F u = Out.card := by
        unfold freq
        have hfilterEq : F.filter (fun B => u ∈ B) = Out := by
          ext B
          constructor
          · intro hB
            have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
            have huB : u ∈ B := (Finset.mem_filter.mp hB).2
            have hBout : (B \ T).Nonempty :=
              ⟨u, Finset.mem_sdiff.mpr ⟨huB, huT⟩⟩
            exact Finset.mem_filter.mpr ⟨hBF, hBout⟩
          · intro hB
            have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
            have hBout : (B \ T).Nonempty := (Finset.mem_filter.mp hB).2
            have huB : u ∈ B := hallOutsideMembers B hBF hBout u huT
            exact Finset.mem_filter.mpr ⟨hBF, huB⟩
        rw [hfilterEq]
      have hnotAb : ¬ Abundant F u := by
        intro hAu
        exact hnw ⟨u, hAu⟩
      have hlt : 2 * freq F u < F.card := by
        unfold Abundant at hnotAb
        exact Nat.lt_of_not_ge hnotAb
      have hdisj : Disjoint Out In := by
        rw [Finset.disjoint_left]
        intro B hBO hBI
        exact (Finset.mem_filter.mp hBI).2 (Finset.mem_filter.mp hBO).2
      have hunion : Out ∪ In = F := by
        ext B
        constructor
        · intro hB
          rcases Finset.mem_union.mp hB with hBO | hBI
          · exact (Finset.mem_filter.mp hBO).1
          · exact (Finset.mem_filter.mp hBI).1
        · intro hBF
          apply Finset.mem_union.mpr
          by_cases hp : (B \ T).Nonempty
          · left
            exact Finset.mem_filter.mpr ⟨hBF, hp⟩
          · right
            exact Finset.mem_filter.mpr ⟨hBF, hp⟩
      have hsum : Out.card + In.card = F.card := by
        have hcu := Finset.card_union_of_disjoint hdisj
        rw [hunion] at hcu
        exact hcu.symm
      have hgt : Out.card < In.card := by
        rw [hfreq] at hlt
        omega
      omega
    rcases hstrict with ⟨x, hxT, E, hEF, hTE, hxE⟩
    rcases Frankl.D01.uc_exists_maximal_avoiding_member F hc x T hT hxT with ⟨M, hMF, hxM, hTM, habs⟩
    have hEM : E ⊆ M := habs E hEF hxE
    have hTEparts := Finset.ssubset_iff_subset_ne.mp hTE
    have hTneM : T ≠ M := by
      intro hEq
      have hEsubT : E ⊆ T := by
        intro e he
        have heM : e ∈ M := hEM he
        rw [← hEq] at heM
        exact heM
      exact hTEparts.2 (Finset.Subset.antisymm hTEparts.1 hEsubT)
    have hTstrictM : T ⊂ M := Finset.ssubset_iff_subset_ne.mpr ⟨hTM, hTneM⟩
    have hdom : ∀ y : α, y ∉ M → freq F y ≤ freq F x := by
      intro y hyM
      unfold freq
      apply Finset.card_le_card
      intro A hAy
      have hAF : A ∈ F := (Finset.mem_filter.mp hAy).1
      have hyA : y ∈ A := (Finset.mem_filter.mp hAy).2
      have hxA : x ∈ A := by
        by_contra hxnot
        have hAM : A ⊆ M := habs A hAF hxnot
        exact hyM (hAM hyA)
      exact Finset.mem_filter.mpr ⟨hAF, hxA⟩
    exact ⟨x, M, hxT, hMF, hxM, hTstrictM, habs, hdom⟩
end D03
namespace D06
theorem pair_trace_subrow_triple_trace_support_or_avoider_gap (F : Finset (Finset α)) (T Ma Mb Mc Q : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hTcard : T.card = 3) (hMa : Ma ∈ F) (hMb : Mb ∈ F) (hMc : Mc ∈ F) (haMa : a ∉ Ma) (hbMb : b ∉ Mb) (hcMc : c ∉ Mc) (hmaxa : ∀ A ∈ F, a ∉ A → A ⊆ Ma) (hmaxb : ∀ A ∈ F, b ∉ A → A ⊆ Mb) (hmaxc : ∀ A ∈ F, c ∉ A → A ⊆ Mc) (hQ : Q ∈ F) (hQtr : Q ∩ T = {a, b}) (hQsub : Q ⊂ Mc) (hcover : T ⊆ Ma ∪ Mb ∪ Mc) : (∃ C ∈ F, ∃ D ∈ F, C ⊂ D ∧ D \ C = {a}) ∨ (∃ C ∈ F, ∃ D ∈ F, C ⊂ D ∧ D \ C = {b}) ∨ (Ma = Mb ∧ Ma ∩ T = {c} ∧ (∀ A ∈ F, A ∩ T = ∅ ∨ A ∩ T = {c} ∨ A ∩ T = {a, b} ∨ A ∩ T = T)) := by
    have haT : a ∈ T := by
      rw [hTset]
      simp
    have hbT : b ∈ T := by
      rw [hTset]
      simp
    have hcT : c ∈ T := by
      rw [hTset]
      simp
    by_cases hga : ∃ C ∈ F, ∃ D ∈ F, C ⊂ D ∧ D \ C = {a}
    · exact Or.inl hga
    · by_cases hgb : ∃ C ∈ F, ∃ D ∈ F, C ⊂ D ∧ D \ C = {b}
      · exact Or.inr (Or.inl hgb)
      · have hno_bcMa : ¬ (b ∈ Ma ∧ c ∈ Ma) := by
          intro hbc
          have hbMa : b ∈ Ma := hbc.1
          have hcMa : c ∈ Ma := hbc.2
          have hMaUnionF : Ma ∪ T ∈ F := hc Ma hMa T hT
          have hsub : Ma ⊂ Ma ∪ T := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x hx
              exact Finset.mem_union.mpr (Or.inl hx)
            · intro heq
              have haUnion : a ∈ Ma ∪ T := Finset.mem_union.mpr (Or.inr haT)
              rw [← heq] at haUnion
              exact haMa haUnion
          have hdiff : (Ma ∪ T) \ Ma = {a} := by
            apply Finset.ext
            intro x
            constructor
            · intro hx
              have hxUnion : x ∈ Ma ∪ T := (Finset.mem_sdiff.mp hx).1
              have hxNotMa : x ∉ Ma := (Finset.mem_sdiff.mp hx).2
              have hxT : x ∈ T := by
                rcases Finset.mem_union.mp hxUnion with hxMa | hxT
                · exact False.elim (hxNotMa hxMa)
                · exact hxT
              rw [hTset] at hxT
              simp at hxT
              rcases hxT with rfl | rfl | rfl
              · simp
              · exact False.elim (hxNotMa hbMa)
              · exact False.elim (hxNotMa hcMa)
            · intro hx
              have hxa : x = a := Finset.mem_singleton.mp hx
              rw [hxa]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr haT), haMa⟩
          exact hga ⟨Ma, hMa, Ma ∪ T, hMaUnionF, hsub, hdiff⟩
        have hno_acMb : ¬ (a ∈ Mb ∧ c ∈ Mb) := by
          intro hac
          have haMb : a ∈ Mb := hac.1
          have hcMb : c ∈ Mb := hac.2
          have hMbUnionF : Mb ∪ T ∈ F := hc Mb hMb T hT
          have hsub : Mb ⊂ Mb ∪ T := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
            · intro x hx
              exact Finset.mem_union.mpr (Or.inl hx)
            · intro heq
              have hbUnion : b ∈ Mb ∪ T := Finset.mem_union.mpr (Or.inr hbT)
              rw [← heq] at hbUnion
              exact hbMb hbUnion
          have hdiff : (Mb ∪ T) \ Mb = {b} := by
            apply Finset.ext
            intro x
            constructor
            · intro hx
              have hxUnion : x ∈ Mb ∪ T := (Finset.mem_sdiff.mp hx).1
              have hxNotMb : x ∉ Mb := (Finset.mem_sdiff.mp hx).2
              have hxT : x ∈ T := by
                rcases Finset.mem_union.mp hxUnion with hxMb | hxT
                · exact False.elim (hxNotMb hxMb)
                · exact hxT
              rw [hTset] at hxT
              simp at hxT
              rcases hxT with rfl | rfl | rfl
              · exact False.elim (hxNotMb haMb)
              · simp
              · exact False.elim (hxNotMb hcMb)
            · intro hx
              have hxb : x = b := Finset.mem_singleton.mp hx
              rw [hxb]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hbT), hbMb⟩
          exact hgb ⟨Mb, hMb, Mb ∪ T, hMbUnionF, hsub, hdiff⟩
        have hcInMaOrMb : c ∈ Ma ∨ c ∈ Mb := by
          have houter : c ∈ (Ma ∪ Mb) ∪ Mc := hcover hcT
          rcases Finset.mem_union.mp houter with hinner | hcMm
          · exact Finset.mem_union.mp hinner
          · exact False.elim (hcMc hcMm)
        have hc_both : c ∈ Ma ∧ c ∈ Mb := by
          rcases hcInMaOrMb with hcMa | hcMb
          · refine ⟨hcMa, ?_⟩
            have hbNot : b ∉ Ma := fun hb => hno_bcMa ⟨hb, hcMa⟩
            exact (hmaxb Ma hMa hbNot) hcMa
          · refine ⟨?_, hcMb⟩
            have haNot : a ∉ Mb := fun ha => hno_acMb ⟨ha, hcMb⟩
            exact (hmaxa Mb hMb haNot) hcMb
        have hbNotMa : b ∉ Ma := fun hb => hno_bcMa ⟨hb, hc_both.1⟩
        have haNotMb : a ∉ Mb := fun ha => hno_acMb ⟨ha, hc_both.2⟩
        have hMaSubMb : Ma ⊆ Mb := hmaxb Ma hMa hbNotMa
        have hMbSubMa : Mb ⊆ Ma := hmaxa Mb hMb haNotMb
        have hMaEqMb : Ma = Mb := by
          apply Finset.ext
          intro x
          constructor
          · exact fun hx => hMaSubMb hx
          · exact fun hx => hMbSubMa hx
        have hMaTrace : Ma ∩ T = {c} := by
          apply Finset.ext
          intro x
          constructor
          · intro hx
            have hxMa : x ∈ Ma := (Finset.mem_inter.mp hx).1
            have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
            rw [hTset] at hxT
            simp at hxT
            rcases hxT with rfl | rfl | rfl
            · exact False.elim (haMa hxMa)
            · exact False.elim (hbNotMa hxMa)
            · simp
          · intro hx
            have hxc : x = c := Finset.mem_singleton.mp hx
            rw [hxc]
            exact Finset.mem_inter.mpr ⟨hc_both.1, hcT⟩
        have hTrace : ∀ A ∈ F, A ∩ T = ∅ ∨ A ∩ T = {c} ∨ A ∩ T = {a, b} ∨ A ∩ T = T := by
          intro A hA
          have hab_iff : a ∈ A ↔ b ∈ A := by
            constructor
            · intro haA
              by_contra hbA
              have hAsubMb : A ⊆ Mb := hmaxb A hA hbA
              have haMb : a ∈ Mb := hAsubMb haA
              rw [← hMaEqMb] at haMb
              exact haMa haMb
            · intro hbA
              by_contra haA
              have hAsubMa : A ⊆ Ma := hmaxa A hA haA
              have hbMa : b ∈ Ma := hAsubMa hbA
              exact hbNotMa hbMa
          by_cases haA : a ∈ A
          · have hbA : b ∈ A := hab_iff.mp haA
            by_cases hcA : c ∈ A
            · right
              right
              right
              apply Finset.ext
              intro x
              constructor
              · intro hx
                exact (Finset.mem_inter.mp hx).2
              · intro hxT
                have hxA : x ∈ A := by
                  have hxT' := hxT
                  rw [hTset] at hxT'
                  simp at hxT'
                  rcases hxT' with rfl | rfl | rfl
                  · exact haA
                  · exact hbA
                  · exact hcA
                exact Finset.mem_inter.mpr ⟨hxA, hxT⟩
            · right
              right
              left
              apply Finset.ext
              intro x
              constructor
              · intro hx
                have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
                have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
                rw [hTset] at hxT
                simp at hxT
                rcases hxT with rfl | rfl | rfl
                · simp
                · simp
                · exact False.elim (hcA hxA)
              · intro hx
                simp at hx
                rcases hx with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨haA, haT⟩
                · exact Finset.mem_inter.mpr ⟨hbA, hbT⟩
          · have hbNotA : b ∉ A := fun hb => haA (hab_iff.mpr hb)
            by_cases hcA : c ∈ A
            · right
              left
              apply Finset.ext
              intro x
              constructor
              · intro hx
                have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
                have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
                rw [hTset] at hxT
                simp at hxT
                rcases hxT with rfl | rfl | rfl
                · exact False.elim (haA hxA)
                · exact False.elim (hbNotA hxA)
                · simp
              · intro hx
                have hxc : x = c := Finset.mem_singleton.mp hx
                rw [hxc]
                exact Finset.mem_inter.mpr ⟨hcA, hcT⟩
            · left
              apply Finset.ext
              intro x
              constructor
              · intro hx
                have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
                have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
                rw [hTset] at hxT
                simp at hxT
                rcases hxT with rfl | rfl | rfl
                · exact False.elim (haA hxA)
                · exact False.elim (hbNotA hxA)
                · exact False.elim (hcA hxA)
              · intro hx
                have hFalse : False := by
                  simpa using hx
                exact False.elim hFalse
        exact Or.inr (Or.inr ⟨hMaEqMb, hMaTrace, hTrace⟩)
end D06
namespace D05
theorem no_intermediate_full_trace_collision_forces_equal_outside_and_unique_preimage (F : Finset (Finset α)) (T A B P : Finset α) (hc : UC F) (hbad : ¬ Winner F) (hT : T ∈ F) (hTcard : T.card = 3) (hP : P ⊆ T) (hPcard : P.card = 2) (hA : A ∈ F) (hAtrace : A ∩ T = P) (hB : B ∈ F) (hBtrace : B ∩ T = T \ P) (hmax : ∀ C ∈ F, C ∩ T = T \ P → A ∪ C = A ∪ B → C ⊆ B) (hmeet : (B ∩ (A \ T)).Nonempty) (hnoint : ∀ D ∈ F, D ∩ T = T → T ⊂ D → D ⊂ A ∪ B → False) : A \ T = B \ T ∧ (∀ C ∈ F, C ∩ T = T \ P → A ∪ C = A ∪ B → C = B) := by
    obtain ⟨y, hy⟩ := hmeet
    have hyB : y ∈ B := (Finset.mem_inter.mp hy).1
    have hyAminus : y ∈ A \ T := (Finset.mem_inter.mp hy).2
    have hyA : y ∈ A := (Finset.mem_sdiff.mp hyAminus).1
    have hyNotT : y ∉ T := (Finset.mem_sdiff.mp hyAminus).2
    have hPinterT : P ∩ T = P := by
      ext z
      constructor
      · intro hz
        exact (Finset.mem_inter.mp hz).1
      · intro hz
        exact Finset.mem_inter.mpr ⟨hz, hP hz⟩
    have hcardTP : (T \ P).card = 1 := by
      simpa [Finset.card_sdiff, hPinterT, hTcard, hPcard]
    obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp hcardTP
    have hTsubAB : T ⊆ A ∪ B := by
      intro z hzT
      by_cases hzP : z ∈ P
      · have hzIn : z ∈ A ∩ T := by
          rw [hAtrace]
          exact hzP
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hzIn).1)
      · have hzTP : z ∈ T \ P := Finset.mem_sdiff.mpr ⟨hzT, hzP⟩
        have hzIn : z ∈ B ∩ T := by
          rw [hBtrace]
          exact hzTP
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hzIn).1)
    have hAsubAB : A ⊆ A ∪ B := by
      intro z hz
      exact Finset.mem_union.mpr (Or.inl hz)
    have hBsubAB : B ⊆ A ∪ B := by
      intro z hz
      exact Finset.mem_union.mpr (Or.inr hz)
    have hATsubAB : A ∪ T ⊆ A ∪ B := Finset.union_subset_iff.mpr ⟨hAsubAB, hTsubAB⟩
    have hBTsubAB : B ∪ T ⊆ A ∪ B := Finset.union_subset_iff.mpr ⟨hBsubAB, hTsubAB⟩
    have hTssubAT : T ⊂ A ∪ T := by
      refine Finset.ssubset_iff_exists_subset_erase.mpr ⟨y, ?_, ?_⟩
      · exact Finset.mem_union.mpr (Or.inl hyA)
      · intro z hzT
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hzy
          rw [hzy] at hzT
          exact hyNotT hzT
        · exact Finset.mem_union.mpr (Or.inr hzT)
    have hTssubBT : T ⊂ B ∪ T := by
      refine Finset.ssubset_iff_exists_subset_erase.mpr ⟨y, ?_, ?_⟩
      · exact Finset.mem_union.mpr (Or.inl hyB)
      · intro z hzT
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro hzy
          rw [hzy] at hzT
          exact hyNotT hzT
        · exact Finset.mem_union.mpr (Or.inr hzT)
    have hATeq : A ∪ T = A ∪ B := by
      by_contra hne
      have hss : A ∪ T ⊂ A ∪ B := Finset.ssubset_iff_subset_ne.mpr ⟨hATsubAB, hne⟩
      have hATF : A ∪ T ∈ F := hc A hA T hT
      have htraceAT : (A ∪ T) ∩ T = T := by
        ext z
        simp
      exact hnoint (A ∪ T) hATF htraceAT hTssubAT hss
    have hBTeq : B ∪ T = A ∪ B := by
      by_contra hne
      have hss : B ∪ T ⊂ A ∪ B := Finset.ssubset_iff_subset_ne.mpr ⟨hBTsubAB, hne⟩
      have hBTF : B ∪ T ∈ F := hc B hB T hT
      have htraceBT : (B ∪ T) ∩ T = T := by
        ext z
        simp
      exact hnoint (B ∪ T) hBTF htraceBT hTssubBT hss
    have hAsubBminus : A \ T ⊆ B \ T := by
      intro z hz
      have hzA : z ∈ A := (Finset.mem_sdiff.mp hz).1
      have hzNotT : z ∉ T := (Finset.mem_sdiff.mp hz).2
      have hzAB : z ∈ A ∪ B := hAsubAB hzA
      have hzBT : z ∈ B ∪ T := by
        rw [hBTeq]
        exact hzAB
      rcases Finset.mem_union.mp hzBT with hzB | hzT
      · exact Finset.mem_sdiff.mpr ⟨hzB, hzNotT⟩
      · exact False.elim (hzNotT hzT)
    have hBsubAminus : B \ T ⊆ A \ T := by
      intro z hz
      have hzB : z ∈ B := (Finset.mem_sdiff.mp hz).1
      have hzNotT : z ∉ T := (Finset.mem_sdiff.mp hz).2
      have hzAB : z ∈ A ∪ B := hBsubAB hzB
      have hzAT : z ∈ A ∪ T := by
        rw [hATeq]
        exact hzAB
      rcases Finset.mem_union.mp hzAT with hzA | hzT
      · exact Finset.mem_sdiff.mpr ⟨hzA, hzNotT⟩
      · exact False.elim (hzNotT hzT)
    have hOutsideEq : A \ T = B \ T := Finset.Subset.antisymm hAsubBminus hBsubAminus
    constructor
    · exact hOutsideEq
    · intro C hC hCtrace hCunion
      have hCsubB : C ⊆ B := hmax C hC hCtrace hCunion
      by_contra hCBne
      have hCssubB : C ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hCsubB, hCBne⟩
      have hbInCT : b ∈ C ∩ T := by
        rw [hCtrace, hbEq]
        simp
      have hbC : b ∈ C := (Finset.mem_inter.mp hbInCT).1
      have hCoutside : (C \ T).Nonempty := by
        by_contra hnoout
        have hCsubSingleton : C ⊆ ({b} : Finset α) := by
          intro z hzC
          by_cases hzT : z ∈ T
          · have hzCT : z ∈ C ∩ T := Finset.mem_inter.mpr ⟨hzC, hzT⟩
            rw [hCtrace, hbEq] at hzCT
            simpa using hzCT
          · have hzSdiff : z ∈ C \ T := Finset.mem_sdiff.mpr ⟨hzC, hzT⟩
            exact False.elim (hnoout ⟨z, hzSdiff⟩)
        have hSingletonSubC : ({b} : Finset α) ⊆ C := by
          intro z hz
          have hzb : z = b := by simpa using hz
          rw [hzb]
          exact hbC
        have hCeq : C = {b} := Finset.Subset.antisymm hCsubSingleton hSingletonSubC
        have hsingletonF : ({b} : Finset α) ∈ F := by
          rw [← hCeq]
          exact hC
        have hab : Abundant F b := singleton_abundant F hc b hsingletonF
        exact hbad ⟨b, hab⟩
      obtain ⟨z, hz⟩ := hCoutside
      have hzC : z ∈ C := (Finset.mem_sdiff.mp hz).1
      have hzNotT : z ∉ T := (Finset.mem_sdiff.mp hz).2
      have hTssubCT : T ⊂ C ∪ T := by
        refine Finset.ssubset_iff_exists_subset_erase.mpr ⟨z, ?_, ?_⟩
        · exact Finset.mem_union.mpr (Or.inl hzC)
        · intro w hwT
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro hwz
            rw [hwz] at hwT
            exact hzNotT hwT
          · exact Finset.mem_union.mpr (Or.inr hwT)
      have hCTF : C ∪ T ∈ F := hc C hC T hT
      have hCsubAB : C ⊆ A ∪ B := hCsubB.trans hBsubAB
      have hCTsubAB : C ∪ T ⊆ A ∪ B := Finset.union_subset_iff.mpr ⟨hCsubAB, hTsubAB⟩
      by_cases hCTeq : C ∪ T = A ∪ B
      · have hBsubC : B ⊆ C := by
          intro x hxB
          have hxAB : x ∈ A ∪ B := hBsubAB hxB
          have hxCT : x ∈ C ∪ T := by
            rw [hCTeq]
            exact hxAB
          rcases Finset.mem_union.mp hxCT with hxC | hxT
          · exact hxC
          · have hxBT : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hxT⟩
            rw [hBtrace, hbEq] at hxBT
            have hxb : x = b := by simpa using hxBT
            rw [hxb]
            exact hbC
        have hCeqB : C = B := Finset.Subset.antisymm hCsubB hBsubC
        exact hCBne hCeqB
      · have hss : C ∪ T ⊂ A ∪ B := Finset.ssubset_iff_subset_ne.mpr ⟨hCTsubAB, hCTeq⟩
        have htraceCT : (C ∪ T) ∩ T = T := by
          ext w
          simp
        exact hnoint (C ∪ T) hCTF htraceCT hTssubCT hss
end D05
namespace D09
theorem outside_point_above_comparable_pair_absorbers_occurs_only_in_full_trace (F : Finset (Finset α)) (T M N R : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hM : M ∈ F) (hMtrace : M ∩ T = {a, c}) (hMmax : ∀ A ∈ F, A ∩ T ⊆ {a, c} → A ⊆ M) (hN : N ∈ F) (hNtrace : N ∩ T = {b, c}) (hNmax : ∀ A ∈ F, A ∩ T ⊆ {b, c} → A ⊆ N) (hnoab : ∀ A ∈ F, A ∩ T ≠ {a, b}) (hsub : M \ T ⊆ N \ T) (hR : R ∈ F) (hRtrace : R ∩ T = T) (hRMN : M ∪ N ⊆ R) (hRmax : ∀ Q ∈ F, Q ∩ T = T → M ∪ N ⊆ Q → R ⊆ Q → Q = R) : (R ⊆ N ∪ T) ∨ ∃ p : α, p ∈ R ∧ p ∉ N ∧ p ∉ T ∧ ∀ A ∈ F, p ∈ A → A ∩ T = T ∧ A ⊆ R := by
    by_cases hcollapse : R ⊆ N ∪ T
    · exact Or.inl hcollapse
    · right
      rw [Finset.not_subset] at hcollapse
      obtain ⟨p, hpR, hpnot⟩ := hcollapse
      have hpN : p ∉ N := by
        intro hp
        exact hpnot (Finset.mem_union.mpr (Or.inl hp))
      have hpT : p ∉ T := by
        intro hp
        exact hpnot (Finset.mem_union.mpr (Or.inr hp))
      refine ⟨p, hpR, hpN, hpT, ?_⟩
      intro A hAF hpA
      have htrcases : A ∩ T = T ∨ (A ∩ T ⊆ {a, c}) ∨ (A ∩ T ⊆ {b, c}) := by
        by_cases hfull : A ∩ T = T
        · exact Or.inl hfull
        · right
          by_cases hb : b ∈ A ∩ T
          · by_cases ha : a ∈ A ∩ T
            · by_cases hcm : c ∈ A ∩ T
              · apply False.elim
                apply hfull
                apply Finset.Subset.antisymm
                · intro x hx
                  exact (Finset.mem_inter.mp hx).2
                · intro x hx
                  have hxT : x ∈ T := hx
                  rw [hTset] at hx
                  simp at hx
                  apply Finset.mem_inter.mpr
                  refine ⟨?_, hxT⟩
                  rcases hx with rfl | rfl | rfl
                  · exact (Finset.mem_inter.mp ha).1
                  · exact (Finset.mem_inter.mp hb).1
                  · exact (Finset.mem_inter.mp hcm).1
              · apply False.elim
                apply hnoab A hAF
                apply Finset.Subset.antisymm
                · intro x hx
                  have hxT := (Finset.mem_inter.mp hx).2
                  have hxne : x ≠ c := by
                    intro hxc
                    subst x
                    exact hcm hx
                  rw [hTset] at hxT
                  simp at hxT
                  simp
                  rcases hxT with rfl | rfl | rfl
                  · left
                    rfl
                  · right
                    rfl
                  · exact False.elim (hxne rfl)
                · intro x hx
                  simp at hx
                  rcases hx with rfl | rfl
                  · exact ha
                  · exact hb
            · apply Or.inr
              intro x hx
              have hxT := (Finset.mem_inter.mp hx).2
              rw [hTset] at hxT
              simp at hxT
              simp
              rcases hxT with rfl | rfl | rfl
              · exact False.elim (ha hx)
              · left
                rfl
              · right
                rfl
          · apply Or.inl
            intro x hx
            have hxT := (Finset.mem_inter.mp hx).2
            rw [hTset] at hxT
            simp at hxT
            simp
            rcases hxT with rfl | rfl | rfl
            · left
              rfl
            · exact False.elim (hb hx)
            · right
              rfl
      rcases htrcases with hfull | hrest
      · have hARmem : A ∪ R ∈ F := hc A hAF R hR
        have hARtrace : (A ∪ R) ∩ T = T := by
          rw [Finset.union_inter_distrib_right, hfull, hRtrace]
          simp
        have hMNAR : M ∪ N ⊆ A ∪ R := by
          intro x hx
          have hxR := hRMN hx
          exact Finset.mem_union.mpr (Or.inr hxR)
        have hRAR : R ⊆ A ∪ R := by
          intro x hx
          exact Finset.mem_union.mpr (Or.inr hx)
        have hAReq : A ∪ R = R := hRmax (A ∪ R) hARmem hARtrace hMNAR hRAR
        refine ⟨hfull, ?_⟩
        intro x hx
        have hxUnion : x ∈ A ∪ R := Finset.mem_union.mpr (Or.inl hx)
        rw [hAReq] at hxUnion
        exact hxUnion
      · rcases hrest with hsubAC | hsubBC
        · have hAM : A ⊆ M := hMmax A hAF hsubAC
          have hpM : p ∈ M := hAM hpA
          have hpMdiff : p ∈ M \ T := Finset.mem_sdiff.mpr ⟨hpM, hpT⟩
          have hpNdiff : p ∈ N \ T := hsub hpMdiff
          have hpNin : p ∈ N := (Finset.mem_sdiff.mp hpNdiff).1
          exact False.elim (hpN hpNin)
        · have hAN : A ⊆ N := hNmax A hAF hsubBC
          have hpNin : p ∈ N := hAN hpA
          exact False.elim (hpN hpNin)
end D09
namespace D07
theorem minimal_hall_core_translated_row_has_no_unique_preimage (F : Finset (Finset α)) (T : Finset α) (S : Finset (Finset α)) (t : α) (hc : UC F) (hT : T ∈ F) (ht : t ∈ T) (hSsub : S ⊆ F.filter (fun D => t ∉ D)) (hdef : (F.filter (fun B => t ∈ B ∧ ∃ D ∈ S, D ∩ B = ∅)).card + 1 = S.card) (hmin : ∀ R : Finset (Finset α), R ⊂ S → R.card ≤ (F.filter (fun B => t ∈ B ∧ ∃ D ∈ R, D ∩ B = ∅)).card) : ((S.filter (fun D => D ∩ T = ∅)).Nonempty ↔ 2 ≤ (S.filter (fun D => D ∩ T = ∅)).card) ∧ (∀ A ∈ S, (S.filter (fun D => D ∩ (A ∪ T) = ∅)).Nonempty ↔ 2 ≤ (S.filter (fun D => D ∩ (A ∪ T) = ∅)).card) := by
    classical
    let N : Finset (Finset α) → Finset (Finset α) :=
      fun R => F.filter (fun B => t ∈ B ∧ ∃ D ∈ R, D ∩ B = ∅)
    have hNmono : ∀ {R1 R2 : Finset (Finset α)}, R1 ⊆ R2 → N R1 ⊆ N R2 := by
      intro R1 R2 hsub B hB
      rw [Finset.mem_filter] at hB ⊢
      rcases hB with ⟨hBF, htB, D, hDR1, hdisj⟩
      exact ⟨hBF, htB, D, hsub hDR1, hdisj⟩
    have hcore : ∀ C : Finset α, C ∈ F → t ∈ C →
        (∃ D ∈ S, D ∩ C = ∅) →
        2 ≤ (S.filter (fun D => D ∩ C = ∅)).card := by
      intro C hCF htC hpre
      rcases hpre with ⟨D0, hD0S, hD0C⟩
      by_contra hnot2
      have hpos : 0 < (S.filter (fun D => D ∩ C = ∅)).card := by
        exact Finset.card_pos.mpr
          ⟨D0, Finset.mem_filter.mpr ⟨hD0S, hD0C⟩⟩
      have hcard1 : (S.filter (fun D => D ∩ C = ∅)).card = 1 := by
        omega
      let R := S.erase D0
      have hRproper : R ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          exact (Finset.mem_erase.mp hx).2
        · intro heq
          have hmem : D0 ∈ S.erase D0 := by
            change D0 ∈ R
            rw [heq]
            exact hD0S
          exact (Finset.mem_erase.mp hmem).1 rfl
      have hRcard : R.card = S.card - 1 := Finset.card_erase_of_mem hD0S
      have hNRsub : N R ⊆ N S := by
        apply hNmono
        intro x hx
        exact (Finset.mem_erase.mp hx).2
      have hminR : R.card ≤ (N R).card := hmin R hRproper
      have hNSleNR : (N S).card ≤ (N R).card := by
        have hNSeq : (N S).card + 1 = S.card := hdef
        omega
      have hCmemNS : C ∈ N S := by
        rw [Finset.mem_filter]
        exact ⟨hCF, htC, D0, hD0S, hD0C⟩
      have hCnotNR : C ∉ N R := by
        intro hCR
        rw [Finset.mem_filter] at hCR
        rcases hCR with ⟨hCF', htC', D, hDR, hDC⟩
        have hDne : D ≠ D0 := (Finset.mem_erase.mp hDR).1
        have hDS : D ∈ S := (Finset.mem_erase.mp hDR).2
        rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
        have hD0mem : D0 ∈ ({a} : Finset (Finset α)) := by
          rw [← ha]
          exact Finset.mem_filter.mpr ⟨hD0S, hD0C⟩
        have hD0eq : D0 = a := by
          simpa using hD0mem
        have hDmem : D ∈ ({a} : Finset (Finset α)) := by
          rw [← ha]
          exact Finset.mem_filter.mpr ⟨hDS, hDC⟩
        have hDeq : D = a := by
          simpa using hDmem
        exact hDne (hDeq.trans hD0eq.symm)
      have hNRproper : N R ⊂ N S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hNRsub, ?_⟩
        intro heq
        exact hCnotNR (by rw [heq]; exact hCmemNS)
      have hltcard : (N R).card < (N S).card := Finset.card_lt_card hNRproper
      omega
    constructor
    · constructor
      · intro hne
        rcases hne with ⟨D, hD⟩
        rw [Finset.mem_filter] at hD
        rcases hD with ⟨hDS, hDT⟩
        exact hcore T hT ht ⟨D, hDS, hDT⟩
      · intro h2
        have hpos : 0 < (S.filter (fun D => D ∩ T = ∅)).card := by
          omega
        exact Finset.card_pos.mp hpos
    · intro A hAS
      have hAin : A ∈ F := (Finset.mem_filter.mp (hSsub hAS)).1
      have hCunion : A ∪ T ∈ F := hc A hAin T hT
      have htC : t ∈ A ∪ T := Finset.mem_union.mpr (Or.inr ht)
      constructor
      · intro hne
        rcases hne with ⟨D, hD⟩
        rw [Finset.mem_filter] at hD
        rcases hD with ⟨hDS, hDCT⟩
        exact hcore (A ∪ T) hCunion htC ⟨D, hDS, hDCT⟩
      · intro h2
        have hpos : 0 < (S.filter (fun D => D ∩ (A ∪ T) = ∅)).card := by
          omega
        exact Finset.card_pos.mp hpos
end D07
namespace D10
theorem positive_local_w_margin_forces_double_deletion_chain (F : Finset (Finset α)) (T N : Finset α) (u x w z : α) (hc : UC F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hpos : (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card - (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card = 1) : N ∈ F ∧ N.erase u ∈ F ∧ N.erase w ∈ F ∧ (N.erase w).erase u ∈ F ∧ (N.erase w).erase z ∈ F ∧ ((N.erase w).erase z).erase u ∈ F ∧ ¬ (N.erase z ∈ F ∧ (N.erase z).erase u ∈ F) := by
    let Pfree : Finset (Finset α) := F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)
    let Pcont : Finset (Finset α) := F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)
    have hpos' : Pfree.card - Pcont.card = 1 := by
      simpa [Pfree, Pcont] using hpos
    have hfree_pos : 0 < Pfree.card := by omega
    obtain ⟨A0, hA0⟩ := Finset.card_pos.mp hfree_pos
    have hA0f : A0 ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A) := by
      simpa [Pfree] using hA0
    obtain ⟨hA0F, hA0pred⟩ := Finset.mem_filter.mp hA0f
    rcases hA0pred with ⟨huA0, hA0er, hA0union, hwA0⟩
    have hTsubN : T ⊆ N := by
      intro y hy
      rw [← hA0union]
      exact Finset.mem_union.mpr (Or.inr hy)
    have huN : u ∈ N := by
      rw [← hA0union]
      exact Finset.mem_union.mpr (Or.inl huA0)
    have hNmem : N ∈ F := by
      rw [← hA0union]
      exact hc A0 hA0F T hTmem
    have hdelunion : (A0.erase u) ∪ T = N.erase u := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_union.mp hy with hyA | hyT
        · have hyA' := Finset.mem_erase.mp hyA
          have hyN : y ∈ N := by
            rw [← hA0union]
            exact Finset.mem_union.mpr (Or.inl hyA'.2)
          exact Finset.mem_erase.mpr ⟨hyA'.1, hyN⟩
        · have hyu : y ≠ u := by
            intro hyeq
            apply huT
            rw [← hyeq]
            exact hyT
          have hyN : y ∈ N := by
            rw [← hA0union]
            exact Finset.mem_union.mpr (Or.inr hyT)
          exact Finset.mem_erase.mpr ⟨hyu, hyN⟩
      · intro hy
        obtain ⟨hyu, hyN⟩ := Finset.mem_erase.mp hy
        have hyUnion : y ∈ A0 ∪ T := by
          rw [hA0union]
          exact hyN
        rcases Finset.mem_union.mp hyUnion with hyA | hyT
        · have hyAerase : y ∈ A0.erase u := Finset.mem_erase.mpr ⟨hyu, hyA⟩
          exact Finset.mem_union.mpr (Or.inl hyAerase)
        · exact Finset.mem_union.mpr (Or.inr hyT)
    have hNdelmem : N.erase u ∈ F := by
      rw [← hdelunion]
      exact hc (A0.erase u) hA0er T hTmem
    have hwT : w ∈ T := by
      rw [hTset]
      simp
    have hzT : z ∈ T := by
      rw [hTset]
      simp
    have hwN : w ∈ N := hTsubN hwT
    have hzN : z ∈ N := hTsubN hzT
    have hNTunion : N ∪ T = N := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_union.mp hy with hyN | hyT
        · exact hyN
        · exact hTsubN hyT
      · intro hy
        exact Finset.mem_union.mpr (Or.inl hy)
    have hNcont : N ∈ Pcont := by
      have hNf : N ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A) :=
        Finset.mem_filter.mpr ⟨hNmem, huN, hNdelmem, hNTunion, hwN⟩
      simpa [Pcont] using hNf
    have hcont_subset : Pcont ⊆ ({N, N.erase z} : Finset (Finset α)) := by
      intro A hA
      have hAf : A ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A) := by
        simpa [Pcont] using hA
      obtain ⟨hAF, hApred⟩ := Finset.mem_filter.mp hAf
      rcases hApred with ⟨huA, hAer, hAunion, hwA⟩
      have hxA : x ∈ A := hdom A hAF huA
      have hAsubN : A ⊆ N := by
        intro y hy
        rw [← hAunion]
        exact Finset.mem_union.mpr (Or.inl hy)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hzA : z ∈ A
      · left
        have hTsubA : T ⊆ A := by
          intro y hy
          rw [hTset] at hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact hxA
          · exact hwA
          · exact hzA
        have hAuA : A ∪ T = A := by
          ext y
          constructor
          · intro hy
            rcases Finset.mem_union.mp hy with hyA | hyT
            · exact hyA
            · exact hTsubA hyT
          · intro hy
            exact Finset.mem_union.mpr (Or.inl hy)
        rw [hAuA] at hAunion
        exact hAunion
      · right
        apply Finset.ext
        intro y
        constructor
        · intro hyA
          have hyN : y ∈ N := hAsubN hyA
          have hyz : y ≠ z := by
            intro hyeq
            apply hzA
            simpa [hyeq] using hyA
          exact Finset.mem_erase.mpr ⟨hyz, hyN⟩
        · intro hy
          rw [Finset.mem_erase] at hy
          obtain ⟨hyz, hyN⟩ := hy
          rw [← hAunion] at hyN
          rcases Finset.mem_union.mp hyN with hyA | hyT
          · exact hyA
          · rw [hTset] at hyT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
            rcases hyT with rfl | rfl | rfl
            · exact hxA
            · exact hwA
            · exact False.elim (hyz rfl)
    have hfree_subset : Pfree ⊆ ({N.erase w, (N.erase w).erase z} : Finset (Finset α)) := by
      intro A hA
      have hAf : A ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A) := by
        simpa [Pfree] using hA
      obtain ⟨hAF, hApred⟩ := Finset.mem_filter.mp hAf
      rcases hApred with ⟨huA, hAer, hAunion, hwA⟩
      have hxA : x ∈ A := hdom A hAF huA
      have hAsubN : A ⊆ N := by
        intro y hy
        rw [← hAunion]
        exact Finset.mem_union.mpr (Or.inl hy)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hzA : z ∈ A
      · left
        apply Finset.ext
        intro y
        constructor
        · intro hyA
          have hyN : y ∈ N := hAsubN hyA
          have hyw : y ≠ w := by
            intro hyeq
            apply hwA
            simpa [hyeq] using hyA
          exact Finset.mem_erase.mpr ⟨hyw, hyN⟩
        · intro hy
          rw [Finset.mem_erase] at hy
          obtain ⟨hyw, hyN⟩ := hy
          rw [← hAunion] at hyN
          rcases Finset.mem_union.mp hyN with hyA | hyT
          · exact hyA
          · rw [hTset] at hyT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
            rcases hyT with rfl | rfl | rfl
            · exact hxA
            · exact False.elim (hyw rfl)
            · exact hzA
      · right
        apply Finset.ext
        intro y
        constructor
        · intro hyA
          have hyN : y ∈ N := hAsubN hyA
          have hyw : y ≠ w := by
            intro hyeq
            apply hwA
            simpa [hyeq] using hyA
          have hyz : y ≠ z := by
            intro hyeq
            apply hzA
            simpa [hyeq] using hyA
          exact Finset.mem_erase.mpr ⟨hyz, Finset.mem_erase.mpr ⟨hyw, hyN⟩⟩
        · intro hy
          rw [Finset.mem_erase] at hy
          obtain ⟨hyz, hyQ⟩ := hy
          rw [Finset.mem_erase] at hyQ
          obtain ⟨hyw, hyN⟩ := hyQ
          rw [← hAunion] at hyN
          rcases Finset.mem_union.mp hyN with hyA | hyT
          · exact hyA
          · rw [hTset] at hyT
            simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
            rcases hyT with rfl | rfl | rfl
            · exact hxA
            · exact False.elim (hyw rfl)
            · exact False.elim (hyz rfl)
    have hcont_le_two : Pcont.card ≤ 2 := by
      have h1 : Pcont.card ≤ ({N, N.erase z} : Finset (Finset α)).card := Finset.card_le_card hcont_subset
      have h2 : ({N, N.erase z} : Finset (Finset α)).card ≤ 2 := by
        have h := Finset.card_insert_le N ({N.erase z} : Finset (Finset α))
        simpa using h
      exact le_trans h1 h2
    have hfree_le_two : Pfree.card ≤ 2 := by
      have h1 : Pfree.card ≤ ({N.erase w, (N.erase w).erase z} : Finset (Finset α)).card := Finset.card_le_card hfree_subset
      have h2 : ({N.erase w, (N.erase w).erase z} : Finset (Finset α)).card ≤ 2 := by
        have h := Finset.card_insert_le (N.erase w) ({(N.erase w).erase z} : Finset (Finset α))
        simpa using h
      exact le_trans h1 h2
    have hcont_ge_one : 1 ≤ Pcont.card := by
      have hposc : 0 < Pcont.card := Finset.card_pos.mpr ⟨N, hNcont⟩
      omega
    have hcards : Pfree.card = 2 ∧ Pcont.card = 1 := by omega
    obtain ⟨hfree_two, hcont_one⟩ := hcards
    let Q : Finset α := N.erase w
    let P0 : Finset α := Q.erase z
    have hzQ : z ∈ Q := by
      simpa [Q] using (Finset.mem_erase.mpr ⟨Ne.symm hwz, hzN⟩)
    have hQP_ne : Q ≠ P0 := by
      intro hQP
      have hzP0 : z ∈ P0 := by
        rw [← hQP]
        exact hzQ
      have hzP0erase : z ∈ Q.erase z := by
        simpa [P0] using hzP0
      exact (Finset.mem_erase.mp hzP0erase).1 rfl
    have hpairfree_card : ({Q, P0} : Finset (Finset α)).card = 2 := by
      simp [hQP_ne]
    have hfree_subset_Q : Pfree ⊆ ({Q, P0} : Finset (Finset α)) := by
      simpa [Q, P0] using hfree_subset
    have hpair_le_free : ({Q, P0} : Finset (Finset α)).card ≤ Pfree.card := by
      omega
    have hfree_eq_pair : Pfree = ({Q, P0} : Finset (Finset α)) :=
      (Finset.subset_iff_eq_of_card_le hpair_le_free).mp hfree_subset_Q
    have hQmem : Q ∈ Pfree := by
      rw [hfree_eq_pair]
      simp
    have hP0mem : P0 ∈ Pfree := by
      rw [hfree_eq_pair]
      simp
    have hQf : Q ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A) := by
      simpa [Pfree] using hQmem
    obtain ⟨hQF, hQpred⟩ := Finset.mem_filter.mp hQf
    rcases hQpred with ⟨huQ, hQer, hQunion, hwQ⟩
    have hP0f : P0 ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A) := by
      simpa [Pfree] using hP0mem
    obtain ⟨hP0F, hP0pred⟩ := Finset.mem_filter.mp hP0f
    rcases hP0pred with ⟨huP0, hP0er, hP0union, hwP0⟩
    have huz : u ≠ z := by
      intro huzEq
      apply huT
      rw [huzEq]
      exact hzT
    have hnoR : ¬ ((N.erase z) ∈ F ∧ (N.erase z).erase u ∈ F) := by
      intro hbad
      obtain ⟨hNFz, hNFzdel⟩ := hbad
      have huR : u ∈ N.erase z := Finset.mem_erase.mpr ⟨huz, huN⟩
      have hwR : w ∈ N.erase z := Finset.mem_erase.mpr ⟨hwz, hwN⟩
      have hRTunion : (N.erase z) ∪ T = N := by
        ext y
        constructor
        · intro hy
          rcases Finset.mem_union.mp hy with hyR | hyT
          · exact (Finset.mem_erase.mp hyR).2
          · exact hTsubN hyT
        · intro hyN
          by_cases hyz : y = z
          · apply Finset.mem_union.mpr
            right
            rw [hyz]
            exact hzT
          · apply Finset.mem_union.mpr
            left
            exact Finset.mem_erase.mpr ⟨hyz, hyN⟩
      have hRcont : (N.erase z) ∈ Pcont := by
        have hRf : (N.erase z) ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A) :=
          Finset.mem_filter.mpr ⟨hNFz, huR, hNFzdel, hRTunion, hwR⟩
        simpa [Pcont] using hRf
      have hNneR : N ≠ N.erase z := by
        intro hEq
        have hzR : z ∈ N.erase z := by
          rw [← hEq]
          exact hzN
        exact (Finset.mem_erase.mp hzR).1 rfl
      have hpairsub : ({N, N.erase z} : Finset (Finset α)) ⊆ Pcont := by
        intro A hA
        simp only [Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · exact hNcont
        · exact hRcont
      have hpaircard : ({N, N.erase z} : Finset (Finset α)).card = 2 := by
        simp [hNneR]
      have hle : ({N, N.erase z} : Finset (Finset α)).card ≤ Pcont.card := Finset.card_le_card hpairsub
      rw [hpaircard, hcont_one] at hle
      omega
    exact ⟨hNmem, hNdelmem, hQF, hQer, hP0F, hP0er, hnoR⟩
end D10
namespace D05
theorem minimal_full_trace_pair_split_singletons_share_outside (F : Finset (Finset α)) (T U A B : Finset α) (x y z : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hT : T ∈ F) (hTset : T = {x, y, z}) (hTcard : T.card = 3) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (hA : A ∈ F) (hAtrace : A ∩ T = {x, y}) (hB : B ∈ F) (hBtrace : B ∩ T = {z}) (hUeq : A ∪ B = U) (hTU : T ⊂ U) (hUmin : ∀ V ∈ F, T ⊂ V → U ⊆ V) : ∃ C ∈ F, ∃ D ∈ F, C ∩ T = {x} ∧ D ∩ T = {y} ∧ C ∪ D = A ∧ C \ T = A \ T ∧ D \ T = A \ T ∧ B \ T = A \ T ∧ U = T ∪ (A \ T) := by
    have hnos : ∀ a : α, ({a} : Finset α) ∉ F := by
      intro a ha
      exact hbad ⟨a, Frankl.singleton_abundant F hc a ha⟩
    obtain ⟨C, hC, D, hD, hCtrace, hDtrace, hCD⟩ :=
      Frankl.incidence_minimizer_no_exterior_pair_trace_split F hc hbad hmin T hT hTcard hno x y hxy A hA hAtrace
    have hCsubA : C ⊆ A := by
      intro a ha
      have haUnion : a ∈ C ∪ D := Finset.mem_union.mpr (Or.inl ha)
      rwa [hCD] at haUnion
    have hDsubA : D ⊆ A := by
      intro a ha
      have haUnion : a ∈ C ∪ D := Finset.mem_union.mpr (Or.inr ha)
      rwa [hCD] at haUnion
    have hAsubU : A ⊆ U := by
      intro a ha
      have haUnion : a ∈ A ∪ B := Finset.mem_union.mpr (Or.inl ha)
      rwa [hUeq] at haUnion
    have hBsubU : B ⊆ U := by
      intro a ha
      have haUnion : a ∈ A ∪ B := Finset.mem_union.mpr (Or.inr ha)
      rwa [hUeq] at haUnion
    have hTsubU : T ⊆ U := (Finset.ssubset_iff_subset_ne.mp hTU).1
    have hEqSingle : ∀ (E : Finset α) (a : α), E ∩ T = {a} → E ∪ T = T → E = {a} := by
      intro E a hEtrace hUnion
      ext q
      constructor
      · intro hqE
        have hqT : q ∈ T := by
          have hqUT : q ∈ E ∪ T := Finset.mem_union.mpr (Or.inl hqE)
          rwa [hUnion] at hqUT
        have hqInter : q ∈ E ∩ T := Finset.mem_inter.mpr ⟨hqE, hqT⟩
        rw [hEtrace] at hqInter
        exact hqInter
      · intro hqSingle
        have hqa : q = a := Finset.mem_singleton.mp hqSingle
        rw [hqa]
        have haInter : a ∈ E ∩ T := by
          rw [hEtrace]
          exact Finset.mem_singleton.mpr rfl
        exact (Finset.mem_inter.mp haInter).1
    have hCstrict : T ⊂ C ∪ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro a ha
        exact Finset.mem_union.mpr (Or.inr ha)
      · intro hEq
        have hUnion : C ∪ T = T := hEq.symm
        have hCeq : C = {x} := hEqSingle C x hCtrace hUnion
        have hsingle : ({x} : Finset α) ∈ F := by
          rw [← hCeq]
          exact hC
        exact hnos x hsingle
    have hDstrict : T ⊂ D ∪ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro a ha
        exact Finset.mem_union.mpr (Or.inr ha)
      · intro hEq
        have hUnion : D ∪ T = T := hEq.symm
        have hDeq : D = {y} := hEqSingle D y hDtrace hUnion
        have hsingle : ({y} : Finset α) ∈ F := by
          rw [← hDeq]
          exact hD
        exact hnos y hsingle
    have hBstrict : T ⊂ B ∪ T := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro a ha
        exact Finset.mem_union.mpr (Or.inr ha)
      · intro hEq
        have hUnion : B ∪ T = T := hEq.symm
        have hBeq : B = {z} := hEqSingle B z hBtrace hUnion
        have hsingle : ({z} : Finset α) ∈ F := by
          rw [← hBeq]
          exact hB
        exact hnos z hsingle
    have hCunionSubU : C ∪ T ⊆ U := by
      intro q hq
      rcases Finset.mem_union.mp hq with hqC | hqT
      · exact hAsubU (hCsubA hqC)
      · exact hTsubU hqT
    have hDunionSubU : D ∪ T ⊆ U := by
      intro q hq
      rcases Finset.mem_union.mp hq with hqD | hqT
      · exact hAsubU (hDsubA hqD)
      · exact hTsubU hqT
    have hBunionSubU : B ∪ T ⊆ U := by
      intro q hq
      rcases Finset.mem_union.mp hq with hqB | hqT
      · exact hBsubU hqB
      · exact hTsubU hqT
    have hCUnionEqU : C ∪ T = U :=
      Finset.Subset.antisymm hCunionSubU (hUmin (C ∪ T) (hc C hC T hT) hCstrict)
    have hDUnionEqU : D ∪ T = U :=
      Finset.Subset.antisymm hDunionSubU (hUmin (D ∪ T) (hc D hD T hT) hDstrict)
    have hBUnionEqU : B ∪ T = U :=
      Finset.Subset.antisymm hBunionSubU (hUmin (B ∪ T) (hc B hB T hT) hBstrict)
    have hCout : C \ T = A \ T := by
      ext q
      constructor
      · intro hq
        have hqC : q ∈ C := (Finset.mem_sdiff.mp hq).1
        have hqNotT : q ∉ T := (Finset.mem_sdiff.mp hq).2
        exact Finset.mem_sdiff.mpr ⟨hCsubA hqC, hqNotT⟩
      · intro hq
        have hqA : q ∈ A := (Finset.mem_sdiff.mp hq).1
        have hqNotT : q ∉ T := (Finset.mem_sdiff.mp hq).2
        have hqU : q ∈ U := hAsubU hqA
        have hqCU : q ∈ C ∪ T := by
          rw [hCUnionEqU]
          exact hqU
        rcases Finset.mem_union.mp hqCU with hqC | hqT
        · exact Finset.mem_sdiff.mpr ⟨hqC, hqNotT⟩
        · exact False.elim (hqNotT hqT)
    have hDout : D \ T = A \ T := by
      ext q
      constructor
      · intro hq
        have hqD : q ∈ D := (Finset.mem_sdiff.mp hq).1
        have hqNotT : q ∉ T := (Finset.mem_sdiff.mp hq).2
        exact Finset.mem_sdiff.mpr ⟨hDsubA hqD, hqNotT⟩
      · intro hq
        have hqA : q ∈ A := (Finset.mem_sdiff.mp hq).1
        have hqNotT : q ∉ T := (Finset.mem_sdiff.mp hq).2
        have hqU : q ∈ U := hAsubU hqA
        have hqDU : q ∈ D ∪ T := by
          rw [hDUnionEqU]
          exact hqU
        rcases Finset.mem_union.mp hqDU with hqD | hqT
        · exact Finset.mem_sdiff.mpr ⟨hqD, hqNotT⟩
        · exact False.elim (hqNotT hqT)
    have hBout : B \ T = A \ T := by
      ext q
      constructor
      · intro hq
        have hqB : q ∈ B := (Finset.mem_sdiff.mp hq).1
        have hqNotT : q ∉ T := (Finset.mem_sdiff.mp hq).2
        have hqU : q ∈ U := hBsubU hqB
        have hqCU : q ∈ C ∪ T := by
          rw [hCUnionEqU]
          exact hqU
        rcases Finset.mem_union.mp hqCU with hqC | hqT
        · have hqCT : q ∈ C \ T := Finset.mem_sdiff.mpr ⟨hqC, hqNotT⟩
          rwa [hCout] at hqCT
        · exact False.elim (hqNotT hqT)
      · intro hq
        have hqA : q ∈ A := (Finset.mem_sdiff.mp hq).1
        have hqNotT : q ∉ T := (Finset.mem_sdiff.mp hq).2
        have hqU : q ∈ U := hAsubU hqA
        have hqBT : q ∈ B ∪ T := by
          rw [hBUnionEqU]
          exact hqU
        rcases Finset.mem_union.mp hqBT with hqB | hqT
        · exact Finset.mem_sdiff.mpr ⟨hqB, hqNotT⟩
        · exact False.elim (hqNotT hqT)
    have hUform : U = T ∪ (A \ T) := by
      ext q
      constructor
      · intro hqU
        have hqCU : q ∈ C ∪ T := by
          rw [hCUnionEqU]
          exact hqU
        rcases Finset.mem_union.mp hqCU with hqC | hqT
        · by_cases hqInT : q ∈ T
          · exact Finset.mem_union.mpr (Or.inl hqInT)
          · have hqCT : q ∈ C \ T := Finset.mem_sdiff.mpr ⟨hqC, hqInT⟩
            have hqAT : q ∈ A \ T := by
              rwa [hCout] at hqCT
            exact Finset.mem_union.mpr (Or.inr hqAT)
        · exact Finset.mem_union.mpr (Or.inl hqT)
      · intro hq
        rcases Finset.mem_union.mp hq with hqT | hqAT
        · exact hTsubU hqT
        · exact hAsubU (Finset.mem_sdiff.mp hqAT).1
    refine ⟨C, hC, D, hD, hCtrace, hDtrace, hCD, hCout, hDout, hBout, hUform⟩
end D05
namespace D03
theorem absorber_omission_pair_split (F : Finset (Finset α)) (T M : Finset α) (x : α)
      (hc : UC F) (hT : T ∈ F) (hM : M ∈ F)
      (hTsubM : T ⊂ M) (hxM : x ∉ M)
      (habs : ∀ A ∈ F, x ∉ A → A ⊆ M)
      (hno : ¬ Winner F) :
      (∃ C ∈ F, x ∈ C ∧ ¬ T ⊆ C ∧ (M ∪ C) ∈ F ∧ M ⊂ M ∪ C) ∨
      ((∀ C ∈ F, x ∈ C → T ⊆ C) ∧
       (∀ t ∈ T, ∃ O ∈ F, t ∉ O ∧ x ∉ O ∧ O ⊂ M ∧
          ∀ A ∈ F, t ∉ A → A ⊆ O) ∧
       ((F.product F).filter (fun p : Finset α × Finset α =>
          ∃ t ∈ T, t ∉ p.1 ∪ p.2)).card ≤
         (F.filter (fun A => x ∉ A ∧ A ∩ T ≠ T)).card ^ 2) := by
    classical
    by_cases hsplit : ∃ C ∈ F, x ∈ C ∧ ¬ T ⊆ C
    · rcases hsplit with ⟨C, hCF, hxC, hnotTC⟩
      refine Or.inl ⟨C, hCF, hxC, hnotTC, hc M hM C hCF, ?_⟩
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro y hyM
        exact Finset.mem_union_left C hyM
      · intro hEq
        have hxU : x ∈ M ∪ C := Finset.mem_union_right M hxC
        have hxM' : x ∈ M := hEq.symm ▸ hxU
        exact hxM hxM'
    · have hxall : ∀ C ∈ F, x ∈ C → T ⊆ C := by
        intro C hCF hxC
        by_contra hTC
        exact hsplit ⟨C, hCF, hxC, hTC⟩
      refine Or.inr ⟨hxall, ?_, ?_⟩
      · intro t htT
        let S : Finset (Finset α) := F.filter (fun A => t ∉ A)
        have hSne : S.Nonempty := by
          by_contra hSempty
          have hnone : ∀ A ∈ F, t ∈ A := by
            intro A hAF
            by_contra htA
            have hAS : A ∈ S := Finset.mem_filter.mpr ⟨hAF, htA⟩
            exact hSempty ⟨A, hAS⟩
          have hfilter : F.filter (fun A => t ∈ A) = F := by
            ext A
            simp only [Finset.mem_filter]
            constructor
            · intro h
              exact h.1
            · intro hAF
              exact ⟨hAF, hnone A hAF⟩
          have hfreq : freq F t = F.card := by
            simp [freq, hfilter]
          have hab : Abundant F t := by
            unfold Abundant
            rw [hfreq]
            omega
          exact hno ⟨t, hab⟩
        have hmax_exists : ∀ R : Finset (Finset α), R.Nonempty →
            ∃ O ∈ R, ∀ A ∈ R, A.card ≤ O.card := by
          intro R
          refine Finset.induction_on R ?_ ?_
          · intro hRne
            rcases hRne with ⟨Q, hQ⟩
            exfalso
            simpa using hQ
          · intro B R hBR ih hRne
            by_cases hR : R.Nonempty
            · rcases ih hR with ⟨O, hOR, hOmax⟩
              by_cases hle : B.card ≤ O.card
              · refine ⟨O, Finset.mem_insert.mpr (Or.inr hOR), ?_⟩
                intro A hA
                rcases Finset.mem_insert.mp hA with rfl | hAR
                · exact hle
                · exact hOmax A hAR
              · have hlt : O.card < B.card := by omega
                refine ⟨B, Finset.mem_insert.mpr (Or.inl rfl), ?_⟩
                intro A hA
                rcases Finset.mem_insert.mp hA with rfl | hAR
                · exact le_rfl
                · have hAO : A.card ≤ O.card := hOmax A hAR
                  omega
            · refine ⟨B, Finset.mem_insert.mpr (Or.inl rfl), ?_⟩
              intro A hA
              rcases Finset.mem_insert.mp hA with rfl | hAR
              · exact le_rfl
              · exact False.elim (hR ⟨A, hAR⟩)
        obtain ⟨O, hOS, hOmax⟩ := hmax_exists S hSne
        have hOF : O ∈ F := (Finset.mem_filter.mp hOS).1
        have htO : t ∉ O := (Finset.mem_filter.mp hOS).2
        have hOabs : ∀ A ∈ F, t ∉ A → A ⊆ O := by
          intro A hAF htA
          by_contra hsub
          have hex : ∃ y, y ∈ A ∧ y ∉ O := by
            by_contra hex
            apply hsub
            intro y hyA
            by_contra hyO
            exact hex ⟨y, hyA, hyO⟩
          rcases hex with ⟨y, hyA, hyO⟩
          have hAUF : A ∪ O ∈ F := hc A hAF O hOF
          have htAU : t ∉ A ∪ O := by
            intro htU
            rcases Finset.mem_union.mp htU with h1 | h2
            · exact htA h1
            · exact htO h2
          have hAUmem : A ∪ O ∈ S := Finset.mem_filter.mpr ⟨hAUF, htAU⟩
          have hsubUO : O ⊆ A ∪ O := by
            intro z hz
            exact Finset.mem_union_right A hz
          have hneUO : O ≠ A ∪ O := by
            intro hEq
            have hyU : y ∈ A ∪ O := Finset.mem_union_left O hyA
            have hyO' : y ∈ O := hEq.symm ▸ hyU
            exact hyO hyO'
          have hss : O ⊂ A ∪ O := Finset.ssubset_iff_subset_ne.mpr ⟨hsubUO, hneUO⟩
          have hlt : O.card < (A ∪ O).card := Finset.card_lt_card hss
          have hle : (A ∪ O).card ≤ O.card := hOmax (A ∪ O) hAUmem
          omega
        have hxO : x ∉ O := by
          intro hxO
          have hTO : T ⊆ O := hxall O hOF hxO
          exact htO (hTO htT)
        have hOsubM : O ⊆ M := habs O hOF hxO
        have hTM : T ⊆ M := (Finset.ssubset_iff_subset_ne.mp hTsubM).1
        have hOMne : O ≠ M := by
          intro hEq
          have htM : t ∈ M := hTM htT
          have htO' : t ∈ O := hEq.symm ▸ htM
          exact htO htO'
        have hOssM : O ⊂ M := Finset.ssubset_iff_subset_ne.mpr ⟨hOsubM, hOMne⟩
        exact ⟨O, hOF, htO, hxO, hOssM, hOabs⟩
      · let X : Finset (Finset α) := F.filter (fun A => x ∉ A ∧ A ∩ T ≠ T)
        let P : Finset (Finset α × Finset α) :=
          (F.product F).filter (fun p : Finset α × Finset α => ∃ t ∈ T, t ∉ p.1 ∪ p.2)
        have hsub : P ⊆ X.product X := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hpProd, hmiss⟩
          rcases Finset.mem_product.mp hpProd with ⟨h1F, h2F⟩
          rcases hmiss with ⟨t, htT, htU⟩
          have ht1 : t ∉ p.1 := by
            intro ht1
            exact htU (Finset.mem_union_left p.2 ht1)
          have ht2 : t ∉ p.2 := by
            intro ht2
            exact htU (Finset.mem_union_right p.1 ht2)
          have hx1 : x ∉ p.1 := by
            intro hx1
            exact ht1 (hxall p.1 h1F hx1 htT)
          have hx2 : x ∉ p.2 := by
            intro hx2
            exact ht2 (hxall p.2 h2F hx2 htT)
          have htr1 : p.1 ∩ T ≠ T := by
            intro hEq
            have htIn : t ∈ p.1 ∩ T := hEq.symm ▸ htT
            exact ht1 (Finset.mem_inter.mp htIn).1
          have htr2 : p.2 ∩ T ≠ T := by
            intro hEq
            have htIn : t ∈ p.2 ∩ T := hEq.symm ▸ htT
            exact ht2 (Finset.mem_inter.mp htIn).1
          have h1X : p.1 ∈ X := Finset.mem_filter.mpr ⟨h1F, ⟨hx1, htr1⟩⟩
          have h2X : p.2 ∈ X := Finset.mem_filter.mpr ⟨h2F, ⟨hx2, htr2⟩⟩
          exact Finset.mem_product.mpr ⟨h1X, h2X⟩
        have hcard : P.card ≤ X.card * X.card := by
          calc
            P.card ≤ (X.product X).card := Finset.card_le_card hsub
            _ = X.card * X.card := Finset.card_product X X
        simpa [P, X, pow_two] using hcard
end D03
namespace D06
theorem four_trace_abundance_or_empty_trace_c_unit_gap (F : Finset (Finset α)) (T : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hTcard : T.card = 3) (hconf : ∀ A ∈ F, A ∩ T = ∅ ∨ A ∩ T = {c} ∨ A ∩ T = {a, b} ∨ A ∩ T = T) : Abundant F a ∨ Abundant F b ∨ ∃ C ∈ F, ∃ D ∈ F, C ∩ T = ∅ ∧ C ⊂ D ∧ D \ C = {c} := by
    by_cases ha : Abundant F a
    · exact Or.inl ha
    · by_cases hgap : ∃ C ∈ F, ∃ D ∈ F, C ∩ T = ∅ ∧ C ⊂ D ∧ D \ C = {c}
      · exact Or.inr (Or.inr hgap)
      · exfalso
        have haT : a ∈ T := by
          rw [hTset]
          simp
        have hcT : c ∈ T := by
          rw [hTset]
          simp
        let F0 : Finset (Finset α) := F.filter (fun A => A ∩ T = ∅)
        let Fc : Finset (Finset α) := F.filter (fun A => A ∩ T = {c})
        let FT : Finset (Finset α) := F.filter (fun A => A ∩ T = T)
        let S : Finset (Finset α) := F0 ∪ Fc
        have hdisj : Disjoint F0 Fc := by
          apply Finset.disjoint_left.mpr
          intro A hA0 hAc
          have h0 : A ∩ T = ∅ := (Finset.mem_filter.mp hA0).2
          have hc' : A ∩ T = {c} := (Finset.mem_filter.mp hAc).2
          have hcmem : c ∈ A ∩ T := hc'.symm ▸ (by simp : c ∈ ({c} : Finset α))
          have hc0 : c ∈ (∅ : Finset α) := h0 ▸ hcmem
          simpa using hc0
        have hcross : ∀ (X Y : Finset α), X ∈ F → Y ∈ F →
            X ∩ T = ∅ → Y ∩ T = {c} → X ∪ T = Y ∪ T → False := by
          intro X Y hXF hYF hXtr hYtr heq
          have hsub : X ⊆ Y := by
            intro x hxX
            have hxU : x ∈ X ∪ T := Finset.mem_union.mpr (Or.inl hxX)
            have hxU' : x ∈ Y ∪ T := heq ▸ hxU
            rcases Finset.mem_union.mp hxU' with hxY | hxT
            · exact hxY
            · exfalso
              have hxI : x ∈ X ∩ T := Finset.mem_inter.mpr ⟨hxX, hxT⟩
              have hx0 : x ∈ (∅ : Finset α) := hXtr ▸ hxI
              simpa using hx0
          have hcY : c ∈ Y := by
            have hcI : c ∈ Y ∩ T := hYtr.symm ▸ (by simp : c ∈ ({c} : Finset α))
            exact (Finset.mem_inter.mp hcI).1
          have hcNotX : c ∉ X := by
            intro hcX
            have hcI : c ∈ X ∩ T := Finset.mem_inter.mpr ⟨hcX, hcT⟩
            have hc0 : c ∈ (∅ : Finset α) := hXtr ▸ hcI
            simpa using hc0
          have hneXY : X ≠ Y := by
            intro hXY
            exact hcNotX (hXY.symm ▸ hcY)
          have hssub : X ⊂ Y := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hneXY⟩
          have hdiff : Y \ X = {c} := by
            apply Finset.ext
            intro x
            constructor
            · intro hx
              have hxY : x ∈ Y := (Finset.mem_sdiff.mp hx).1
              have hxNotX : x ∉ X := (Finset.mem_sdiff.mp hx).2
              have hxU : x ∈ Y ∪ T := Finset.mem_union.mpr (Or.inl hxY)
              have hxU' : x ∈ X ∪ T := heq.symm ▸ hxU
              rcases Finset.mem_union.mp hxU' with hxX | hxT
              · exact False.elim (hxNotX hxX)
              · have hxI : x ∈ Y ∩ T := Finset.mem_inter.mpr ⟨hxY, hxT⟩
                have hxS : x ∈ ({c} : Finset α) := hYtr ▸ hxI
                exact hxS
            · intro hx
              have hxc : x = c := Finset.mem_singleton.mp hx
              have hcIn : c ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hcY, hcNotX⟩
              exact hxc.symm ▸ hcIn
          exact hgap ⟨X, hXF, Y, hYF, hXtr, hssub, hdiff⟩
        have h00 : ∀ A ∈ F0, ∀ B ∈ F0, A ∪ T = B ∪ T → A = B := by
          intro A hA0 B hB0 heq
          have hAtr : A ∩ T = ∅ := (Finset.mem_filter.mp hA0).2
          have hBtr : B ∩ T = ∅ := (Finset.mem_filter.mp hB0).2
          apply Finset.ext
          intro x
          constructor
          · intro hx
            have hxU : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hx)
            have hxU' : x ∈ B ∪ T := heq ▸ hxU
            rcases Finset.mem_union.mp hxU' with hxB | hxT
            · exact hxB
            · exfalso
              have hxI : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
              have hx0 : x ∈ (∅ : Finset α) := hAtr ▸ hxI
              simpa using hx0
          · intro hx
            have hxU : x ∈ B ∪ T := Finset.mem_union.mpr (Or.inl hx)
            have hxU' : x ∈ A ∪ T := heq.symm ▸ hxU
            rcases Finset.mem_union.mp hxU' with hxA | hxT
            · exact hxA
            · exfalso
              have hxI : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
              have hx0 : x ∈ (∅ : Finset α) := hBtr ▸ hxI
              simpa using hx0
        have hcc : ∀ A ∈ Fc, ∀ B ∈ Fc, A ∪ T = B ∪ T → A = B := by
          intro A hAc B hBc heq
          have hAtr : A ∩ T = {c} := (Finset.mem_filter.mp hAc).2
          have hBtr : B ∩ T = {c} := (Finset.mem_filter.mp hBc).2
          apply Finset.ext
          intro x
          constructor
          · intro hx
            have hxU : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hx)
            have hxU' : x ∈ B ∪ T := heq ▸ hxU
            rcases Finset.mem_union.mp hxU' with hxB | hxT
            · exact hxB
            · have hxI : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
              have hxS : x ∈ ({c} : Finset α) := hAtr ▸ hxI
              have hxc : x = c := Finset.mem_singleton.mp hxS
              have hcI : c ∈ B ∩ T := hBtr.symm ▸ (by simp : c ∈ ({c} : Finset α))
              have hcB : c ∈ B := (Finset.mem_inter.mp hcI).1
              exact hxc.symm ▸ hcB
          · intro hx
            have hxU : x ∈ B ∪ T := Finset.mem_union.mpr (Or.inl hx)
            have hxU' : x ∈ A ∪ T := heq.symm ▸ hxU
            rcases Finset.mem_union.mp hxU' with hxA | hxT
            · exact hxA
            · have hxI : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
              have hxS : x ∈ ({c} : Finset α) := hBtr ▸ hxI
              have hxc : x = c := Finset.mem_singleton.mp hxS
              have hcI : c ∈ A ∩ T := hAtr.symm ▸ (by simp : c ∈ ({c} : Finset α))
              have hcA : c ∈ A := (Finset.mem_inter.mp hcI).1
              exact hxc.symm ▸ hcA
        have hinj : Set.InjOn (fun A : Finset α => A ∪ T) (↑S : Set (Finset α)) := by
          intro A hA B hB heq
          change A ∈ F0 ∪ Fc at hA
          change B ∈ F0 ∪ Fc at hB
          rcases Finset.mem_union.mp hA with hA0 | hAc
          · rcases Finset.mem_union.mp hB with hB0 | hBc
            · exact h00 A hA0 B hB0 heq
            · exfalso
              have hAF : A ∈ F := (Finset.mem_filter.mp hA0).1
              have hAtr : A ∩ T = ∅ := (Finset.mem_filter.mp hA0).2
              have hBF : B ∈ F := (Finset.mem_filter.mp hBc).1
              have hBtr : B ∩ T = {c} := (Finset.mem_filter.mp hBc).2
              exact hcross A B hAF hBF hAtr hBtr heq
          · rcases Finset.mem_union.mp hB with hB0 | hBc
            · exfalso
              have hAF : A ∈ F := (Finset.mem_filter.mp hAc).1
              have hAtr : A ∩ T = {c} := (Finset.mem_filter.mp hAc).2
              have hBF : B ∈ F := (Finset.mem_filter.mp hB0).1
              have hBtr : B ∩ T = ∅ := (Finset.mem_filter.mp hB0).2
              exact hcross B A hBF hAF hBtr hAtr heq.symm
            · exact hcc A hAc B hBc heq
        have himage_subset : S.image (fun A : Finset α => A ∪ T) ⊆ FT := by
          intro B hB
          rcases Finset.mem_image.mp hB with ⟨A, hAS, rfl⟩
          change A ∈ F0 ∪ Fc at hAS
          have hAF : A ∈ F := by
            rcases Finset.mem_union.mp hAS with hA0 | hAc
            · exact (Finset.mem_filter.mp hA0).1
            · exact (Finset.mem_filter.mp hAc).1
          have hUnionF : A ∪ T ∈ F := hc A hAF T hT
          have htrace : (A ∪ T) ∩ T = T := by
            ext x
            simp
          exact Finset.mem_filter.mpr ⟨hUnionF, htrace⟩
        have hScard : S.card = F0.card + Fc.card := Finset.card_union_of_disjoint hdisj
        have himgcard : (S.image (fun A : Finset α => A ∪ T)).card = S.card :=
          Finset.card_image_of_injOn hinj
        have hle : S.card ≤ FT.card := by
          have h := Finset.card_le_card himage_subset
          exact himgcard ▸ h
        have hF0Fc_le_FT : F0.card + Fc.card ≤ FT.card := hScard ▸ hle
        have hFT_sub_freq : FT ⊆ F.filter (fun A => a ∈ A) := by
          intro A hA
          have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
          have hAtr : A ∩ T = T := (Finset.mem_filter.mp hA).2
          have haI : a ∈ A ∩ T := hAtr.symm ▸ haT
          have haA : a ∈ A := (Finset.mem_inter.mp haI).1
          exact Finset.mem_filter.mpr ⟨hAF, haA⟩
        have hFT_le_freq : FT.card ≤ freq F a := by
          simpa [freq] using Finset.card_le_card hFT_sub_freq
        let G : Finset (Finset α) := F.filter (fun A => a ∉ A)
        have hsplit_union : (F.filter (fun A => a ∈ A)) ∪ G = F := by
          apply Finset.ext
          intro A
          constructor
          · intro hA
            rcases Finset.mem_union.mp hA with h1 | h2
            · exact (Finset.mem_filter.mp h1).1
            · exact (Finset.mem_filter.mp h2).1
          · intro hAF
            by_cases haA : a ∈ A
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hAF, haA⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hAF, haA⟩))
        have hsplit_disj : Disjoint (F.filter (fun A => a ∈ A)) G := by
          apply Finset.disjoint_left.mpr
          intro A h1 h2
          have haA : a ∈ A := (Finset.mem_filter.mp h1).2
          have hnot : a ∉ A := (Finset.mem_filter.mp h2).2
          exact hnot haA
        have hsumcard : (F.filter (fun A => a ∈ A)).card + G.card = F.card := by
          have hcard_union : ((F.filter (fun A => a ∈ A)) ∪ G).card = F.card :=
            congrArg Finset.card hsplit_union
          have h := Finset.card_union_of_disjoint hsplit_disj
          exact h.symm.trans hcard_union
        have hfreq_lt_G : freq F a < G.card := by
          have hna : ¬ F.card ≤ 2 * freq F a := by
            simpa [Abundant] using ha
          have hlt : 2 * freq F a < F.card := not_le.mp hna
          have hsum : freq F a + G.card = F.card := by
            simpa [freq] using hsumcard
          omega
        have hG_sub_S : G ⊆ S := by
          intro A hAG
          have hAF : A ∈ F := (Finset.mem_filter.mp hAG).1
          have haNotA : a ∉ A := (Finset.mem_filter.mp hAG).2
          rcases hconf A hAF with h0 | hc' | hpair | hfull
          · have hA0 : A ∈ F0 := Finset.mem_filter.mpr ⟨hAF, h0⟩
            exact Finset.mem_union.mpr (Or.inl hA0)
          · have hAc : A ∈ Fc := Finset.mem_filter.mpr ⟨hAF, hc'⟩
            exact Finset.mem_union.mpr (Or.inr hAc)
          · exfalso
            have haI : a ∈ A ∩ T := hpair.symm ▸ (by simp : a ∈ ({a, b} : Finset α))
            have haA : a ∈ A := (Finset.mem_inter.mp haI).1
            exact haNotA haA
          · exfalso
            have haI : a ∈ A ∩ T := hfull.symm ▸ haT
            have haA : a ∈ A := (Finset.mem_inter.mp haI).1
            exact haNotA haA
        have hG_le_sum : G.card ≤ F0.card + Fc.card := by
          have h := Finset.card_le_card hG_sub_S
          exact hScard ▸ h
        omega
end D06
namespace D01
theorem two_generator_join_excess_point_full_support_only (F : Finset (Finset α)) (T Q R S MQ MR : Finset α) (t p : α)
        (hc : UC F)
        (hQproper : Q ⊂ S) (hRproper : R ⊂ S) (hQR : Q ∪ R = S)
        (hMQ : MQ ∈ F) (htMQ : t ∉ MQ) (hMQT : MQ \ T = Q)
        (hmaxQ : ∀ A ∈ F, t ∉ A → A \ T = Q → A ⊆ MQ)
        (hMR : MR ∈ F) (htMR : t ∉ MR) (hMRT : MR \ T = R)
        (hmaxR : ∀ A ∈ F, t ∉ A → A \ T = R → A ⊆ MR)
        (hoccS : ∃ MS : Finset α, MS ∈ F ∧ t ∉ MS ∧ MS \ T = S ∧ p ∈ MS)
        (hpQ : p ∉ MQ) (hpR : p ∉ MR) (hpT : p ∉ T)
        (hcover : ∀ Q' : Finset α, Q' ∈ (F.filter (fun A => t ∉ A)).image (fun A => A \ T) → Q' ⊂ S → Q' ⊆ Q ∨ Q' ⊆ R) :
        ∀ A ∈ F, t ∉ A → p ∈ A → A \ T ⊆ S → A \ T = S := by
    intro A hA htA hpA hsubS
    by_cases hAS : A \ T = S
    · exact hAS
    · have hproper : A \ T ⊂ S := lt_of_le_of_ne hsubS hAS
      have hmem : A \ T ∈ (F.filter (fun A => t ∉ A)).image (fun A => A \ T) := by
        rw [Finset.mem_image]
        refine ⟨A, ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨hA, htA⟩
      rcases hcover (A \ T) hmem hproper with hAQ | hAR
      · have hB : A ∪ MQ ∈ F := hc A hA MQ hMQ
        have htB : t ∉ A ∪ MQ := by
          intro htB'
          rw [Finset.mem_union] at htB'
          rcases htB' with htA' | htMQ'
          · exact htA htA'
          · exact htMQ htMQ'
        have htrace : (A ∪ MQ) \ T = Q := by
          ext x
          constructor
          · intro hx
            rw [Finset.mem_sdiff, Finset.mem_union] at hx
            rcases hx with ⟨hxunion, hxt⟩
            rcases hxunion with hxA | hxMQ
            · exact hAQ (by
                rw [Finset.mem_sdiff]
                exact ⟨hxA, hxt⟩)
            · have hxMQT : x ∈ MQ \ T := by
                rw [Finset.mem_sdiff]
                exact ⟨hxMQ, hxt⟩
              rw [hMQT] at hxMQT
              exact hxMQT
          · intro hxQ
            rw [Finset.mem_sdiff, Finset.mem_union]
            have hxMQT : x ∈ MQ \ T := by
              rw [hMQT]
              exact hxQ
            rw [Finset.mem_sdiff] at hxMQT
            exact ⟨Or.inr hxMQT.1, hxMQT.2⟩
        have hsubMQ : A ∪ MQ ⊆ MQ := hmaxQ (A ∪ MQ) hB htB htrace
        have hpB : p ∈ A ∪ MQ := by
          rw [Finset.mem_union]
          exact Or.inl hpA
        exfalso
        exact hpQ (hsubMQ hpB)
      · have hB : A ∪ MR ∈ F := hc A hA MR hMR
        have htB : t ∉ A ∪ MR := by
          intro htB'
          rw [Finset.mem_union] at htB'
          rcases htB' with htA' | htMR'
          · exact htA htA'
          · exact htMR htMR'
        have htrace : (A ∪ MR) \ T = R := by
          ext x
          constructor
          · intro hx
            rw [Finset.mem_sdiff, Finset.mem_union] at hx
            rcases hx with ⟨hxunion, hxt⟩
            rcases hxunion with hxA | hxMR
            · exact hAR (by
                rw [Finset.mem_sdiff]
                exact ⟨hxA, hxt⟩)
            · have hxMRT : x ∈ MR \ T := by
                rw [Finset.mem_sdiff]
                exact ⟨hxMR, hxt⟩
              rw [hMRT] at hxMRT
              exact hxMRT
          · intro hxR
            rw [Finset.mem_sdiff, Finset.mem_union]
            have hxMRT : x ∈ MR \ T := by
              rw [hMRT]
              exact hxR
            rw [Finset.mem_sdiff] at hxMRT
            exact ⟨Or.inr hxMRT.1, hxMRT.2⟩
        have hsubMR : A ∪ MR ⊆ MR := hmaxR (A ∪ MR) hB htB htrace
        have hpB : p ∈ A ∪ MR := by
          rw [Finset.mem_union]
          exact Or.inl hpA
        exfalso
        exact hpR (hsubMR hpB)
end D01
namespace D03
theorem confined_x_omission_absorber_outside_split (F : Finset (Finset α)) (T M : Finset α) (x : α) (hc : UC F) (hT : T ∈ F) (hxT : x ∉ T) (hxfree : ∀ A ∈ F, x ∉ A → A ⊆ M) (hconf : ∀ C ∈ F, x ∈ C → T ⊆ C) (homit : ∀ t ∈ T, ∃ O ∈ F, t ∉ O ∧ x ∉ O ∧ O ⊂ M ∧ (∀ A ∈ F, t ∉ A → A ⊆ O)) : (∃ O ∈ F, ∃ t ∈ T, t ∉ O ∧ x ∉ O ∧ O ⊂ M ∧ (O \ T).Nonempty ∧ O ∪ T ∈ F ∧ T ⊂ O ∪ T ∧ O ∪ T ⊆ M) ∨ (∀ A ∈ F, ¬ A ⊆ T → T ⊆ A) := by
    classical
    by_cases h : ∃ O ∈ F, ∃ t ∈ T, t ∉ O ∧ x ∉ O ∧ O ⊂ M ∧ (O \ T).Nonempty
    · rcases h with ⟨O, hOF, t, htT, htO, hxO, hOM, hdiff⟩
      refine Or.inl ⟨O, hOF, t, htT, htO, hxO, hOM, hdiff, ?_, ?_, ?_⟩
      · exact hc O hOF T hT
      · rcases hdiff with ⟨y, hy⟩
        have hyO : y ∈ O := (Finset.mem_sdiff.mp hy).1
        have hyT : y ∉ T := (Finset.mem_sdiff.mp hy).2
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro z hzT
          exact Finset.mem_union.mpr (Or.inr hzT)
        · intro hEq
          have hyU : y ∈ O ∪ T := Finset.mem_union.mpr (Or.inl hyO)
          have hyTin : y ∈ T := hEq.symm ▸ hyU
          exact hyT hyTin
      · have hOsub : O ⊆ M := (Finset.ssubset_iff_subset_ne.mp hOM).1
        have hTsub : T ⊆ M := hxfree T hT hxT
        exact Finset.union_subset hOsub hTsub
    · refine Or.inr ?_
      intro A hAF hnotSubT
      by_contra hTnotA
      rcases Finset.not_subset.mp hTnotA with ⟨t, htT, htA⟩
      rcases homit t htT with ⟨O, hOF, htO, hxO, hOM, habs⟩
      have hAsubO : A ⊆ O := habs A hAF htA
      have hOsubT : O ⊆ T := by
        intro y hyO
        by_contra hyT
        have hyDiff : y ∈ O \ T := Finset.mem_sdiff.mpr ⟨hyO, hyT⟩
        have hdiff : (O \ T).Nonempty := ⟨y, hyDiff⟩
        exact h ⟨O, hOF, t, htT, htO, hxO, hOM, hdiff⟩
      have hAsubT : A ⊆ T := by
        intro y hyA
        exact hOsubT (hAsubO hyA)
      exact hnotSubT hAsubT
end D03
namespace D10
theorem positive_local_margin_forces_point_outside_triple_and_u (F : Finset (Finset α)) (T N : Finset α) (u x w z : α) (hc : UC F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hbad : ¬ Winner F) (hpos : (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card - (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card = 1) : ∃ a, a ∈ N ∧ a ∉ T ∧ a ≠ u := by
    classical
    let Pfree : Finset (Finset α) := F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)
    let Pcont : Finset (Finset α) := F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)
    have hpos' : Pfree.card - Pcont.card = 1 := by
      simpa [Pfree, Pcont] using hpos
    have hfree_pos : 0 < Pfree.card := by omega
    obtain ⟨A, hA⟩ := Finset.card_pos.mp hfree_pos
    have hAf : A ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A) := by
      simpa [Pfree] using hA
    obtain ⟨hAF, huA, hAer, hAunion, hwA⟩ := Finset.mem_filter.mp hAf
    have hTsubN : T ⊆ N := by
      intro y hy
      rw [← hAunion]
      exact Finset.mem_union.mpr (Or.inr hy)
    have huN : u ∈ N := by
      rw [← hAunion]
      exact Finset.mem_union.mpr (Or.inl huA)
    have hchain := positive_local_w_margin_forces_double_deletion_chain F T N u x w z hc hTmem hTset hxw hxz hwz huT hdom hpos
    rcases hchain with ⟨hNmem, hNdel, hNw, hNwu, hNwz, hNwzu, hnoz⟩
    by_contra hnores
    have hNsub : N ⊆ T ∪ {u} := by
      intro y hy
      by_contra hy_not
      apply hnores
      refine ⟨y, hy, ?_, ?_⟩
      · intro hyT
        exact hy_not (Finset.mem_union.mpr (Or.inl hyT))
      · intro hyu
        apply hy_not
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hyu))
    have hTusub : T ∪ {u} ⊆ N := by
      intro y hy
      rcases Finset.mem_union.mp hy with hyT | hySing
      · exact hTsubN hyT
      · have hyu : y = u := Finset.mem_singleton.mp hySing
        rw [hyu]
        exact huN
    have hN : N = T ∪ {u} := Finset.ext fun y => ⟨fun hy => hNsub hy, fun hy => hTusub hy⟩
    have hxT : x ∈ T := by
      rw [hTset]
      simp
    have hxu : x ≠ u := by
      intro h
      exact huT (h ▸ hxT)
    have hsingle : ((N.erase w).erase z).erase u = ({x} : Finset α) := by
      ext y
      constructor
      · intro hy
        have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
        have hyzmem : y ∈ (N.erase w).erase z := (Finset.mem_erase.mp hy).2
        have hyz : y ≠ z := (Finset.mem_erase.mp hyzmem).1
        have hywmem : y ∈ N.erase w := (Finset.mem_erase.mp hyzmem).2
        have hyw : y ≠ w := (Finset.mem_erase.mp hywmem).1
        have hyN : y ∈ N := (Finset.mem_erase.mp hywmem).2
        rw [hN] at hyN
        rcases Finset.mem_union.mp hyN with hyT | hyU
        · rw [hTset] at hyT
          simp at hyT
          rcases hyT with hyx | hywEq | hyzEq
          · rw [hyx]
            exact Finset.mem_singleton.mpr rfl
          · exact False.elim (hyw hywEq)
          · exact False.elim (hyz hyzEq)
        · have hyuEq : y = u := Finset.mem_singleton.mp hyU
          exact False.elim (hyu hyuEq)
      · intro hy
        have hyx : y = x := Finset.mem_singleton.mp hy
        rw [hyx]
        apply Finset.mem_erase.mpr
        refine ⟨hxu, ?_⟩
        apply Finset.mem_erase.mpr
        refine ⟨hxz, ?_⟩
        apply Finset.mem_erase.mpr
        refine ⟨hxw, ?_⟩
        exact hTsubN hxT
    have hxmem : ({x} : Finset α) ∈ F := by
      rw [← hsingle]
      exact hNwzu
    have hab : Abundant F x := singleton_abundant F hc x hxmem
    exact hbad ⟨x, hab⟩
end D10
namespace D04
theorem trace_fiber_singleton_le_pairs_succ (T : Finset α) (hT : T.card = 3) (K : Finset (Finset α)) (hsub : ∀ S ∈ K, S ⊆ T) (hunion : ∀ S ∈ K, ∀ R ∈ K, S ∪ R ∈ K) (hTmem : T ∈ K) : (K.filter (fun S => S.card = 1)).card ≤ (K.filter (fun S => S.card = 2)).card + 1 := by
    let A : Finset (Finset α) := K.filter (fun S : Finset α => S.card = 1)
    let B : Finset (Finset α) := K.filter (fun S : Finset α => S.card = 2)
    change A.card ≤ B.card + 1
    by_cases hA0 : A.card = 0
    · rw [hA0]
      exact Nat.zero_le (B.card + 1)
    · have hpos : 0 < A.card := Nat.pos_of_ne_zero hA0
      obtain ⟨S0, hS0⟩ := Finset.card_pos.mp hpos
      have hS0A : S0 ∈ A := hS0
      have hS0K : S0 ∈ K := (Finset.mem_filter.mp hS0A).1
      have hS0card : S0.card = 1 := (Finset.mem_filter.mp hS0A).2
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hS0card
      rw [hs] at hS0 hS0K
      let C : Finset (Finset α) := (A.erase {s}).image (fun S : Finset α => S ∪ {s})
      have hCsub : C ⊆ B := by
        intro Z hZ
        change Z ∈ (A.erase {s}).image (fun S : Finset α => S ∪ {s}) at hZ
        rcases Finset.mem_image.mp hZ with ⟨X, hX, hXZ⟩
        change X ∪ {s} = Z at hXZ
        rcases Finset.mem_erase.mp hX with ⟨hXne, hXA⟩
        have hXK : X ∈ K := (Finset.mem_filter.mp hXA).1
        have hXcard : X.card = 1 := (Finset.mem_filter.mp hXA).2
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hXcard
        rw [hx] at hXne hXK hXZ
        have hxs : x ≠ s := fun h => hXne (by rw [h])
        have hUnionK : ({x} : Finset α) ∪ {s} ∈ K := hunion {x} hXK {s} hS0K
        have hUnionCard : (({x} : Finset α) ∪ {s}).card = 2 := by
          simp [hxs]
        rw [← hXZ]
        exact Finset.mem_filter.mpr ⟨hUnionK, hUnionCard⟩
      have hinj : Set.InjOn (fun S : Finset α => S ∪ {s}) ↑(A.erase {s}) := by
        intro X hX Y hY hXY
        change X ∈ A.erase {s} at hX
        change Y ∈ A.erase {s} at hY
        change X ∪ {s} = Y ∪ {s} at hXY
        rcases Finset.mem_erase.mp hX with ⟨hXne, hXA⟩
        rcases Finset.mem_erase.mp hY with ⟨_, hYA⟩
        have hXcard : X.card = 1 := (Finset.mem_filter.mp hXA).2
        have hYcard : Y.card = 1 := (Finset.mem_filter.mp hYA).2
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hXcard
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hYcard
        rw [hx] at hXne hXY
        rw [hy] at hXY
        have hxmem : x ∈ ({x} : Finset α) ∪ {s} :=
          Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr rfl))
        rw [hXY] at hxmem
        rcases Finset.mem_union.mp hxmem with hxy | hxs
        · have hxy_eq : x = y := Finset.mem_singleton.mp hxy
          rw [hx, hy, hxy_eq]
        · have hx_s : x = s := Finset.mem_singleton.mp hxs
          exfalso
          exact hXne (by rw [hx_s])
      have hcard_image : C.card = (A.erase {s}).card := by
        change ((A.erase {s}).image (fun S : Finset α => S ∪ {s})).card = (A.erase {s}).card
        exact Finset.card_image_of_injOn hinj
      have hle : C.card ≤ B.card := Finset.card_le_card hCsub
      have herase : (A.erase {s}).card + 1 = A.card := Finset.card_erase_add_one hS0
      omega
end D04
namespace D05
theorem three_pair_trace_absorbers_above_minimal_full_trace (F : Finset (Finset α)) (T U A B C D : Finset α) (x y z : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hA : A ∈ F) (hAtrace : A ∩ T = {x, y}) (hB : B ∈ F) (hBtrace : B ∩ T = {z}) (hC : C ∈ F) (hCtrace : C ∩ T = {x}) (hD : D ∈ F) (hDtrace : D ∩ T = {y}) (hBout : B \ T = A \ T) (hCout : C \ T = A \ T) (hDout : D \ T = A \ T) (hUeq : A ∪ B = U) (hS : (A \ T).Nonempty) (hUmin : ∀ V ∈ F, T ⊂ V → U ⊆ V) : ∃ Q ∈ F, ∃ M ∈ F, ∃ N ∈ F, Q ∩ T = {x, y} ∧ M ∩ T = {x, z} ∧ N ∩ T = {y, z} ∧ A ⊆ Q ∧ C ∪ B ⊆ M ∧ D ∪ B ⊆ N ∧ (∀ E ∈ F, E ∩ T ⊆ {x, y} → E ⊆ Q) ∧ (∀ E ∈ F, E ∩ T ⊆ {x, z} → E ⊆ M) ∧ (∀ E ∈ F, E ∩ T ⊆ {y, z} → E ⊆ N) ∧ U ⊆ Q ∪ M ∧ U ⊆ Q ∪ N ∧ U ⊆ M ∪ N := by
    have exists_card_max : ∀ S : Finset (Finset α), S.Nonempty →
        ∃ Q ∈ S, ∀ E ∈ S, E.card ≤ Q.card := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro h
          rcases h with ⟨q, hq⟩
          exact absurd hq (by simp)
      | insert a s ha ih =>
          intro hs
          by_cases hs0 : s.Nonempty
          · obtain ⟨Q, hQs, hQmax⟩ := ih hs0
            by_cases hle : a.card ≤ Q.card
            · refine ⟨Q, ?_, ?_⟩
              · exact Finset.mem_insert.mpr (Or.inr hQs)
              · intro E hE
                rcases Finset.mem_insert.mp hE with rfl | hEs
                · exact hle
                · exact hQmax E hEs
            · refine ⟨a, ?_, ?_⟩
              · exact Finset.mem_insert.mpr (Or.inl rfl)
              · intro E hE
                rcases Finset.mem_insert.mp hE with rfl | hEs
                · exact le_rfl
                · have hEcard : E.card ≤ Q.card := hQmax E hEs
                  have hQlt : Q.card < a.card := lt_of_not_ge hle
                  exact le_trans hEcard (le_of_lt hQlt)
          · refine ⟨a, Finset.mem_insert.mpr (Or.inl rfl), ?_⟩
            intro E hE
            rcases Finset.mem_insert.mp hE with rfl | hEs
            · exact le_rfl
            · exfalso
              exact hs0 ⟨E, hEs⟩
    have exists_absorber : ∀ (P Q0 : Finset α), Q0 ∈ F → Q0 ∩ T ⊆ P →
        ∃ Q ∈ F, Q0 ⊆ Q ∧ Q ∩ T ⊆ P ∧ (∀ E ∈ F, E ∩ T ⊆ P → E ⊆ Q) := by
      intro P Q0 hQ0 hQ0P
      let G : Finset (Finset α) := F.filter (fun E => Q0 ⊆ E ∧ E ∩ T ⊆ P)
      have hG : G.Nonempty := by
        refine ⟨Q0, ?_⟩
        exact Finset.mem_filter.mpr ⟨hQ0, ⟨fun a ha => ha, hQ0P⟩⟩
      obtain ⟨Q, hQG, hQmax⟩ := exists_card_max G hG
      obtain ⟨hQF, hQcond⟩ := Finset.mem_filter.mp hQG
      obtain ⟨hQ0Q, hQTP⟩ := hQcond
      refine ⟨Q, hQF, hQ0Q, hQTP, ?_⟩
      intro E hEF hETP
      have hUnionF : Q ∪ E ∈ F := hc Q hQF E hEF
      have hUnionQ0 : Q0 ⊆ Q ∪ E := by
        intro a ha
        exact Finset.mem_union.mpr (Or.inl (hQ0Q ha))
      have hUnionTP : (Q ∪ E) ∩ T ⊆ P := by
        intro a ha
        rcases Finset.mem_inter.mp ha with ⟨haUnion, haT⟩
        rcases Finset.mem_union.mp haUnion with hQ | hE
        · exact hQTP (Finset.mem_inter.mpr ⟨hQ, haT⟩)
        · exact hETP (Finset.mem_inter.mpr ⟨hE, haT⟩)
      have hUnionG : Q ∪ E ∈ G :=
        Finset.mem_filter.mpr ⟨hUnionF, ⟨hUnionQ0, hUnionTP⟩⟩
      have hQsubUnion : Q ⊆ Q ∪ E := by
        intro a ha
        exact Finset.mem_union.mpr (Or.inl ha)
      have hcardle : (Q ∪ E).card ≤ Q.card := hQmax (Q ∪ E) hUnionG
      have hEq : Q = Q ∪ E := Finset.eq_of_subset_of_card_le hQsubUnion hcardle
      intro a haE
      have haUnion : a ∈ Q ∪ E := Finset.mem_union.mpr (Or.inr haE)
      rw [← hEq] at haUnion
      exact haUnion
    have hCBtraceSub : (C ∪ B) ∩ T ⊆ {x, z} := by
      intro a ha
      rcases Finset.mem_inter.mp ha with ⟨haUnion, haT⟩
      rcases Finset.mem_union.mp haUnion with hC | hB
      · have hCT : a ∈ C ∩ T := Finset.mem_inter.mpr ⟨hC, haT⟩
        rw [hCtrace] at hCT
        have hax : a = x := Finset.mem_singleton.mp hCT
        rw [hax]
        simp
      · have hBT : a ∈ B ∩ T := Finset.mem_inter.mpr ⟨hB, haT⟩
        rw [hBtrace] at hBT
        have haz : a = z := Finset.mem_singleton.mp hBT
        rw [haz]
        simp
    have hDBtraceSub : (D ∪ B) ∩ T ⊆ {y, z} := by
      intro a ha
      rcases Finset.mem_inter.mp ha with ⟨haUnion, haT⟩
      rcases Finset.mem_union.mp haUnion with hD | hB
      · have hDT : a ∈ D ∩ T := Finset.mem_inter.mpr ⟨hD, haT⟩
        rw [hDtrace] at hDT
        have hay : a = y := Finset.mem_singleton.mp hDT
        rw [hay]
        simp
      · have hBT : a ∈ B ∩ T := Finset.mem_inter.mpr ⟨hB, haT⟩
        rw [hBtrace] at hBT
        have haz : a = z := Finset.mem_singleton.mp hBT
        rw [haz]
        simp
    obtain ⟨Q, hQF, hAQ, hQTP, hQabs⟩ :=
      exists_absorber {x, y} A hA (by
        intro a ha
        rw [hAtrace] at ha
        exact ha)
    obtain ⟨M, hMF, hCBM, hMTP, hMabs⟩ :=
      exists_absorber {x, z} (C ∪ B) (hc C hC B hB) hCBtraceSub
    obtain ⟨N, hNF, hDBN, hNTP, hNabs⟩ :=
      exists_absorber {y, z} (D ∪ B) (hc D hD B hB) hDBtraceSub
    have hxT : x ∈ T := by
      rw [hTset]
      simp
    have hyT : y ∈ T := by
      rw [hTset]
      simp
    have hzT : z ∈ T := by
      rw [hTset]
      simp
    have hxA : x ∈ A := by
      have h : x ∈ A ∩ T := by
        rw [hAtrace]
        simp
      exact (Finset.mem_inter.mp h).1
    have hyA : y ∈ A := by
      have h : y ∈ A ∩ T := by
        rw [hAtrace]
        simp
      exact (Finset.mem_inter.mp h).1
    have hxC : x ∈ C := by
      have h : x ∈ C ∩ T := by
        rw [hCtrace]
        simp
      exact (Finset.mem_inter.mp h).1
    have hyD : y ∈ D := by
      have h : y ∈ D ∩ T := by
        rw [hDtrace]
        simp
      exact (Finset.mem_inter.mp h).1
    have hzB : z ∈ B := by
      have h : z ∈ B ∩ T := by
        rw [hBtrace]
        simp
      exact (Finset.mem_inter.mp h).1
    have hQtrace : Q ∩ T = {x, y} := by
      refine Finset.Subset.antisymm hQTP ?_
      intro a ha
      have haAT : a ∈ A ∩ T := by
        rw [hAtrace]
        exact ha
      rcases Finset.mem_inter.mp haAT with ⟨haA, haT⟩
      exact Finset.mem_inter.mpr ⟨hAQ haA, haT⟩
    have hMtrace : M ∩ T = {x, z} := by
      refine Finset.Subset.antisymm hMTP ?_
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨hCBM (Finset.mem_union.mpr (Or.inl hxC)), hxT⟩
      · exact Finset.mem_inter.mpr
          ⟨hCBM (Finset.mem_union.mpr (Or.inr hzB)), hzT⟩
    have hNtrace : N ∩ T = {y, z} := by
      refine Finset.Subset.antisymm hNTP ?_
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨hDBN (Finset.mem_union.mpr (Or.inl hyD)), hyT⟩
      · exact Finset.mem_inter.mpr
          ⟨hDBN (Finset.mem_union.mpr (Or.inr hzB)), hzT⟩
    have hTsubQM : T ⊆ Q ∪ M := by
      intro a ha
      rw [hTset] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Finset.mem_union.mpr (Or.inl (hAQ hxA))
      · exact Finset.mem_union.mpr (Or.inl (hAQ hyA))
      · exact Finset.mem_union.mpr
          (Or.inr (hCBM (Finset.mem_union.mpr (Or.inr hzB))))
    have hTsubQN : T ⊆ Q ∪ N := by
      intro a ha
      rw [hTset] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Finset.mem_union.mpr (Or.inl (hAQ hxA))
      · exact Finset.mem_union.mpr (Or.inl (hAQ hyA))
      · exact Finset.mem_union.mpr
          (Or.inr (hDBN (Finset.mem_union.mpr (Or.inr hzB))))
    have hTsubMN : T ⊆ M ∪ N := by
      intro a ha
      rw [hTset] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact Finset.mem_union.mpr
          (Or.inl (hCBM (Finset.mem_union.mpr (Or.inl hxC))))
      · exact Finset.mem_union.mpr
          (Or.inr (hDBN (Finset.mem_union.mpr (Or.inl hyD))))
      · exact Finset.mem_union.mpr
          (Or.inl (hCBM (Finset.mem_union.mpr (Or.inr hzB))))
    obtain ⟨s, hs⟩ := hS
    have hsA : s ∈ A := (Finset.mem_sdiff.mp hs).1
    have hsNotT : s ∉ T := (Finset.mem_sdiff.mp hs).2
    have hsQ : s ∈ Q := hAQ hsA
    have hsCdiff : s ∈ C \ T := by
      rw [hCout]
      exact hs
    have hsC : s ∈ C := (Finset.mem_sdiff.mp hsCdiff).1
    have hsM : s ∈ M := hCBM (Finset.mem_union.mpr (Or.inl hsC))
    have hne_QM : T ≠ Q ∪ M := by
      intro hEq
      have hsUnion : s ∈ Q ∪ M := Finset.mem_union.mpr (Or.inl hsQ)
      have hsT : s ∈ T := by
        rw [hEq]
        exact hsUnion
      exact hsNotT hsT
    have hne_QN : T ≠ Q ∪ N := by
      intro hEq
      have hsUnion : s ∈ Q ∪ N := Finset.mem_union.mpr (Or.inl hsQ)
      have hsT : s ∈ T := by
        rw [hEq]
        exact hsUnion
      exact hsNotT hsT
    have hne_MN : T ≠ M ∪ N := by
      intro hEq
      have hsUnion : s ∈ M ∪ N := Finset.mem_union.mpr (Or.inl hsM)
      have hsT : s ∈ T := by
        rw [hEq]
        exact hsUnion
      exact hsNotT hsT
    have hstrict_QM : T ⊂ Q ∪ M :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hTsubQM, hne_QM⟩
    have hstrict_QN : T ⊂ Q ∪ N :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hTsubQN, hne_QN⟩
    have hstrict_MN : T ⊂ M ∪ N :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hTsubMN, hne_MN⟩
    have hQM_F : Q ∪ M ∈ F := hc Q hQF M hMF
    have hQN_F : Q ∪ N ∈ F := hc Q hQF N hNF
    have hMN_F : M ∪ N ∈ F := hc M hMF N hNF
    have hUQM : U ⊆ Q ∪ M := hUmin (Q ∪ M) hQM_F hstrict_QM
    have hUQN : U ⊆ Q ∪ N := hUmin (Q ∪ N) hQN_F hstrict_QN
    have hUMN : U ⊆ M ∪ N := hUmin (M ∪ N) hMN_F hstrict_MN
    exact ⟨Q, hQF, M, hMF, N, hNF, hQtrace, hMtrace, hNtrace,
      hAQ, hCBM, hDBN, hQabs, hMabs, hNabs, hUQM, hUQN, hUMN⟩
end D05
namespace D10
theorem positive_margin_collision_w_subset_contains_z (F : Finset (Finset α)) (T N R : Finset α) (u x w z : α) (hc : UC F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hpos : (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card - (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card = 1) (hR : R ∈ F) (huR : u ∈ R) (hRdel : R.erase u ∈ F) (hRsub : R ⊆ N) (hwR : w ∈ R) : z ∈ R := by
    classical
    have hchain := positive_local_w_margin_forces_double_deletion_chain F T N u x w z hc hTmem hTset hxw hxz hwz huT hdom hpos
    rcases hchain with ⟨hNmem, hNdel, hNw, hNwu, hQ, hQdel, hnoz⟩
    by_contra hznotR
    let Q : Finset α := (N.erase w).erase z
    have hQmem : Q ∈ F := by
      simpa [Q] using hQ
    have hQdelF : Q.erase u ∈ F := by
      simpa [Q] using hQdel
    have hRsubEraseZ : R ⊆ N.erase z := by
      intro y hy
      apply Finset.mem_erase.mpr
      refine ⟨?_, hRsub hy⟩
      intro hyz
      apply hznotR
      rw [← hyz]
      exact hy
    have hQsubEraseZ : Q ⊆ N.erase z := by
      intro y hy
      have hyz : y ≠ z := (Finset.mem_erase.mp hy).1
      have hyN : y ∈ N := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
      exact Finset.mem_erase.mpr ⟨hyz, hyN⟩
    have hU1eq : R ∪ Q = N.erase z := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        rcases Finset.mem_union.mp hy with hyR | hyQ
        · exact hRsubEraseZ hyR
        · exact hQsubEraseZ hyQ
      · intro hy
        have hyz : y ≠ z := (Finset.mem_erase.mp hy).1
        have hyN : y ∈ N := (Finset.mem_erase.mp hy).2
        by_cases hyR : y ∈ R
        · exact Finset.mem_union.mpr (Or.inl hyR)
        · apply Finset.mem_union.mpr
          right
          apply Finset.mem_erase.mpr
          refine ⟨hyz, ?_⟩
          apply Finset.mem_erase.mpr
          refine ⟨?_, hyN⟩
          intro hyw
          apply hyR
          rw [hyw]
          exact hwR
    have hNeraseZ : N.erase z ∈ F := by
      have hjoin := hc R hR Q hQmem
      rw [hU1eq] at hjoin
      exact hjoin
    have hRdelSub : R.erase u ⊆ (N.erase z).erase u := by
      intro y hy
      have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
      have hyR : y ∈ R := (Finset.mem_erase.mp hy).2
      exact Finset.mem_erase.mpr ⟨hyu, hRsubEraseZ hyR⟩
    have hQdelSub : Q.erase u ⊆ (N.erase z).erase u := by
      intro y hy
      have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
      have hyQ : y ∈ Q := (Finset.mem_erase.mp hy).2
      exact Finset.mem_erase.mpr ⟨hyu, hQsubEraseZ hyQ⟩
    have hU2eq : R.erase u ∪ Q.erase u = (N.erase z).erase u := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        rcases Finset.mem_union.mp hy with hyR | hyQ
        · exact hRdelSub hyR
        · exact hQdelSub hyQ
      · intro hy
        have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
        have hyNz : y ∈ N.erase z := (Finset.mem_erase.mp hy).2
        have hyz : y ≠ z := (Finset.mem_erase.mp hyNz).1
        have hyN : y ∈ N := (Finset.mem_erase.mp hyNz).2
        by_cases hyR : y ∈ R
        · apply Finset.mem_union.mpr
          left
          exact Finset.mem_erase.mpr ⟨hyu, hyR⟩
        · apply Finset.mem_union.mpr
          right
          apply Finset.mem_erase.mpr
          refine ⟨hyu, ?_⟩
          apply Finset.mem_erase.mpr
          refine ⟨hyz, ?_⟩
          apply Finset.mem_erase.mpr
          refine ⟨?_, hyN⟩
          intro hyw
          apply hyR
          rw [hyw]
          exact hwR
    have hNeraseZU : (N.erase z).erase u ∈ F := by
      have hjoin := hc (R.erase u) hRdel (Q.erase u) hQdelF
      rw [hU2eq] at hjoin
      exact hjoin
    exact hnoz ⟨hNeraseZ, hNeraseZU⟩
end D10
namespace D08
theorem join_defect_canonicalizes_singleton_support_collisions (F : Finset (Finset α)) (T : Finset α) (a b : α) (D : Finset α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (hD : D ∈ (F.image (fun A : Finset α => A ∪ T)).filter (fun B => ((B \ T) ∪ ({a, b} : Finset α)) ∈ F)) (hBa : ∃ B : Finset α, B ∈ (F.image (fun A : Finset α => A ∪ T)).filter (fun B => ((B \ T) ∪ ({a} : Finset α)) ∈ F) ∧ B ⊆ D) (hBb : ∃ C : Finset α, C ∈ (F.image (fun A : Finset α => A ∪ T)).filter (fun B => ((B \ T) ∪ ({b} : Finset α)) ∈ F) ∧ C ⊆ D) : ∃ B0 C0 : Finset α, B0 ∈ (F.image (fun A : Finset α => A ∪ T)).filter (fun B => ((B \ T) ∪ ({a} : Finset α)) ∈ F) ∧ C0 ∈ (F.image (fun A : Finset α => A ∪ T)).filter (fun B => ((B \ T) ∪ ({b} : Finset α)) ∈ F) ∧ B0 ⊆ D ∧ C0 ⊆ D ∧ (∀ B ∈ (F.image (fun A : Finset α => A ∪ T)).filter (fun B => ((B \ T) ∪ ({a} : Finset α)) ∈ F), B ⊆ D → B ⊆ B0) ∧ (∀ C ∈ (F.image (fun A : Finset α => A ∪ T)).filter (fun B => ((B \ T) ∪ ({b} : Finset α)) ∈ F), C ⊆ D → C ⊆ C0) ∧ (∀ B ∈ (F.image (fun A : Finset α => A ∪ T)).filter (fun B => ((B \ T) ∪ ({a} : Finset α)) ∈ F), ∀ C ∈ (F.image (fun A : Finset α => A ∪ T)).filter (fun B => ((B \ T) ∪ ({b} : Finset α)) ∈ F), B ∪ C = D → B ⊆ B0 ∧ C ⊆ C0) ∧ (B0 ∪ C0 = D ∨ ∃ p : α, p ∈ D \ (B0 ∪ C0) ∧ p ∉ T ∧ (∀ B ∈ (F.image (fun A : Finset α => A ∪ T)).filter (fun B => ((B \ T) ∪ ({a} : Finset α)) ∈ F), B ⊆ D → p ∉ B) ∧ (∀ C ∈ (F.image (fun A : Finset α => A ∪ T)).filter (fun B => ((B \ T) ∪ ({b} : Finset α)) ∈ F), C ⊆ D → p ∉ C)) := by
    let SA : Finset (Finset α) :=
      (F.image (fun A : Finset α => A ∪ T)).filter
        (fun B => ((B \ T) ∪ ({a} : Finset α)) ∈ F)
    let SB : Finset (Finset α) :=
      (F.image (fun A : Finset α => A ∪ T)).filter
        (fun B => ((B \ T) ∪ ({b} : Finset α)) ∈ F)
    have hSAnon : (SA.filter (fun B => B ⊆ D)).Nonempty := by
      rcases hBa with ⟨B, hB, hBD⟩
      change B ∈ SA at hB
      exact ⟨B, Finset.mem_filter.mpr ⟨hB, hBD⟩⟩
    have hSBnon : (SB.filter (fun B => B ⊆ D)).Nonempty := by
      rcases hBb with ⟨C, hC, hCD⟩
      change C ∈ SB at hC
      exact ⟨C, Finset.mem_filter.mpr ⟨hC, hCD⟩⟩
    have max_exists :
        ∀ S : Finset (Finset α), S.Nonempty →
          ∃ M ∈ S, ∀ B ∈ S, M ⊆ B → B = M := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro hS
          rcases hS with ⟨B, hB⟩
          have hFalse : False := by simpa using hB
          exact False.elim hFalse
      | insert x s hx ih =>
          intro hS
          by_cases hs : s.Nonempty
          · rcases ih hs with ⟨M, hM, hmax⟩
            by_cases hMx : M ⊆ x
            · refine ⟨x, ?_, ?_⟩
              · exact Finset.mem_insert.mpr (Or.inl rfl)
              · intro B hB hxB
                rw [Finset.mem_insert] at hB
                rcases hB with hBx | hBs
                · exact hBx
                · have hMB : M ⊆ B := by
                    intro y hy
                    exact hxB (hMx hy)
                  have hBM : B = M := hmax B hBs hMB
                  have hxM : x ⊆ M := by
                    rw [hBM] at hxB
                    exact hxB
                  have hxEqM : x = M := by
                    apply Finset.ext
                    intro y
                    constructor
                    · intro hy
                      exact hxM hy
                    · intro hy
                      exact hMx hy
                  exact hBM.trans hxEqM.symm
            · refine ⟨M, ?_, ?_⟩
              · exact Finset.mem_insert.mpr (Or.inr hM)
              · intro B hB hMB
                rw [Finset.mem_insert] at hB
                rcases hB with hBx | hBs
                · rw [hBx] at hMB
                  exact False.elim (hMx hMB)
                · exact hmax B hBs hMB
          · refine ⟨x, ?_, ?_⟩
            · exact Finset.mem_insert.mpr (Or.inl rfl)
            · intro B hB hxB
              rw [Finset.mem_insert] at hB
              rcases hB with hBx | hBs
              · exact hBx
              · exact False.elim (hs ⟨B, hBs⟩)
    have union_closed : ∀ (t : α) (B B' : Finset α),
        B ∈ (F.image (fun A : Finset α => A ∪ T)).filter
          (fun B => ((B \ T) ∪ ({t} : Finset α)) ∈ F) →
        B' ∈ (F.image (fun A : Finset α => A ∪ T)).filter
          (fun B => ((B \ T) ∪ ({t} : Finset α)) ∈ F) →
        B ∪ B' ∈ (F.image (fun A : Finset α => A ∪ T)).filter
          (fun B => ((B \ T) ∪ ({t} : Finset α)) ∈ F) := by
      intro t B B' hB hB'
      rcases Finset.mem_filter.mp hB with ⟨hBimg, hBsup⟩
      rcases Finset.mem_filter.mp hB' with ⟨hB'img, hB'sup⟩
      rcases Finset.mem_image.mp hBimg with ⟨A, hAF, hAeq⟩
      rcases Finset.mem_image.mp hB'img with ⟨A', hA'F, hA'eq⟩
      apply Finset.mem_filter.mpr
      constructor
      · rw [Finset.mem_image]
        refine ⟨A ∪ A', hc A hAF A' hA'F, ?_⟩
        rw [← hAeq, ← hA'eq]
        apply Finset.ext
        intro y
        constructor
        · intro hy
          rcases Finset.mem_union.mp hy with hyAA' | hyT
          · rcases Finset.mem_union.mp hyAA' with hyA | hyA'
            · exact Finset.mem_union.mpr
                (Or.inl (Finset.mem_union.mpr (Or.inl hyA)))
            · exact Finset.mem_union.mpr
                (Or.inr (Finset.mem_union.mpr (Or.inl hyA')))
          · exact Finset.mem_union.mpr
              (Or.inl (Finset.mem_union.mpr (Or.inr hyT)))
        · intro hy
          rcases Finset.mem_union.mp hy with hyAT | hyA'T
          · rcases Finset.mem_union.mp hyAT with hyA | hyT
            · exact Finset.mem_union.mpr
                (Or.inl (Finset.mem_union.mpr (Or.inl hyA)))
            · exact Finset.mem_union.mpr (Or.inr hyT)
          · rcases Finset.mem_union.mp hyA'T with hyA' | hyT
            · exact Finset.mem_union.mpr
                (Or.inl (Finset.mem_union.mpr (Or.inr hyA')))
            · exact Finset.mem_union.mpr (Or.inr hyT)
      · have hjoin :
            ((B \ T) ∪ ({t} : Finset α)) ∪ ((B' \ T) ∪ ({t} : Finset α)) ∈ F :=
          hc ((B \ T) ∪ ({t} : Finset α)) hBsup
            ((B' \ T) ∪ ({t} : Finset α)) hB'sup
        have heq :
            ((B ∪ B') \ T) ∪ ({t} : Finset α) =
              ((B \ T) ∪ ({t} : Finset α)) ∪ ((B' \ T) ∪ ({t} : Finset α)) := by
          apply Finset.ext
          intro y
          constructor
          · intro hy
            rcases Finset.mem_union.mp hy with hyDiff | hyt
            · rcases Finset.mem_sdiff.mp hyDiff with ⟨hyBB', hyT⟩
              rcases Finset.mem_union.mp hyBB' with hyB | hyB'
              · exact Finset.mem_union.mpr
                  (Or.inl (Finset.mem_union.mpr
                    (Or.inl (Finset.mem_sdiff.mpr ⟨hyB, hyT⟩))))
              · exact Finset.mem_union.mpr
                  (Or.inr (Finset.mem_union.mpr
                    (Or.inl (Finset.mem_sdiff.mpr ⟨hyB', hyT⟩))))
            · exact Finset.mem_union.mpr
                (Or.inl (Finset.mem_union.mpr (Or.inr hyt)))
          · intro hy
            rcases Finset.mem_union.mp hy with hyLeft | hyRight
            · rcases Finset.mem_union.mp hyLeft with hyBD | hyt
              · rcases Finset.mem_sdiff.mp hyBD with ⟨hyB, hyT⟩
                exact Finset.mem_union.mpr
                  (Or.inl (Finset.mem_sdiff.mpr
                    ⟨Finset.mem_union.mpr (Or.inl hyB), hyT⟩))
              · exact Finset.mem_union.mpr (Or.inr hyt)
            · rcases Finset.mem_union.mp hyRight with hyB'D | hyt
              · rcases Finset.mem_sdiff.mp hyB'D with ⟨hyB', hyT⟩
                exact Finset.mem_union.mpr
                  (Or.inl (Finset.mem_sdiff.mpr
                    ⟨Finset.mem_union.mpr (Or.inr hyB'), hyT⟩))
              · exact Finset.mem_union.mpr (Or.inr hyt)
        rw [heq]
        exact hjoin
    rcases max_exists (SA.filter (fun B => B ⊆ D)) hSAnon with
      ⟨B0, hB0mem, hB0max⟩
    rcases max_exists (SB.filter (fun B => B ⊆ D)) hSBnon with
      ⟨C0, hC0mem, hC0max⟩
    have hB0SA : B0 ∈ SA := (Finset.mem_filter.mp hB0mem).1
    have hB0D : B0 ⊆ D := (Finset.mem_filter.mp hB0mem).2
    have hC0SB : C0 ∈ SB := (Finset.mem_filter.mp hC0mem).1
    have hC0D : C0 ⊆ D := (Finset.mem_filter.mp hC0mem).2
    have allA : ∀ B ∈ SA, B ⊆ D → B ⊆ B0 := by
      intro B hB hBD
      have hBU : B ∪ B0 ∈ SA := union_closed a B B0 hB hB0SA
      have hBUD : B ∪ B0 ⊆ D := Finset.union_subset hBD hB0D
      have hBUmem : B ∪ B0 ∈ SA.filter (fun B => B ⊆ D) :=
        Finset.mem_filter.mpr ⟨hBU, hBUD⟩
      have hcontains : B0 ⊆ B ∪ B0 := by
        intro y hy
        exact Finset.mem_union.mpr (Or.inr hy)
      have heq : B ∪ B0 = B0 := hB0max (B ∪ B0) hBUmem hcontains
      intro y hyB
      have hyU : y ∈ B ∪ B0 := Finset.mem_union.mpr (Or.inl hyB)
      rw [heq] at hyU
      exact hyU
    have allC : ∀ C ∈ SB, C ⊆ D → C ⊆ C0 := by
      intro C hC hCD
      have hCU : C ∪ C0 ∈ SB := union_closed b C C0 hC hC0SB
      have hCUD : C ∪ C0 ⊆ D := Finset.union_subset hCD hC0D
      have hCUm : C ∪ C0 ∈ SB.filter (fun B => B ⊆ D) :=
        Finset.mem_filter.mpr ⟨hCU, hCUD⟩
      have hcontains : C0 ⊆ C ∪ C0 := by
        intro y hy
        exact Finset.mem_union.mpr (Or.inr hy)
      have heq : C ∪ C0 = C0 := hC0max (C ∪ C0) hCUm hcontains
      intro y hyC
      have hyU : y ∈ C ∪ C0 := Finset.mem_union.mpr (Or.inl hyC)
      rw [heq] at hyU
      exact hyU
    refine ⟨B0, C0, hB0SA, hC0SB, hB0D, hC0D, allA, allC, ?_, ?_⟩
    · intro B hB C hC hBC
      constructor
      · apply allA B hB
        intro y hyB
        rw [← hBC]
        exact Finset.mem_union.mpr (Or.inl hyB)
      · apply allC C hC
        intro y hyC
        rw [← hBC]
        exact Finset.mem_union.mpr (Or.inr hyC)
    · by_cases hEq : B0 ∪ C0 = D
      · exact Or.inl hEq
      · right
        have hUnionSubD : B0 ∪ C0 ⊆ D := Finset.union_subset hB0D hC0D
        have hex : ∃ p : α, p ∈ D \ (B0 ∪ C0) := by
          by_contra hnone
          have hDsub : D ⊆ B0 ∪ C0 := by
            intro y hyD
            by_contra hyU
            have hydiff : y ∈ D \ (B0 ∪ C0) :=
              Finset.mem_sdiff.mpr ⟨hyD, hyU⟩
            exact hnone ⟨y, hydiff⟩
          have heq : D = B0 ∪ C0 := by
            apply Finset.ext
            intro y
            constructor
            · intro hyD
              exact hDsub hyD
            · intro hyU
              exact hUnionSubD hyU
          exact hEq heq.symm
        rcases hex with ⟨p, hp⟩
        have hpnotU : p ∉ B0 ∪ C0 := (Finset.mem_sdiff.mp hp).2
        have hB0T : T ⊆ B0 := by
          have hB0img : B0 ∈ F.image (fun A : Finset α => A ∪ T) :=
            (Finset.mem_filter.mp hB0SA).1
          rcases Finset.mem_image.mp hB0img with ⟨A, hAF, hAeq⟩
          intro y hyT
          rw [← hAeq]
          exact Finset.mem_union.mpr (Or.inr hyT)
        have hC0T : T ⊆ C0 := by
          have hC0img : C0 ∈ F.image (fun A : Finset α => A ∪ T) :=
            (Finset.mem_filter.mp hC0SB).1
          rcases Finset.mem_image.mp hC0img with ⟨A, hAF, hAeq⟩
          intro y hyT
          rw [← hAeq]
          exact Finset.mem_union.mpr (Or.inr hyT)
        have hpT : p ∉ T := by
          intro hpTin
          apply hpnotU
          exact Finset.mem_union.mpr (Or.inl (hB0T hpTin))
        refine ⟨p, hp, hpT, ?_, ?_⟩
        · intro B hB hBD hpB
          have hBB0 : B ⊆ B0 := allA B hB hBD
          have hpB0 : p ∈ B0 := hBB0 hpB
          exact hpnotU (Finset.mem_union.mpr (Or.inl hpB0))
        · intro C hC hCD hpC
          have hCC0 : C ⊆ C0 := allC C hC hCD
          have hpC0 : p ∈ C0 := hCC0 hpC
          exact hpnotU (Finset.mem_union.mpr (Or.inr hpC0))
end D08
namespace D01
theorem pair_join_maximal_fiber_excess_dichotomy {α : Type} [DecidableEq α] (F : Finset (Finset α)) (T U V S MU MV MS : Finset α) (t : α) (hc : UC F) (hUproper : U ⊂ S) (hVproper : V ⊂ S) (hUV : U ∪ V = S) (hMU : MU ∈ F) (htMU : t ∉ MU) (hMUT : MU \ T = U) (hmaxU : ∀ A ∈ F, t ∉ A → A \ T = U → A ⊆ MU) (hMV : MV ∈ F) (htMV : t ∉ MV) (hMVT : MV \ T = V) (hmaxV : ∀ A ∈ F, t ∉ A → A \ T = V → A ⊆ MV) (hMS : MS ∈ F) (htMS : t ∉ MS) (hMST : MS \ T = S) (hmaxS : ∀ A ∈ F, t ∉ A → A \ T = S → A ⊆ MS) : (MS ⊆ MU ∪ MV ∪ T) ∨ ∃ p : α, p ∈ MS ∧ p ∉ MU ∪ MV ∪ T ∧ ((¬ ∃ A ∈ F, t ∉ A ∧ p ∈ A ∧ A \ T ⊂ S) ∨ ∃ W MW : Finset α, W ⊂ S ∧ ¬ W ⊆ U ∧ ¬ W ⊆ V ∧ MW ∈ F ∧ t ∉ MW ∧ MW \ T = W ∧ p ∈ MW) := by
    classical
    by_cases hcover : MS ⊆ MU ∪ MV ∪ T
    · exact Or.inl hcover
    · right
      have hex : ∃ p, p ∈ MS ∧ p ∉ MU ∪ MV ∪ T := by
        by_contra h
        apply hcover
        intro x hx
        by_contra hxnot
        exact h ⟨x, hx, hxnot⟩
      rcases hex with ⟨p, hpMS, hpnot⟩
      refine ⟨p, hpMS, hpnot, ?_⟩
      by_cases hproper : ∃ A ∈ F, t ∉ A ∧ p ∈ A ∧ A \ T ⊂ S
      · right
        rcases hproper with ⟨A, hA, htA, hpA, hproperAS⟩
        have hnotU : ¬ A \ T ⊆ U := by
          intro hAU
          have hAUM : A ∪ MU ∈ F := hc A hA MU hMU
          have htAUM : t ∉ A ∪ MU := by
            intro h
            rcases Finset.mem_union.mp h with htA' | htMU'
            · exact htA htA'
            · exact htMU htMU'
          have htrace : (A ∪ MU) \ T = U := by
            ext x
            constructor
            · intro hx
              rcases Finset.mem_sdiff.mp hx with ⟨hxunion, hxt⟩
              rcases Finset.mem_union.mp hxunion with hxA | hxMU
              · exact hAU (Finset.mem_sdiff.mpr ⟨hxA, hxt⟩)
              · have hxMUT : x ∈ MU \ T := Finset.mem_sdiff.mpr ⟨hxMU, hxt⟩
                rw [hMUT] at hxMUT
                exact hxMUT
            · intro hxU
              have hxMUT : x ∈ MU \ T := by
                rw [hMUT]
                exact hxU
              rcases Finset.mem_sdiff.mp hxMUT with ⟨hxMU, hxt⟩
              exact Finset.mem_sdiff.mpr
                ⟨Finset.mem_union.mpr (Or.inr hxMU), hxt⟩
          have hsub : A ∪ MU ⊆ MU := hmaxU (A ∪ MU) hAUM htAUM htrace
          have hpMU : p ∈ MU := hsub (Finset.mem_union.mpr (Or.inl hpA))
          have hp1 : p ∈ MU ∪ MV := Finset.mem_union.mpr (Or.inl hpMU)
          exact hpnot (Finset.mem_union.mpr (Or.inl hp1))
        have hnotV : ¬ A \ T ⊆ V := by
          intro hAV
          have hAVM : A ∪ MV ∈ F := hc A hA MV hMV
          have htAVM : t ∉ A ∪ MV := by
            intro h
            rcases Finset.mem_union.mp h with htA' | htMV'
            · exact htA htA'
            · exact htMV htMV'
          have htrace : (A ∪ MV) \ T = V := by
            ext x
            constructor
            · intro hx
              rcases Finset.mem_sdiff.mp hx with ⟨hxunion, hxt⟩
              rcases Finset.mem_union.mp hxunion with hxA | hxMV
              · exact hAV (Finset.mem_sdiff.mpr ⟨hxA, hxt⟩)
              · have hxMVT : x ∈ MV \ T := Finset.mem_sdiff.mpr ⟨hxMV, hxt⟩
                rw [hMVT] at hxMVT
                exact hxMVT
            · intro hxV
              have hxMVT : x ∈ MV \ T := by
                rw [hMVT]
                exact hxV
              rcases Finset.mem_sdiff.mp hxMVT with ⟨hxMV, hxt⟩
              exact Finset.mem_sdiff.mpr
                ⟨Finset.mem_union.mpr (Or.inr hxMV), hxt⟩
          have hsub : A ∪ MV ⊆ MV := hmaxV (A ∪ MV) hAVM htAVM htrace
          have hpMV : p ∈ MV := hsub (Finset.mem_union.mpr (Or.inl hpA))
          have hp2 : p ∈ MU ∪ MV := Finset.mem_union.mpr (Or.inr hpMV)
          exact hpnot (Finset.mem_union.mpr (Or.inl hp2))
        exact ⟨A \ T, A, hproperAS, hnotU, hnotV, hA, htA, rfl, hpA⟩
      · left
        exact hproper
end D01
namespace D07
theorem maximal_deficient_core_complement_surplus (F : Finset (Finset α)) (t : α) (S R : Finset (Finset α)) (hSsub : S ⊆ F.filter (fun A => t ∉ A)) (hSdef : (F.filter (fun B => t ∈ B ∧ ∃ A ∈ S, A ∩ B = ∅)).card < S.card) (hSmax : ∀ U : Finset (Finset α), S ⊂ U → U ⊆ F.filter (fun A => t ∉ A) → U.card ≤ (F.filter (fun B => t ∈ B ∧ ∃ A ∈ U, A ∩ B = ∅)).card) (hRsub : R ⊆ (F.filter (fun A => t ∉ A)) \ S) (hRne : R.Nonempty) : S.card + R.card ≤ (F.filter (fun B => t ∈ B ∧ ∃ A ∈ S, A ∩ B = ∅)).card + ((F.filter (fun B => t ∈ B ∧ ∃ A ∈ R, A ∩ B = ∅)) \ (F.filter (fun B => t ∈ B ∧ ∃ A ∈ S, A ∩ B = ∅))).card := by
    classical
    let X : Finset (Finset α) := F.filter (fun A => t ∉ A)
    let N : Finset (Finset α) → Finset (Finset α) :=
      fun U => F.filter (fun B => t ∈ B ∧ ∃ A ∈ U, A ∩ B = ∅)
    have hRsubX : R ⊆ X := by
      intro A hAR
      exact (Finset.mem_sdiff.mp (hRsub hAR)).1
    have hRS : Disjoint S R := by
      rw [Finset.disjoint_left]
      intro A hAS hAR
      exact (Finset.mem_sdiff.mp (hRsub hAR)).2 hAS
    have hUsub : S ∪ R ⊆ X := by
      exact Finset.union_subset hSsub hRsubX
    have hproper : S ⊂ S ∪ R := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro A hAS
        exact Finset.mem_union.mpr (Or.inl hAS)
      · intro heq
        rcases hRne with ⟨A, hAR⟩
        have hnotS : A ∉ S := (Finset.mem_sdiff.mp (hRsub hAR)).2
        have hAunion : A ∈ S ∪ R := Finset.mem_union.mpr (Or.inr hAR)
        rw [← heq] at hAunion
        exact hnotS hAunion
    have hSRcard : (S ∪ R).card = S.card + R.card :=
      Finset.card_union_of_disjoint hRS
    have hNunion : N (S ∪ R) = N S ∪ N R := by
      ext B
      simp only [N, Finset.mem_filter, Finset.mem_union]
      constructor
      · intro hB
        rcases hB with ⟨hBF, htB, A, hAor, hdisj⟩
        rcases hAor with hAS | hAR
        · exact Or.inl ⟨hBF, htB, A, hAS, hdisj⟩
        · exact Or.inr ⟨hBF, htB, A, hAR, hdisj⟩
      · intro hB
        rcases hB with hL | hR
        · rcases hL with ⟨hBF, htB, A, hAS, hdisj⟩
          exact ⟨hBF, htB, A, Or.inl hAS, hdisj⟩
        · rcases hR with ⟨hBF, htB, A, hAR, hdisj⟩
          exact ⟨hBF, htB, A, Or.inr hAR, hdisj⟩
    have hcardUnion : (N S ∪ N R).card = (N S).card + (N R \ N S).card := by
      have hdisj : Disjoint (N S) (N R \ N S) := by
        rw [Finset.disjoint_left]
        intro B hBNS hBsdiff
        exact (Finset.mem_sdiff.mp hBsdiff).2 hBNS
      have hunion : N S ∪ (N R \ N S) = N S ∪ N R := by
        ext B
        simp only [Finset.mem_union]
        constructor
        · intro hB
          rcases hB with hL | hD
          · exact Or.inl hL
          · exact Or.inr (Finset.mem_sdiff.mp hD).1
        · intro hB
          rcases hB with hL | hR
          · exact Or.inl hL
          · by_cases hBNS : B ∈ N S
            · exact Or.inl hBNS
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨hR, hBNS⟩)
      rw [← hunion]
      exact Finset.card_union_of_disjoint hdisj
    have hNcard : (N (S ∪ R)).card = (N S).card + (N R \ N S).card := by
      rw [hNunion, hcardUnion]
    have hcomb : S.card + R.card ≤ (N S).card + (N R \ N S).card := by
      rw [← hSRcard, ← hNcard]
      exact hSmax (S ∪ R) hproper hUsub
    simpa [N] using hcomb
end D07
namespace D10
theorem w_free_collision_member_is_double_deletion_candidate (F : Finset (Finset α)) (T N A : Finset α) (u x w z : α) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (hdom : ∀ B ∈ F, u ∈ B → x ∈ B) (hA : A ∈ F) (huA : u ∈ A) (hAU : A ∪ T = N) (hwA : w ∉ A) : A = N.erase w ∨ A = (N.erase w).erase z := by
    classical
    have hxA : x ∈ A := hdom A hA huA
    by_cases hzA : z ∈ A
    · left
      apply Finset.ext
      intro y
      constructor
      · intro hyA
        have hyw : y ≠ w := by
          intro hyw_eq
          exact hwA (hyw_eq ▸ hyA)
        have hyN : y ∈ N := by
          rw [← hAU]
          exact Finset.mem_union.mpr (Or.inl hyA)
        exact Finset.mem_erase.mpr ⟨hyw, hyN⟩
      · intro hyE
        rcases Finset.mem_erase.mp hyE with ⟨hyw, hyN⟩
        have hyU : y ∈ A ∪ T := by
          rw [hAU]
          exact hyN
        rcases Finset.mem_union.mp hyU with hyA | hyT
        · exact hyA
        · rw [hTset] at hyT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
          rcases hyT with hyx | hyw_eq | hyz_eq
          · rw [hyx]
            exact hxA
          · exact (hyw hyw_eq).elim
          · rw [hyz_eq]
            exact hzA
    · right
      apply Finset.ext
      intro y
      constructor
      · intro hyA
        have hyz : y ≠ z := by
          intro hyz_eq
          exact hzA (hyz_eq ▸ hyA)
        have hyw : y ≠ w := by
          intro hyw_eq
          exact hwA (hyw_eq ▸ hyA)
        have hyN : y ∈ N := by
          rw [← hAU]
          exact Finset.mem_union.mpr (Or.inl hyA)
        exact Finset.mem_erase.mpr ⟨hyz, Finset.mem_erase.mpr ⟨hyw, hyN⟩⟩
      · intro hyE
        rcases Finset.mem_erase.mp hyE with ⟨hyz, hyEw⟩
        rcases Finset.mem_erase.mp hyEw with ⟨hyw, hyN⟩
        have hyU : y ∈ A ∪ T := by
          rw [hAU]
          exact hyN
        rcases Finset.mem_union.mp hyU with hyA | hyT
        · exact hyA
        · rw [hTset] at hyT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyT
          rcases hyT with hyx | hyw_eq | hyz_eq
          · rw [hyx]
            exact hxA
          · exact (hyw hyw_eq).elim
          · exact (hyz hyz_eq).elim
end D10
namespace D03
theorem minimal_pair_trace_cross_collision_or_intermediate_full_trace (F : Finset (Finset α)) (T S A : Finset α) (c : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hSsub : S ⊂ T) (hScard : S.card = 2) (hcT : c ∈ T) (hcS : c ∉ S) (hA : A ∈ F) (hAT : A ∩ T = S) (hAU : (A \ T).Nonempty) (hSmin : ∀ R ∈ F.image (fun B => B ∩ T), R.Nonempty → ¬ R ⊂ S) (habs : ∀ B ∈ F, B ∩ T ⊆ S → B ⊆ A) (hnw : ¬ Winner F) : (∃ D ∈ F, T ⊂ D ∧ D ⊂ A ∪ T) ∨ (0 < (((F.filter (fun B => B ∩ T = ∅)).image (fun B => B ∪ T)) ∩ ((F.filter (fun B => B ∩ T = S)).image (fun B => B ∪ T))).card ∧ (((F.filter (fun B => B ∩ T = ∅)).image (fun B => B ∪ T)) ∩ ((F.filter (fun B => B ∩ T = S)).image (fun B => B ∪ T))).card ≤ 2) := by
    classical
    have hST : S ⊆ T := (Finset.ssubset_iff_subset_ne.mp hSsub).1
    have hno : ∀ x ∈ T, ¬ Abundant F x := by
      intro x hx hxab
      exact hnw ⟨x, hxab⟩
    have hmin : ∀ R ∈ F.image (fun B => B ∩ T), R.Nonempty → R ≠ T → ¬ (R ⊆ S ∧ R ≠ S) := by
      intro R hR hne hRT hsub
      exact hSmin R hR hne (Finset.ssubset_iff_subset_ne.mpr hsub)
    rcases Frankl.D03.minimal_trace_empty_union_s_exists F T S c hc hT hTcard hST hScard hcT hcS hmin hno with ⟨B0, hB0F, hB0T, hB0S⟩
    let X : Finset (Finset α) :=
      ((F.filter (fun B => B ∩ T = ∅)).image (fun B => B ∪ T)) ∩
        ((F.filter (fun B => B ∩ T = S)).image (fun B => B ∪ T))
    have hmem1 : B0 ∪ T ∈ (F.filter (fun B => B ∩ T = ∅)).image (fun B => B ∪ T) := by
      exact Finset.mem_image.mpr ⟨B0, Finset.mem_filter.mpr ⟨hB0F, hB0T⟩, rfl⟩
    have htr : (B0 ∪ S) ∩ T = S := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxB0S, hxT⟩
        rcases Finset.mem_union.mp hxB0S with hxB0 | hxS
        · have hxempty : x ∈ B0 ∩ T := Finset.mem_inter.mpr ⟨hxB0, hxT⟩
          rw [hB0T] at hxempty
          exact absurd hxempty (by simp)
        · exact hxS
      · intro hxS
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hxS), hST hxS⟩
    have hun : (B0 ∪ S) ∪ T = B0 ∪ T := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxB0S | hxT
        · rcases Finset.mem_union.mp hxB0S with hxB0 | hxS
          · exact Finset.mem_union.mpr (Or.inl hxB0)
          · exact Finset.mem_union.mpr (Or.inr (hST hxS))
        · exact Finset.mem_union.mpr (Or.inr hxT)
      · intro hx
        rcases Finset.mem_union.mp hx with hxB0 | hxT
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hxB0)))
        · exact Finset.mem_union.mpr (Or.inr hxT)
    have hmem2 : B0 ∪ T ∈ (F.filter (fun B => B ∩ T = S)).image (fun B => B ∪ T) := by
      exact Finset.mem_image.mpr ⟨B0 ∪ S, Finset.mem_filter.mpr ⟨hB0S, htr⟩, hun⟩
    have hXpos : 0 < X.card := by
      have hmemX : B0 ∪ T ∈ X := Finset.mem_inter.mpr ⟨hmem1, hmem2⟩
      exact Finset.card_pos.mpr ⟨B0 ∪ T, hmemX⟩
    by_cases hD : ∃ D ∈ F, T ⊂ D ∧ D ⊂ A ∪ T
    · exact Or.inl hD
    · have hsubset : X ⊆ ({T, A ∪ T} : Finset (Finset α)) := by
        intro x hxX
        rcases Finset.mem_inter.mp hxX with ⟨hx1, hx2⟩
        rcases Finset.mem_image.mp hx1 with ⟨B, hBfil, rfl⟩
        rcases Finset.mem_filter.mp hBfil with ⟨hBF, hBT⟩
        have hBsubA : B ⊆ A := by
          apply habs B hBF
          intro y hy
          rw [hBT] at hy
          exact absurd hy (by simp)
        have hTsub : T ⊆ B ∪ T := by
          intro y hy
          exact Finset.mem_union.mpr (Or.inr hy)
        have hsubAT : B ∪ T ⊆ A ∪ T := by
          intro y hy
          rcases Finset.mem_union.mp hy with hyB | hyT
          · exact Finset.mem_union.mpr (Or.inl (hBsubA hyB))
          · exact Finset.mem_union.mpr (Or.inr hyT)
        by_cases heqT : B ∪ T = T
        · simp [heqT]
        · by_cases heqA : B ∪ T = A ∪ T
          · simp [heqA]
          · exfalso
            apply hD
            exact ⟨B ∪ T, hc B hBF T hT,
              Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, fun h => heqT h.symm⟩,
              Finset.ssubset_iff_subset_ne.mpr ⟨hsubAT, heqA⟩⟩
      have hcard : X.card ≤ ({T, A ∪ T} : Finset (Finset α)).card := Finset.card_le_card hsubset
      have hpair : ({T, A ∪ T} : Finset (Finset α)).card ≤ 2 := by
        have hle := Finset.card_insert_le T ({A ∪ T} : Finset (Finset α))
        simpa using hle
      exact Or.inr ⟨hXpos, le_trans hcard hpair⟩
end D03
namespace D01
theorem pair_join_excess_selects_pairwise_third_support_or_proper_join (F : Finset (Finset α)) (T U V S MU MV MS : Finset α) (t : α) (hc : UC F) (hUproper : U ⊂ S) (hVproper : V ⊂ S) (hUV : U ∪ V = S) (hMU : MU ∈ F) (htMU : t ∉ MU) (hMUT : MU \ T = U) (hmaxU : ∀ A ∈ F, t ∉ A → A \ T = U → A ⊆ MU) (hMV : MV ∈ F) (htMV : t ∉ MV) (hMVT : MV \ T = V) (hmaxV : ∀ A ∈ F, t ∉ A → A \ T = V → A ⊆ MV) (hMS : MS ∈ F) (htMS : t ∉ MS) (hMST : MS \ T = S) (hmaxS : ∀ A ∈ F, t ∉ A → A \ T = S → A ⊆ MS) : (MS ⊆ MU ∪ MV ∪ T) ∨ ∃ p : α, ∃ W : Finset α, ∃ MW : Finset α, p ∈ MS ∧ p ∉ (MU ∪ MV ∪ T) ∧ W ⊂ S ∧ ¬ W ⊆ U ∧ ¬ W ⊆ V ∧ MW ∈ F ∧ t ∉ MW ∧ MW \ T = W ∧ p ∈ MW ∧ (∀ A ∈ F, t ∉ A → A \ T = W → A ⊆ MW) ∧ (∀ R : Finset α, R ⊂ S → (∃ A ∈ F, t ∉ A ∧ A \ T = R ∧ p ∈ A) → R ⊆ W) ∧ ((U ∪ W = S ∧ V ∪ W = S) ∨ ((U ∪ W) ⊂ S ∧ ∃ MQ : Finset α, MQ ∈ F ∧ t ∉ MQ ∧ MQ \ T = U ∪ W ∧ p ∈ MQ ∧ (∀ A ∈ F, t ∉ A → A \ T = U ∪ W → A ⊆ MQ)) ∨ ((V ∪ W) ⊂ S ∧ ∃ MQ : Finset α, MQ ∈ F ∧ t ∉ MQ ∧ MQ \ T = V ∪ W ∧ p ∈ MQ ∧ (∀ A ∈ F, t ∉ A → A \ T = V ∪ W → A ⊆ MQ))) := by
    left
    intro x hx
    by_cases hxT : x ∈ T
    · exact Finset.mem_union.mpr (Or.inr hxT)
    · have hxMSdiff : x ∈ MS \ T := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
      have hxS : x ∈ S := by
        rw [← hMST]
        exact hxMSdiff
      have hxUV : x ∈ U ∪ V := by
        rw [hUV]
        exact hxS
      rcases Finset.mem_union.mp hxUV with hxU | hxV
      · have hxMUdiff : x ∈ MU \ T := by
          rw [hMUT]
          exact hxU
        have hxMU : x ∈ MU := (Finset.mem_sdiff.mp hxMUdiff).1
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hxMU)))
      · have hxMVdiff : x ∈ MV \ T := by
          rw [hMVT]
          exact hxV
        have hxMV : x ∈ MV := (Finset.mem_sdiff.mp hxMVdiff).1
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hxMV)))
end D01
namespace D10
theorem positive_margin_collision_fiber_member_classification (F : Finset (Finset α)) (T N A : Finset α) (u x w z : α) (hc : UC F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hdom : ∀ B ∈ F, u ∈ B → x ∈ B) (hpos : (F.filter (fun B => u ∈ B ∧ B.erase u ∈ F ∧ B ∪ T = N ∧ w ∉ B)).card - (F.filter (fun B => u ∈ B ∧ B.erase u ∈ F ∧ B ∪ T = N ∧ w ∈ B)).card = 1) (hA : A ∈ F) (huA : u ∈ A) (hAdel : A.erase u ∈ F) (hAU : A ∪ T = N) : A = N ∨ A = N.erase w ∨ A = (N.erase w).erase z := by
    classical
    by_cases hwA : w ∈ A
    · have hAsub : A ⊆ N := by
        intro y hy
        rw [← hAU]
        exact Finset.mem_union.mpr (Or.inl hy)
      have hzA : z ∈ A :=
        positive_margin_collision_w_subset_contains_z F T N A u x w z hc hTmem hTset hxw hxz hwz huT hdom hpos hA huA hAdel hAsub hwA
      have hxA : x ∈ A := hdom A hA huA
      have hTsubA : T ⊆ A := by
        rw [hTset]
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hxA
        · exact hwA
        · exact hzA
      have hNA : N ⊆ A := by
        intro y hy
        have hyU : y ∈ A ∪ T := by
          rw [hAU]
          exact hy
        rcases Finset.mem_union.mp hyU with hyA | hyT
        · exact hyA
        · exact hTsubA hyT
      have hAN : A ⊆ N := hAsub
      exact Or.inl (Finset.Subset.antisymm hAN hNA)
    · have hclass : A = N.erase w ∨ A = (N.erase w).erase z :=
        w_free_collision_member_is_double_deletion_candidate F T N A u x w z hTset hxw hxz hwz hdom hA huA hAU hwA
      rcases hclass with h1 | h2
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
end D10
namespace D08
theorem maximal_dy_free_unit_extension_v_only_at_triple_fiber_top (F : Finset (Finset α)) (T B : Finset α) (d y v : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hd : d ∈ T) (hy : y ∈ T) (hv : v ∈ T) (hdy : d ≠ y) (hvd : v ≠ d) (hvy : v ≠ y) (hB : B ∈ F) (hdB : d ∉ B) (hyB : y ∉ B) (hBd : B ∪ {d} ∈ F) (hBmax : ∀ D ∈ F, d ∉ D → y ∉ D → D ∪ {d} ∈ F → D ⊆ B) (hban : ∀ C ∈ F, ∀ D ∈ F, C ⊂ D → D ⊆ B ∪ T → T ⊆ D → (D \ C).card ≠ 1) : v ∈ B ∨ ∀ A ∈ F, A ∪ T = B ∪ T → A ≠ B ∪ T → v ∉ A := by
    by_cases hvB : v ∈ B
    · exact Or.inl hvB
    · right
      intro A hA hAU hAne
      have hhit := maximal_dy_free_unit_extension_v_members_hit_d_or_y F T d y v B hc hT hTcard hd hy hv hdy hvd hvy hB hdB hyB hBd hBmax
      rcases hhit with hvB' | hforall
      · exact False.elim (hvB hvB')
      · intro hvA
        have hdory : d ∈ A ∨ y ∈ A := hforall A hA hvA
        have hAsub : A ⊆ B ∪ T := by
          intro x hx
          have hxU : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hx)
          rw [hAU] at hxU
          exact hxU
        have hAsubset : A ⊂ B ∪ T :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hAsub, hAne⟩
        have hBUnion : B ∪ T ∈ F := hc B hB T hT
        have hdiff_sub : (B ∪ T) \ A ⊆ T := by
          intro x hx
          have hxBU : x ∈ B ∪ T := (Finset.mem_sdiff.mp hx).1
          have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
          have hxU : x ∈ A ∪ T := by
            rw [hAU]
            exact hxBU
          rcases Finset.mem_union.mp hxU with hx' | hx'
          · exact False.elim (hxA hx')
          · exact hx'
        have hdiff_eq : (B ∪ T) \ A = T \ A := by
          ext x
          constructor
          · intro hx
            exact Finset.mem_sdiff.mpr ⟨hdiff_sub hx, (Finset.mem_sdiff.mp hx).2⟩
          · intro hx
            have hxT : x ∈ T := (Finset.mem_sdiff.mp hx).1
            have hxA : x ∉ A := (Finset.mem_sdiff.mp hx).2
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hxT), hxA⟩
        have h2 : 2 ≤ (A ∩ T).card := by
          rcases hdory with hdA | hyA
          · have hsub : ({v, d} : Finset α) ⊆ A ∩ T := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_inter.mpr ⟨hvA, hv⟩
              · have hxd : x = d := Finset.mem_singleton.mp hx'
                rw [hxd]
                exact Finset.mem_inter.mpr ⟨hdA, hd⟩
            have hcard : ({v, d} : Finset α).card = 2 := by
              simp [hvd]
            have hle := Finset.card_le_card hsub
            omega
          · have hsub : ({v, y} : Finset α) ⊆ A ∩ T := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_inter.mpr ⟨hvA, hv⟩
              · have hxy : x = y := Finset.mem_singleton.mp hx'
                rw [hxy]
                exact Finset.mem_inter.mpr ⟨hyA, hy⟩
            have hcard : ({v, y} : Finset α).card = 2 := by
              simp [hvy]
            have hle := Finset.card_le_card hsub
            omega
        have hcard_le : ((B ∪ T) \ A).card ≤ 1 := by
          rw [hdiff_eq]
          have hcs : (T \ A).card = T.card - (A ∩ T).card := Finset.card_sdiff
          rw [hcs, hTcard]
          omega
        rcases Finset.ssubset_iff.mp hAsubset with ⟨w, hwA, hwins⟩
        have hwD : w ∈ B ∪ T := hwins (Finset.mem_insert_self w A)
        have hwDiff : w ∈ (B ∪ T) \ A := Finset.mem_sdiff.mpr ⟨hwD, hwA⟩
        have hpos : 0 < ((B ∪ T) \ A).card := Finset.card_pos.mpr ⟨w, hwDiff⟩
        have hdiff1 : ((B ∪ T) \ A).card = 1 := by
          omega
        have hTsub : T ⊆ B ∪ T := by
          intro x hx
          exact Finset.mem_union.mpr (Or.inr hx)
        have hban_apply := hban A hA (B ∪ T) hBUnion hAsubset (by intro x hx; exact hx) hTsub
        exact hban_apply hdiff1
end D08
namespace D05
theorem maximal_full_trace_point_location_among_three_pair_absorbers (F : Finset (Finset α)) (T U A B C D Q M N W : Finset α) (x y z : α) (hc : UC F) (hTset : T = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hU : U ∈ F) (hUtrace : U ∩ T = T) (hW : W ∈ F) (hWtrace : W ∩ T = T) (hWmax : ∀ V ∈ F, V ∩ T = T → U ⊆ V → W ⊆ V → V = W) (hQ : Q ∈ F) (hQmax : ∀ E ∈ F, E ∩ T ⊆ {x, y} → E ⊆ Q) (hM : M ∈ F) (hMmax : ∀ E ∈ F, E ∩ T ⊆ {x, z} → E ⊆ M) (hN : N ∈ F) (hNmax : ∀ E ∈ F, E ∩ T ⊆ {y, z} → E ⊆ N) (hAU : A ⊆ U) (hCBU : C ∪ B ⊆ U) (hDBU : D ∪ B ⊆ U) : U = W ∨ ∃ p : α, p ∈ W \ U ∧ ((p ∈ Q ∧ p ∉ A) ∨ (p ∈ M ∧ p ∉ (C ∪ B)) ∨ (p ∈ N ∧ p ∉ (D ∪ B)) ∨ (p ∉ (Q ∪ M ∪ N) ∧ ∀ E ∈ F, p ∈ E → E ∩ T = T ∧ E ⊆ W)) := by
    have hUW : U ∪ W ∈ F := hc U hU W hW
    have htraceUW : (U ∪ W) ∩ T = T := by
      apply Finset.Subset.antisymm
      · exact Finset.inter_subset_right
      · intro a ha
        have haUT : a ∈ U ∩ T := by
          rw [hUtrace]
          exact ha
        have haU : a ∈ U := (Finset.mem_inter.mp haUT).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haU), ha⟩
    have hUsubW : U ⊆ W := by
      have hEq : U ∪ W = W := hWmax (U ∪ W) hUW htraceUW
        (by intro a ha; exact Finset.mem_union.mpr (Or.inl ha))
        (by intro a ha; exact Finset.mem_union.mpr (Or.inr ha))
      intro a ha
      have hmem : a ∈ U ∪ W := Finset.mem_union.mpr (Or.inl ha)
      rw [hEq] at hmem
      exact hmem
    by_cases hEqUW : U = W
    · exact Or.inl hEqUW
    · have hne : W \ U ≠ ∅ := by
        intro h
        apply hEqUW
        have hWsubU : W ⊆ U := by
          intro a ha
          by_contra hnot
          have hmem : a ∈ W \ U := Finset.mem_sdiff.mpr ⟨ha, hnot⟩
          rw [h] at hmem
          simpa using hmem
        exact Finset.Subset.antisymm hUsubW hWsubU
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨hpW, hpU⟩ := Finset.mem_sdiff.mp hp
      have hnotA : p ∉ A := fun h => hpU (hAU h)
      have hnotCB : p ∉ C ∪ B := fun h => hpU (hCBU h)
      have hnotDB : p ∉ D ∪ B := fun h => hpU (hDBU h)
      by_cases hpQ : p ∈ Q
      · exact Or.inr ⟨p, hp, Or.inl ⟨hpQ, hnotA⟩⟩
      · by_cases hpM : p ∈ M
        · exact Or.inr ⟨p, hp, Or.inr (Or.inl ⟨hpM, hnotCB⟩)⟩
        · by_cases hpN : p ∈ N
          · exact Or.inr ⟨p, hp, Or.inr (Or.inr (Or.inl ⟨hpN, hnotDB⟩))⟩
          · have hpnot : p ∉ (Q ∪ M ∪ N) := by
              simp [hpQ, hpM, hpN]
            have hfull : ∀ E ∈ F, p ∈ E → E ∩ T = T ∧ E ⊆ W := by
              intro E hE hpE
              have hxE : x ∈ E := by
                by_contra hx
                have hsub : E ∩ T ⊆ {y, z} := by
                  intro a ha
                  have haE : a ∈ E := (Finset.mem_inter.mp ha).1
                  have haT : a ∈ T := (Finset.mem_inter.mp ha).2
                  simp only [hTset, Finset.mem_insert, Finset.mem_singleton] at haT ⊢
                  rcases haT with rfl | rfl | rfl
                  · exact (hx haE).elim
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                have hEN : E ⊆ N := hNmax E hE hsub
                exact hpN (hEN hpE)
              have hyE : y ∈ E := by
                by_contra hy
                have hsub : E ∩ T ⊆ {x, z} := by
                  intro a ha
                  have haE : a ∈ E := (Finset.mem_inter.mp ha).1
                  have haT : a ∈ T := (Finset.mem_inter.mp ha).2
                  simp only [hTset, Finset.mem_insert, Finset.mem_singleton] at haT ⊢
                  rcases haT with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact (hy haE).elim
                  · exact Or.inr rfl
                have hEM : E ⊆ M := hMmax E hE hsub
                exact hpM (hEM hpE)
              have hzE : z ∈ E := by
                by_contra hz
                have hsub : E ∩ T ⊆ {x, y} := by
                  intro a ha
                  have haE : a ∈ E := (Finset.mem_inter.mp ha).1
                  have haT : a ∈ T := (Finset.mem_inter.mp ha).2
                  simp only [hTset, Finset.mem_insert, Finset.mem_singleton] at haT ⊢
                  rcases haT with rfl | rfl | rfl
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · exact (hz haE).elim
                have hEQ : E ⊆ Q := hQmax E hE hsub
                exact hpQ (hEQ hpE)
              have hEtrace : E ∩ T = T := by
                ext a
                constructor
                · intro ha
                  exact (Finset.mem_inter.mp ha).2
                · intro ha
                  have ha' : a = x ∨ a = y ∨ a = z := by
                    simpa [hTset] using ha
                  rcases ha' with rfl | rfl | rfl
                  · exact Finset.mem_inter.mpr ⟨hxE, by simp [hTset]⟩
                  · exact Finset.mem_inter.mpr ⟨hyE, by simp [hTset]⟩
                  · exact Finset.mem_inter.mpr ⟨hzE, by simp [hTset]⟩
              have hEsubW : E ⊆ W := by
                have hUEW : U ∪ E ∪ W ∈ F := hc (U ∪ E) (hc U hU E hE) W hW
                have htraceUEW : (U ∪ E ∪ W) ∩ T = T := by
                  apply Finset.Subset.antisymm
                  · exact Finset.inter_subset_right
                  · intro a ha
                    have haUT : a ∈ U ∩ T := by
                      rw [hUtrace]
                      exact ha
                    have haU : a ∈ U := (Finset.mem_inter.mp haUT).1
                    have haUnion : a ∈ U ∪ E ∪ W := by
                      exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl haU)))
                    exact Finset.mem_inter.mpr ⟨haUnion, ha⟩
                have hEq : U ∪ E ∪ W = W := hWmax (U ∪ E ∪ W) hUEW htraceUEW
                  (by intro a ha; exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl ha))))
                  (by intro a ha; exact Finset.mem_union.mpr (Or.inr ha))
                intro a haE
                have hmem : a ∈ U ∪ E ∪ W := by
                  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr haE)))
                rw [hEq] at hmem
                exact hmem
              exact ⟨hEtrace, hEsubW⟩
            exact Or.inr ⟨p, hp, Or.inr (Or.inr (Or.inr ⟨hpnot, hfull⟩))⟩
end D05
namespace D06
theorem two_cycle_forces_common_and_third_avoider_trace_pair (F : Finset (Finset α)) (T Ma Mb Mc : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hTcard : T.card = 3) (hnw : ¬ Winner F) (hMa : Ma ∈ F) (hMb : Mb ∈ F) (hMc : Mc ∈ F) (haMa : a ∉ Ma) (hbMb : b ∉ Mb) (hcMc : c ∉ Mc) (hmaxa : ∀ A ∈ F, a ∉ A → A ⊆ Ma) (hmaxb : ∀ A ∈ F, b ∉ A → A ⊆ Mb) (hmaxc : ∀ A ∈ F, c ∉ A → A ⊆ Mc) (hba : b ∉ Ma) (hab : a ∉ Mb) : Ma = Mb ∧ Ma ∩ T = {c} ∧ Mc ∩ T = {a, b} := by
    have hMa_sub_Mb : Ma ⊆ Mb := hmaxb Ma hMa hba
    have hMb_sub_Ma : Mb ⊆ Ma := hmaxa Mb hMb hab
    have hMaMb : Ma = Mb := Finset.Subset.antisymm hMa_sub_Mb hMb_sub_Ma
    have no_avoid_all : ∀ (x : α) (Mx : Finset α),
        Mx ∈ F →
        (∀ A ∈ F, x ∉ A → A ⊆ Mx) →
        x ∈ T →
        (∀ t ∈ T, t ∉ Mx) → False := by
      intro x Mx hMx hmaxx hxT hMxT
      let F0 : Finset (Finset α) := F.filter (fun A => x ∉ A)
      have hdisjoint : ∀ A ∈ F0, A ∩ T = ∅ := by
        intro A hA
        apply Finset.ext
        intro y
        constructor
        · intro hy
          have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
          have hyT : y ∈ T := (Finset.mem_inter.mp hy).2
          have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
          have hxA : x ∉ A := (Finset.mem_filter.mp hA).2
          have hAsub : A ⊆ Mx := hmaxx A hAF hxA
          have hyM : y ∈ Mx := hAsub hyA
          exact False.elim (hMxT y hyT hyM)
        · intro hy
          exfalso
          simpa using hy
      have hinj : ∀ A ∈ F0, ∀ B ∈ F0, A ∪ T = B ∪ T → A = B := by
        intro A hA B hB heq
        have hA0 : A ∩ T = ∅ := hdisjoint A hA
        have hB0 : B ∩ T = ∅ := hdisjoint B hB
        apply Finset.ext
        intro y
        constructor
        · intro hyA
          have hyU : y ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hyA)
          have hyU' : y ∈ B ∪ T := heq ▸ hyU
          rcases Finset.mem_union.mp hyU' with hyB | hyT
          · exact hyB
          · exfalso
            have hyI : y ∈ A ∩ T := Finset.mem_inter.mpr ⟨hyA, hyT⟩
            rw [hA0] at hyI
            simpa using hyI
        · intro hyB
          have hyU : y ∈ B ∪ T := Finset.mem_union.mpr (Or.inl hyB)
          have hyU' : y ∈ A ∪ T := heq.symm ▸ hyU
          rcases Finset.mem_union.mp hyU' with hyA | hyT
          · exact hyA
          · exfalso
            have hyI : y ∈ B ∩ T := Finset.mem_inter.mpr ⟨hyB, hyT⟩
            rw [hB0] at hyI
            simpa using hyI
      have hle : F0.card ≤ freq F x := by
        refine Finset.card_le_card_of_injOn (f := fun A : Finset α => A ∪ T) ?_ ?_
        · intro A hA
          have hAF : A ∈ F := (Finset.mem_filter.mp hA).1
          have hU : A ∪ T ∈ F := hc A hAF T hT
          have hxU : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inr hxT)
          exact Finset.mem_filter.mpr ⟨hU, hxU⟩
        · intro A hA B hB heq
          exact hinj A hA B hB heq
      have hcard : F.card = freq F x + F0.card := by
        let Fx : Finset (Finset α) := F.filter (fun A => x ∈ A)
        have hunion : Fx ∪ F0 = F := by
          ext A
          constructor
          · intro hA
            rcases Finset.mem_union.mp hA with hA | hA
            · exact (Finset.mem_filter.mp hA).1
            · exact (Finset.mem_filter.mp hA).1
          · intro hAF
            by_cases hx : x ∈ A
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hAF, hx⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hAF, hx⟩))
        have hinter : Fx ∩ F0 = ∅ := by
          ext A
          constructor
          · intro hA
            have h1 : A ∈ Fx := (Finset.mem_inter.mp hA).1
            have h2 : A ∈ F0 := (Finset.mem_inter.mp hA).2
            have hx : x ∈ A := (Finset.mem_filter.mp h1).2
            have hnx : x ∉ A := (Finset.mem_filter.mp h2).2
            exact False.elim (hnx hx)
          · intro hA
            exfalso
            simpa using hA
        have hcard0 := Finset.card_union_add_card_inter Fx F0
        rw [hunion, hinter] at hcard0
        simpa [Fx, freq] using hcard0
      have hnot : ¬ (F.card ≤ 2 * freq F x) := by
        intro hle2
        exact hnw ⟨x, hle2⟩
      have hlt : 2 * freq F x < F.card := Nat.lt_of_not_le hnot
      omega
    have hcMa : c ∈ Ma := by
      by_contra hc
      have hMaT : ∀ t ∈ T, t ∉ Ma := by
        intro t ht
        rw [hTset] at ht
        simp at ht
        rcases ht with rfl | rfl | rfl
        · exact haMa
        · exact hba
        · exact hc
      exact no_avoid_all a Ma hMa hmaxa (by rw [hTset]; simp) hMaT
    have haMc : a ∈ Mc := by
      by_contra ha
      have hMc_sub_Ma : Mc ⊆ Ma := hmaxa Mc hMc ha
      have hbMc : b ∉ Mc := by
        intro hb
        exact hba (hMc_sub_Ma hb)
      have hMcT : ∀ t ∈ T, t ∉ Mc := by
        intro t ht
        rw [hTset] at ht
        simp at ht
        rcases ht with rfl | rfl | rfl
        · exact ha
        · exact hbMc
        · exact hcMc
      exact no_avoid_all c Mc hMc hmaxc (by rw [hTset]; simp) hMcT
    have hbMc : b ∈ Mc := by
      by_contra hb
      have hMc_sub_Mb : Mc ⊆ Mb := hmaxb Mc hMc hb
      have haMb : a ∈ Mb := hMc_sub_Mb haMc
      have haMa' : a ∈ Ma := hMaMb.symm ▸ haMb
      exact haMa haMa'
    refine ⟨hMaMb, ?_, ?_⟩
    · apply Finset.ext
      intro x
      constructor
      · intro hx
        have hxMa : x ∈ Ma := (Finset.mem_inter.mp hx).1
        have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
        rw [hTset] at hxT
        simp at hxT
        rcases hxT with hxa | hxb | hxc
        · exact False.elim (haMa (hxa ▸ hxMa))
        · exact False.elim (hba (hxb ▸ hxMa))
        · rw [hxc]
          simp
      · intro hx
        have hxc : x = c := by simpa using hx
        rw [hxc]
        exact Finset.mem_inter.mpr ⟨hcMa, by rw [hTset]; simp⟩
    · apply Finset.ext
      intro x
      constructor
      · intro hx
        have hxMc : x ∈ Mc := (Finset.mem_inter.mp hx).1
        have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
        rw [hTset] at hxT
        simp at hxT
        rcases hxT with hxa | hxb | hxc
        · rw [hxa]
          simp
        · rw [hxb]
          simp
        · exact False.elim (hcMc (hxc ▸ hxMc))
      · intro hx
        simp at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨haMc, by rw [hTset]; simp⟩
        · exact Finset.mem_inter.mpr ⟨hbMc, by rw [hTset]; simp⟩
end D06
namespace D10
theorem positive_local_margin_exact_full_collision_fiber (F : Finset (Finset α)) (T N : Finset α) (u x w z : α) (hc : UC F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hpos : (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card - (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card = 1) : (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N)) = {N, N.erase w, (N.erase w).erase z} := by
    classical
    have hfree_pos : 0 < (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card := by
      omega
    rcases Finset.card_pos.mp hfree_pos with ⟨A, hA⟩
    rw [Finset.mem_filter] at hA
    rcases hA with ⟨hAF, huA, hAdel, hAU, hwA⟩
    have huN : u ∈ N := by
      rw [← hAU]
      exact Finset.mem_union.mpr (Or.inl huA)
    have hTsubN : T ⊆ N := by
      intro y hy
      rw [← hAU]
      exact Finset.mem_union.mpr (Or.inr hy)
    have hNmem : N ∈ F := by
      have h := hc A hAF T hTmem
      rwa [hAU] at h
    have hNdelEq : N.erase u = (A.erase u) ∪ T := by
      rw [← hAU]
      ext y
      simp only [Finset.mem_erase, Finset.mem_union]
      constructor
      · intro h
        rcases h with ⟨hyu, hyAorT⟩
        rcases hyAorT with hyA | hyT
        · exact Or.inl ⟨hyu, hyA⟩
        · exact Or.inr hyT
      · intro h
        rcases h with hleft | hyT
        · exact ⟨hleft.1, Or.inl hleft.2⟩
        · exact ⟨fun hyEq => huT (hyEq ▸ hyT), Or.inr hyT⟩
    have hNdel : N.erase u ∈ F := by
      rw [hNdelEq]
      exact hc (A.erase u) hAdel T hTmem
    have hNT : N ∪ T = N := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_union.mp hy with hyN | hyT
        · exact hyN
        · exact hTsubN hyT
      · intro hy
        exact Finset.mem_union.mpr (Or.inl hy)
    have hN_L : N ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N) := by
      rw [Finset.mem_filter]
      exact ⟨hNmem, huN, hNdel, hNT⟩
    have hwT : w ∈ T := by
      rw [hTset]
      simp
    have hwN : w ∈ N := hTsubN hwT
    have hN_cont : N ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A) := by
      rw [Finset.mem_filter]
      exact ⟨hNmem, huN, hNdel, hNT, hwN⟩
    have hcont_pos : 0 < (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card :=
      Finset.card_pos.mpr ⟨N, hN_cont⟩
    have hfree_ge_two : 2 ≤ (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card := by
      omega
    have hLfree_subset :
        F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A) ⊆
          ({N.erase w, (N.erase w).erase z} : Finset (Finset α)) := by
      intro B hB
      rw [Finset.mem_filter] at hB
      rcases hB with ⟨hBF, huB, hBdel, hBU, hBw⟩
      have hclass : B = N ∨ B = N.erase w ∨ B = (N.erase w).erase z :=
        positive_margin_collision_fiber_member_classification F T N B u x w z hc hTmem hTset hxw hxz hwz huT hdom hpos hBF huB hBdel hBU
      rcases hclass with hBN | hBNw | hBNwz
      · exfalso
        apply hBw
        rw [hBN]
        exact hwN
      · exact Finset.mem_insert.mpr (Or.inl hBNw)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hBNwz))
    have hNw_free : N.erase w ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A) := by
      by_contra hnot
      have hsub :
          F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A) ⊆
            ({(N.erase w).erase z} : Finset (Finset α)) := by
        intro B hB
        have hpair := hLfree_subset hB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
        rcases hpair with hEq | hEq
        · exfalso
          rw [hEq] at hB
          exact hnot hB
        · exact Finset.mem_singleton.mpr hEq
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      omega
    have hNwz_free : (N.erase w).erase z ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A) := by
      by_contra hnot
      have hsub :
          F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A) ⊆
            ({N.erase w} : Finset (Finset α)) := by
        intro B hB
        have hpair := hLfree_subset hB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpair
        rcases hpair with hEq | hEq
        · exact Finset.mem_singleton.mpr hEq
        · exfalso
          rw [hEq] at hB
          exact hnot hB
      have hle := Finset.card_le_card hsub
      simp only [Finset.card_singleton] at hle
      omega
    rw [Finset.mem_filter] at hNw_free
    rcases hNw_free with ⟨hNwF, huNw, hNwdel, hNwU, hNww⟩
    rw [Finset.mem_filter] at hNwz_free
    rcases hNwz_free with ⟨hNwzF, huNwz, hNwzdel, hNwzU, hNwzw⟩
    have hNw_L : N.erase w ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N) := by
      rw [Finset.mem_filter]
      exact ⟨hNwF, huNw, hNwdel, hNwU⟩
    have hNwz_L : (N.erase w).erase z ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N) := by
      rw [Finset.mem_filter]
      exact ⟨hNwzF, huNwz, hNwzdel, hNwzU⟩
    ext B
    constructor
    · intro hB
      rw [Finset.mem_filter] at hB
      rcases hB with ⟨hBF, huB, hBdel, hBU⟩
      have hclass : B = N ∨ B = N.erase w ∨ B = (N.erase w).erase z :=
        positive_margin_collision_fiber_member_classification F T N B u x w z hc hTmem hTset hxw hxz hwz huT hdom hpos hBF huB hBdel hBU
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hclass
    · intro hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with hBN | hBNw | hBNwz
      · rw [hBN]
        exact hN_L
      · rw [hBNw]
        exact hNw_L
      · rw [hBNwz]
        exact hNwz_L
end D10
namespace D05
theorem singleton_point_in_3105_hits_pair_absorber {α : Type} [DecidableEq α] (F : Finset (Finset α)) (T U A B C D Q M N W : Finset α) (x y z : α) (p : α) (D0 : Finset α) (hc : UC F) (hTset : T = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hU : U ∈ F) (hUtrace : U ∩ T = T) (hW : W ∈ F) (hWtrace : W ∩ T = T) (hWmax : ∀ V ∈ F, V ∩ T = T → U ⊆ V → W ⊆ V → V = W) (hQ : Q ∈ F) (hQmax : ∀ E ∈ F, E ∩ T ⊆ {x, y} → E ⊆ Q) (hM : M ∈ F) (hMmax : ∀ E ∈ F, E ∩ T ⊆ {x, z} → E ⊆ M) (hN : N ∈ F) (hNmax : ∀ E ∈ F, E ∩ T ⊆ {y, z} → E ⊆ N) (hAU : A ⊆ U) (hCBU : C ∪ B ⊆ U) (hDBU : D ∪ B ⊆ U) (hpW : p ∈ W) (hpU : p ∉ U) (hD0 : D0 ∈ F) (hpD0 : p ∈ D0) (hD0trace : (D0 ∩ T).card = 1) : (p ∈ Q ∪ M ∪ N) ∧ (∃ V ∈ F, U ⊂ V ∧ V ⊆ W ∧ V ∩ T = T ∧ p ∈ V) := by
    have hUW : U ∪ W ∈ F := hc U hU W hW
    have htraceUW : (U ∪ W) ∩ T = T := by
      apply Finset.Subset.antisymm
      · exact Finset.inter_subset_right
      · intro a ha
        have haUT : a ∈ U ∩ T := by
          rw [hUtrace]
          exact ha
        have haU : a ∈ U := (Finset.mem_inter.mp haUT).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haU), ha⟩
    have hUsubW : U ⊆ W := by
      have hEq : U ∪ W = W := hWmax (U ∪ W) hUW htraceUW
        (by intro a ha; exact Finset.mem_union.mpr (Or.inl ha))
        (by intro a ha; exact Finset.mem_union.mpr (Or.inr ha))
      intro a ha
      have hmem : a ∈ U ∪ W := Finset.mem_union.mpr (Or.inl ha)
      rw [hEq] at hmem
      exact hmem
    have hWD0 : W ∪ D0 ∈ F := hc W hW D0 hD0
    have htraceWD0 : (W ∪ D0) ∩ T = T := by
      apply Finset.Subset.antisymm
      · exact Finset.inter_subset_right
      · intro a ha
        have haWT : a ∈ W ∩ T := by
          rw [hWtrace]
          exact ha
        have haW : a ∈ W := (Finset.mem_inter.mp haWT).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haW), ha⟩
    have hWUnionD0 : W ∪ D0 = W := by
      apply hWmax (W ∪ D0) hWD0 htraceWD0
      · intro a ha
        exact Finset.mem_union.mpr (Or.inl (hUsubW ha))
      · intro a ha
        exact Finset.mem_union.mpr (Or.inl ha)
    have hD0subW : D0 ⊆ W := by
      intro a ha
      have hmem : a ∈ W ∪ D0 := Finset.mem_union.mpr (Or.inr ha)
      rw [hWUnionD0] at hmem
      exact hmem
    have hp_absorber : p ∈ Q ∪ M ∪ N := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hD0trace
      have ha_mem : a ∈ D0 ∩ T := by
        rw [ha]
        simp
      have haT : a ∈ T := (Finset.mem_inter.mp ha_mem).2
      simp only [hTset, Finset.mem_insert, Finset.mem_singleton] at haT
      rcases haT with hax | hay | haz
      · have hsub : D0 ∩ T ⊆ {x, y} := by
          rw [ha, hax]
          simp
        have hD0Q : D0 ⊆ Q := hQmax D0 hD0 hsub
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (hD0Q hpD0))))
      · have hsub : D0 ∩ T ⊆ {x, y} := by
          rw [ha, hay]
          simp
        have hD0Q : D0 ⊆ Q := hQmax D0 hD0 hsub
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (hD0Q hpD0))))
      · have hsub : D0 ∩ T ⊆ {x, z} := by
          rw [ha, haz]
          simp
        have hD0M : D0 ⊆ M := hMmax D0 hD0 hsub
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (hD0M hpD0))))
    have hV : ∃ V ∈ F, U ⊂ V ∧ V ⊆ W ∧ V ∩ T = T ∧ p ∈ V := by
      refine ⟨U ∪ D0, hc U hU D0 hD0, ?_, ?_, ?_, ?_⟩
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
        intro hEq
        have hp : p ∈ U ∪ D0 := Finset.mem_union.mpr (Or.inr hpD0)
        rw [← hEq] at hp
        exact hpU hp
      · exact Finset.union_subset hUsubW hD0subW
      · apply Finset.Subset.antisymm
        · exact Finset.inter_subset_right
        · intro a ha
          have haUT : a ∈ U ∩ T := by
            rw [hUtrace]
            exact ha
          have haU : a ∈ U := (Finset.mem_inter.mp haUT).1
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haU), ha⟩
      · exact Finset.mem_union.mpr (Or.inr hpD0)
    exact ⟨hp_absorber, hV⟩
end D05
namespace D01
theorem maximal_proper_occurring_supports_pairwise_join (F : Finset (Finset α)) (T S U V W : Finset α) (t : α) (hc : UC F) (hUVne : U ≠ V) (hUWne : U ≠ W) (hVWne : V ≠ W) (hUproper : U ⊂ S) (hVproper : V ⊂ S) (hWproper : W ⊂ S) (hUocc : ∃ A ∈ F, t ∉ A ∧ A \ T = U) (hVocc : ∃ A ∈ F, t ∉ A ∧ A \ T = V) (hWocc : ∃ A ∈ F, t ∉ A ∧ A \ T = W) (hUmax : ∀ Q : Finset α, (∃ A ∈ F, t ∉ A ∧ A \ T = Q) → Q ⊂ S → ¬ U ⊂ Q) (hVmax : ∀ Q : Finset α, (∃ A ∈ F, t ∉ A ∧ A \ T = Q) → Q ⊂ S → ¬ V ⊂ Q) (hWmax : ∀ Q : Finset α, (∃ A ∈ F, t ∉ A ∧ A \ T = Q) → Q ⊂ S → ¬ W ⊂ Q) : U ∪ V = S ∧ U ∪ W = S ∧ V ∪ W = S := by
    have union_trace : ∀ (A B X Y : Finset α),
        A \ T = X → B \ T = Y → (A ∪ B) \ T = X ∪ Y := by
      intro A B X Y hAX hBY
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      rw [← hAX, ← hBY]
      simp only [Finset.mem_sdiff]
      constructor
      · intro h
        rcases h with ⟨hAB, hxT⟩
        rcases hAB with hxA | hxB
        · exact Or.inl ⟨hxA, hxT⟩
        · exact Or.inr ⟨hxB, hxT⟩
      · intro h
        rcases h with hA | hB
        · exact ⟨Or.inl hA.1, hA.2⟩
        · exact ⟨Or.inr hB.1, hB.2⟩
    have hUVocc : ∃ C ∈ F, t ∉ C ∧ C \ T = U ∪ V := by
      rcases hUocc with ⟨A, hA, htA, hAT⟩
      rcases hVocc with ⟨B, hB, htB, hBT⟩
      use A ∪ B
      constructor
      · exact hc A hA B hB
      · constructor
        · simp [htA, htB]
        · exact union_trace A B U V hAT hBT
    have hUWocc : ∃ C ∈ F, t ∉ C ∧ C \ T = U ∪ W := by
      rcases hUocc with ⟨A, hA, htA, hAT⟩
      rcases hWocc with ⟨B, hB, htB, hBT⟩
      use A ∪ B
      constructor
      · exact hc A hA B hB
      · constructor
        · simp [htA, htB]
        · exact union_trace A B U W hAT hBT
    have hVWocc : ∃ C ∈ F, t ∉ C ∧ C \ T = V ∪ W := by
      rcases hVocc with ⟨A, hA, htA, hAT⟩
      rcases hWocc with ⟨B, hB, htB, hBT⟩
      use A ∪ B
      constructor
      · exact hc A hA B hB
      · constructor
        · simp [htA, htB]
        · exact union_trace A B V W hAT hBT
    have hUVsub : U ∪ V ⊆ S :=
      Finset.union_subset (Finset.ssubset_iff_subset_ne.mp hUproper).1
        (Finset.ssubset_iff_subset_ne.mp hVproper).1
    have hUWsub : U ∪ W ⊆ S :=
      Finset.union_subset (Finset.ssubset_iff_subset_ne.mp hUproper).1
        (Finset.ssubset_iff_subset_ne.mp hWproper).1
    have hVWsub : V ∪ W ⊆ S :=
      Finset.union_subset (Finset.ssubset_iff_subset_ne.mp hVproper).1
        (Finset.ssubset_iff_subset_ne.mp hWproper).1
    have hUV : U ∪ V = S := by
      by_contra hne
      have hproper : U ∪ V ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hUVsub, hne⟩
      have hUssub : U ⊂ U ∪ V := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro x hx
          exact Finset.mem_union.mpr (Or.inl hx)
        · intro heq
          have hVsubU : V ⊆ U := Finset.union_eq_left.mp heq.symm
          have hVstrictU : V ⊂ U :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hVsubU, Ne.symm hUVne⟩
          exact (hVmax U hUocc hUproper) hVstrictU
      exact (hUmax (U ∪ V) hUVocc hproper) hUssub
    have hUW : U ∪ W = S := by
      by_contra hne
      have hproper : U ∪ W ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hUWsub, hne⟩
      have hUssub : U ⊂ U ∪ W := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro x hx
          exact Finset.mem_union.mpr (Or.inl hx)
        · intro heq
          have hWsubU : W ⊆ U := Finset.union_eq_left.mp heq.symm
          have hWstrictU : W ⊂ U :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hWsubU, Ne.symm hUWne⟩
          exact (hWmax U hUocc hUproper) hWstrictU
      exact (hUmax (U ∪ W) hUWocc hproper) hUssub
    have hVW : V ∪ W = S := by
      by_contra hne
      have hproper : V ∪ W ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hVWsub, hne⟩
      have hVssub : V ⊂ V ∪ W := by
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro x hx
          exact Finset.mem_union.mpr (Or.inl hx)
        · intro heq
          have hWsubV : W ⊆ V := Finset.union_eq_left.mp heq.symm
          have hWstrictV : W ⊂ V :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hWsubV, Ne.symm hVWne⟩
          exact (hWmax V hVocc hVproper) hWstrictV
      exact (hVmax (V ∪ W) hVWocc hproper) hVssub
    exact ⟨hUV, hUW, hVW⟩
end D01
namespace D02
theorem co_three_helly_core_prunes_original_private_points (C : Finset (Finset α)) (U S T : Finset α) (H : Finset (Finset α)) (p : Finset α → α) (hsubU : ∀ D ∈ C, D ⊆ U) (hinter : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C) (hTU : T ⊆ U) (hTcard : T.card = 3) (hSdef : S = U \ T) (hSC : S ∈ C) (hSne : S.Nonempty) (hH : H ⊆ C) (hHne : H.Nonempty) (hHempty : ¬ ∃ x, x ∈ U ∧ ∀ D ∈ H, x ∈ D) (hpriv : ∀ D ∈ H, p D ∈ U ∧ p D ∉ D ∧ ∀ E ∈ H, E ≠ D → p D ∈ E) : ∃ K : Finset (Finset α), K ⊆ H ∧ K.Nonempty ∧ (K.image (fun D => D ∩ S)) ⊆ C ∧ (¬ ∃ x, x ∈ S ∧ ∀ D ∈ K, x ∈ D) ∧ (∀ D ∈ K, ∃ x, x ∈ S ∧ x ∉ D ∧ ∀ E ∈ K, E ≠ D → x ∈ E) ∧ (∀ D ∈ H \ K, p D ∈ T) ∧ (H \ K).card ≤ 3 := by
    classical
    let Good : Finset (Finset α) → Prop := fun K =>
      K ⊆ H ∧ K.Nonempty ∧ ¬ ∃ x, x ∈ S ∧ ∀ D ∈ K, x ∈ D
    have hGoodH : Good H := by
      refine ⟨le_rfl, hHne, ?_⟩
      rintro ⟨x, hxS, hxH⟩
      apply hHempty
      refine ⟨x, ?_, hxH⟩
      rw [hSdef] at hxS
      exact (Finset.mem_sdiff.mp hxS).1
    have hex : ∃ n : ℕ, ∃ K : Finset (Finset α), Good K ∧ K.card = n :=
      ⟨H.card, H, hGoodH, rfl⟩
    let n : ℕ := Nat.find hex
    have hspec : ∃ K : Finset (Finset α), Good K ∧ K.card = n := by
      simpa [n] using Nat.find_spec hex
    rcases hspec with ⟨K, hKgood, hKcard⟩
    have hmincard : ∀ K' : Finset (Finset α), Good K' → n ≤ K'.card := by
      intro K' hK'
      have h := Nat.find_min' hex ⟨K', hK', rfl⟩
      simpa [n] using h
    rcases hKgood with ⟨hKH, hKne, hKempty⟩
    have hKtraces : K.image (fun D => D ∩ S) ⊆ C := by
      intro Y hY
      rw [Finset.mem_image] at hY
      rcases hY with ⟨D, hDK, rfl⟩
      exact hinter D (hH (hKH hDK)) S hSC
    have hKprivate : ∀ D ∈ K, ∃ x, x ∈ S ∧ x ∉ D ∧ ∀ E ∈ K, E ≠ D → x ∈ E := by
      intro D hDK
      have hcommon : ∃ x, x ∈ S ∧ ∀ E ∈ K.erase D, x ∈ E := by
        by_cases hne : (K.erase D).Nonempty
        · by_contra hno
          have hgoodErase : Good (K.erase D) := by
            refine ⟨?_, hne, hno⟩
            intro E hE
            exact hKH (Finset.mem_erase.mp hE).2
          have hle := hmincard (K.erase D) hgoodErase
          have hlt := Finset.card_erase_lt_of_mem hDK
          omega
        · obtain ⟨x, hxS⟩ := hSne
          refine ⟨x, hxS, ?_⟩
          intro E hE
          exact absurd ⟨E, hE⟩ hne
      rcases hcommon with ⟨x, hxS, hxErase⟩
      have hxnotD : x ∉ D := by
        intro hxD
        apply hKempty
        refine ⟨x, hxS, ?_⟩
        intro E hEK
        by_cases hED : E = D
        · simpa [hED] using hxD
        · exact hxErase E (Finset.mem_erase.mpr ⟨hED, hEK⟩)
      refine ⟨x, hxS, hxnotD, ?_⟩
      intro E hEK hED
      exact hxErase E (Finset.mem_erase.mpr ⟨hED, hEK⟩)
    have hprivT : ∀ D ∈ H \ K, p D ∈ T := by
      intro D hD
      have hDH : D ∈ H := (Finset.mem_sdiff.mp hD).1
      have hDnotK : D ∉ K := (Finset.mem_sdiff.mp hD).2
      have hpU : p D ∈ U := (hpriv D hDH).1
      have hpnotS : p D ∉ S := by
        intro hpS
        apply hKempty
        refine ⟨p D, hpS, ?_⟩
        intro E hEK
        have hEH : E ∈ H := hKH hEK
        have hED : E ≠ D := by
          intro hEq
          have hDK' : D ∈ K := by
            rw [hEq] at hEK
            exact hEK
          exact hDnotK hDK'
        exact (hpriv D hDH).2.2 E hEH hED
      by_contra hpT
      apply hpnotS
      rw [hSdef]
      exact Finset.mem_sdiff.mpr ⟨hpU, hpT⟩
    have hinjOn : Set.InjOn p ↑(H \ K) := by
      intro D hD E hE hpEq
      have hD' : D ∈ H \ K := by simpa using hD
      have hE' : E ∈ H \ K := by simpa using hE
      have hDH : D ∈ H := (Finset.mem_sdiff.mp hD').1
      have hEH : E ∈ H := (Finset.mem_sdiff.mp hE').1
      by_contra hne
      have hED : E ≠ D := fun h => hne h.symm
      have hpD_E : p D ∈ E := (hpriv D hDH).2.2 E hEH hED
      have hpE_notE : p E ∉ E := (hpriv E hEH).2.1
      exact hpE_notE (by simpa [hpEq] using hpD_E)
    have hmaps : Set.MapsTo p ↑(H \ K) ↑T := by
      intro D hD
      have hD' : D ∈ H \ K := by simpa using hD
      exact hprivT D hD'
    have hcardle : (H \ K).card ≤ T.card :=
      Finset.card_le_card_of_injOn p hmaps hinjOn
    have hcard3 : (H \ K).card ≤ 3 := by
      omega
    exact ⟨K, hKH, hKne, hKtraces, hKempty, hKprivate, hprivT, hcard3⟩
end D02
namespace D03
theorem no_intermediate_full_trace_collision_classifies_c_free_members (F : Finset (Finset α)) (T S A D : Finset α) (c : α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (hSsub : S ⊂ T) (hScard : S.card = 2) (hcT : c ∈ T) (hcS : c ∉ S) (hA : A ∈ F) (hAeq : A = D ∪ S) (hDT : D ∩ T = ∅) (hDne : D.Nonempty) (hSmin : ∀ R ∈ F.image (fun B => B ∩ T), R.Nonempty → ¬ R ⊂ S) (habs : ∀ B ∈ F, B ∩ T ⊆ S → B ⊆ A) (hnw : ¬ Winner F) (hnoD : ¬ ∃ C ∈ F, T ⊂ C ∧ C ⊂ A ∪ T) : (∀ B ∈ F, B ∩ T = ∅ → B = ∅ ∨ B = D) ∧ (∀ B ∈ F, B ∩ T = S → B = S ∨ B = A) ∧ (∀ B ∈ F, c ∉ B → B = ∅ ∨ B = D ∨ B = S ∨ B = A) ∧ (D ∈ F ∨ (∅ ∈ F ∧ S ∈ F)) := by
    classical
    have hST : S ⊆ T := (Finset.ssubset_iff_subset_ne.mp hSsub).1
    have hAT : A ∩ T = S := by
      rw [hAeq]
      ext x
      constructor
      · intro hx
        rcases Finset.mem_inter.mp hx with ⟨hxDS, hxT⟩
        rcases Finset.mem_union.mp hxDS with hxD | hxS
        · have hxDT : x ∈ D ∩ T := Finset.mem_inter.mpr ⟨hxD, hxT⟩
          rw [hDT] at hxDT
          exact absurd hxDT (by simp)
        · exact hxS
      · intro hxS
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hxS), hST hxS⟩
    have hEmpty : ∀ B ∈ F, B ∩ T = ∅ → B = ∅ ∨ B = D := by
      intro B hBF hBT
      have hBsubA : B ⊆ A := by
        apply habs B hBF
        intro x hx
        rw [hBT] at hx
        exact absurd hx (by simp)
      have hBsubD : B ⊆ D := by
        intro x hxB
        have hxA : x ∈ A := hBsubA hxB
        rw [hAeq] at hxA
        rcases Finset.mem_union.mp hxA with hxD | hxS
        · exact hxD
        · have hxT : x ∈ T := hST hxS
          have hxBT : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hxT⟩
          rw [hBT] at hxBT
          exact absurd hxBT (by simp)
      by_cases hBne : B.Nonempty
      · right
        rcases hBne with ⟨x0, hx0B⟩
        have hx0T : x0 ∉ T := by
          intro hx0T
          have hx0BT : x0 ∈ B ∩ T := Finset.mem_inter.mpr ⟨hx0B, hx0T⟩
          rw [hBT] at hx0BT
          exact absurd hx0BT (by simp)
        have hBTmem : B ∪ T ∈ F := hc B hBF T hT
        have hTsubBT : T ⊆ B ∪ T := by
          intro x hx
          exact Finset.mem_union.mpr (Or.inr hx)
        have hTneBT : T ≠ B ∪ T := by
          intro hEq
          have hx0Union : x0 ∈ B ∪ T := Finset.mem_union.mpr (Or.inl hx0B)
          rw [← hEq] at hx0Union
          exact hx0T hx0Union
        have hTssubBT : T ⊂ B ∪ T :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hTsubBT, hTneBT⟩
        have hBTsubAT : B ∪ T ⊆ A ∪ T := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxB | hxT
          · exact Finset.mem_union.mpr (Or.inl (hBsubA hxB))
          · exact Finset.mem_union.mpr (Or.inr hxT)
        have hEqBTAT : B ∪ T = A ∪ T := by
          by_contra hne
          have hBTssubAT : B ∪ T ⊂ A ∪ T :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hBTsubAT, hne⟩
          exact hnoD ⟨B ∪ T, hBTmem, hTssubBT, hBTssubAT⟩
        have hDsubB : D ⊆ B := by
          intro x hxD
          have hxA : x ∈ A := by
            rw [hAeq]
            exact Finset.mem_union.mpr (Or.inl hxD)
          have hxAT : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hxA)
          rw [← hEqBTAT] at hxAT
          rcases Finset.mem_union.mp hxAT with hxB | hxT
          · exact hxB
          · have hxDT : x ∈ D ∩ T := Finset.mem_inter.mpr ⟨hxD, hxT⟩
            rw [hDT] at hxDT
            exact absurd hxDT (by simp)
        exact subset_antisymm hBsubD hDsubB
      · left
        ext x
        constructor
        · intro hx
          exact False.elim (hBne ⟨x, hx⟩)
        · intro hx
          exact absurd hx (by simp)
    have hSclass : ∀ B ∈ F, B ∩ T = S → B = S ∨ B = A := by
      intro B hBF hBS
      have hBsubA : B ⊆ A := by
        apply habs B hBF
        intro x hx
        rw [hBS] at hx
        exact hx
      by_cases hBsubT : B ⊆ T
      · left
        ext x
        constructor
        · intro hxB
          have hxBT : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hBsubT hxB⟩
          rw [hBS] at hxBT
          exact hxBT
        · intro hxS
          have hxBT : x ∈ B ∩ T := by
            rw [hBS]
            exact hxS
          exact (Finset.mem_inter.mp hxBT).1
      · right
        have hex : ∃ x0, x0 ∈ B ∧ x0 ∉ T := by
          by_contra h
          apply hBsubT
          intro x hxB
          by_contra hxT
          exact h ⟨x, hxB, hxT⟩
        rcases hex with ⟨x0, hx0B, hx0T⟩
        have hBTmem : B ∪ T ∈ F := hc B hBF T hT
        have hTsubBT : T ⊆ B ∪ T := by
          intro x hx
          exact Finset.mem_union.mpr (Or.inr hx)
        have hTneBT : T ≠ B ∪ T := by
          intro hEq
          have hx0Union : x0 ∈ B ∪ T := Finset.mem_union.mpr (Or.inl hx0B)
          rw [← hEq] at hx0Union
          exact hx0T hx0Union
        have hTssubBT : T ⊂ B ∪ T :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hTsubBT, hTneBT⟩
        have hBTsubAT : B ∪ T ⊆ A ∪ T := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxB | hxT
          · exact Finset.mem_union.mpr (Or.inl (hBsubA hxB))
          · exact Finset.mem_union.mpr (Or.inr hxT)
        have hEqBTAT : B ∪ T = A ∪ T := by
          by_contra hne
          have hBTssubAT : B ∪ T ⊂ A ∪ T :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hBTsubAT, hne⟩
          exact hnoD ⟨B ∪ T, hBTmem, hTssubBT, hBTssubAT⟩
        apply subset_antisymm hBsubA
        intro x hxA
        have hxAT : x ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hxA)
        rw [← hEqBTAT] at hxAT
        rcases Finset.mem_union.mp hxAT with hxB | hxT
        · exact hxB
        · have hxS : x ∈ S := by
            have hxAT' : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
            rw [hAT] at hxAT'
            exact hxAT'
          have hxBT : x ∈ B ∩ T := by
            rw [hBS]
            exact hxS
          exact (Finset.mem_inter.mp hxBT).1
    have hT_eq : S ∪ {c} = T := by
      have hsub : S ∪ {c} ⊆ T := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxS | hxc
        · exact hST hxS
        · have hxc' : x = c := Finset.mem_singleton.mp hxc
          rw [hxc']
          exact hcT
      have hproper : S ⊂ S ∪ {c} := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro x hx
          exact Finset.mem_union.mpr (Or.inl hx)
        · intro hEq
          have hcMem : c ∈ S ∪ {c} :=
            Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
          have hcMemS : c ∈ S := by
            rw [hEq]
            exact hcMem
          exact hcS hcMemS
      have hlt : S.card < (S ∪ {c}).card := Finset.card_lt_card hproper
      have hle : (S ∪ {c}).card ≤ T.card := Finset.card_le_card hsub
      have hcard : (S ∪ {c}).card = 3 := by
        rw [hScard] at hlt
        rw [hTcard] at hle
        omega
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have htraceSubS : ∀ B ∈ F, c ∉ B → B ∩ T ⊆ S := by
      intro B hBF hcB x hx
      rcases Finset.mem_inter.mp hx with ⟨hxB, hxT⟩
      have hxUnion : x ∈ S ∪ {c} := by
        rw [← hT_eq] at hxT
        exact hxT
      rcases Finset.mem_union.mp hxUnion with hxS | hxc
      · exact hxS
      · have hxc' : x = c := Finset.mem_singleton.mp hxc
        rw [hxc'] at hxB
        exact absurd hxB hcB
    have hCfree : ∀ B ∈ F, c ∉ B → B = ∅ ∨ B = D ∨ B = S ∨ B = A := by
      intro B hBF hcB
      have hBsubS : B ∩ T ⊆ S := htraceSubS B hBF hcB
      by_cases hRempty : B ∩ T = ∅
      · rcases hEmpty B hBF hRempty with hB0 | hBD
        · exact Or.inl hB0
        · exact Or.inr (Or.inl hBD)
      · have hRne : (B ∩ T).Nonempty := Finset.nonempty_iff_ne_empty.mpr hRempty
        have hRmem : B ∩ T ∈ F.image (fun C : Finset α => C ∩ T) :=
          Finset.mem_image.mpr ⟨B, hBF, rfl⟩
        have hRnot : ¬ (B ∩ T) ⊂ S := hSmin (B ∩ T) hRmem hRne
        have hRS : B ∩ T = S := by
          by_contra hne
          exact hRnot (Finset.ssubset_iff_subset_ne.mpr ⟨hBsubS, hne⟩)
        rcases hSclass B hBF hRS with hBS | hBA
        · exact Or.inr (Or.inr (Or.inl hBS))
        · exact Or.inr (Or.inr (Or.inr hBA))
    refine ⟨hEmpty, hSclass, hCfree, ?_⟩
    have hmin : ∀ R ∈ F.image (fun C : Finset α => C ∩ T),
        R.Nonempty → R ≠ T → ¬ (R ⊆ S ∧ R ≠ S) := by
      intro R hR hRne hRT hsubne
      exact hSmin R hR hRne (Finset.ssubset_iff_subset_ne.mpr hsubne)
    have hnoT : ∀ x ∈ T, ¬ Abundant F x := by
      intro x hx hxab
      exact hnw ⟨x, hxab⟩
    rcases Frankl.D03.minimal_trace_empty_union_s_exists F T S c hc hT hTcard hST hScard hcT hcS hmin hnoT with ⟨B0, hB0F, hB0T, hB0S⟩
    rcases hEmpty B0 hB0F hB0T with hB0e | hB0D
    · right
      have hemptyF : ∅ ∈ F := by
        rw [hB0e] at hB0F
        exact hB0F
      have hSmem : S ∈ F := by
        have hEq : B0 ∪ S = S := by
          rw [hB0e]
          simp
        rw [hEq] at hB0S
        exact hB0S
      exact ⟨hemptyF, hSmem⟩
    · left
      rw [hB0D] at hB0F
      exact hB0F
end D03
namespace D10
theorem full_collision_w_free_card_le_w_containing_succ (F : Finset (Finset α)) (T N : Finset α) (u x w z : α) (hc : UC F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hL : (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N)).Nonempty) : (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card ≤ (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card + 1 := by
    classical
    rcases hL with ⟨A, hA⟩
    rw [Finset.mem_filter] at hA
    rcases hA with ⟨hAF, huA, hAdel, hAU⟩
    have huN : u ∈ N := by
      rw [← hAU]
      exact Finset.mem_union.mpr (Or.inl huA)
    have hTsubN : T ⊆ N := by
      intro y hy
      rw [← hAU]
      exact Finset.mem_union.mpr (Or.inr hy)
    have hNmem : N ∈ F := by
      have h := hc A hAF T hTmem
      simpa [hAU] using h
    have hEq : (A.erase u) ∪ T = N.erase u := by
      rw [← hAU]
      ext y
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨hyu, hyA⟩ | hyT)
        · exact ⟨hyu, Or.inl hyA⟩
        · exact ⟨fun hyEq => huT (hyEq ▸ hyT), Or.inr hyT⟩
      · rintro ⟨hyu, hyA | hyT⟩
        · exact Or.inl ⟨hyu, hyA⟩
        · exact Or.inr hyT
    have hNdel : N.erase u ∈ F := by
      have h := hc (A.erase u) hAdel T hTmem
      simpa [hEq] using h
    have hNT : N ∪ T = N := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_union.mp hy with hyN | hyT
        · exact hyN
        · exact hTsubN hyT
      · intro hy
        exact Finset.mem_union.mpr (Or.inl hy)
    have hwT : w ∈ T := by
      rw [hTset]
      simp
    have hwN : w ∈ N := hTsubN hwT
    have hNcont : N ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A) := by
      rw [Finset.mem_filter]
      exact ⟨hNmem, huN, hNdel, hNT, hwN⟩
    have hcont_pos : 0 < (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card :=
      Finset.card_pos.mpr ⟨N, hNcont⟩
    have hfree_sub :
        F.filter (fun B => u ∈ B ∧ B.erase u ∈ F ∧ B ∪ T = N ∧ w ∉ B) ⊆
          ({N.erase w, (N.erase w).erase z} : Finset (Finset α)) := by
      intro B hB
      rw [Finset.mem_filter] at hB
      rcases hB with ⟨hBF, huB, hBdel, hBU, hwB⟩
      have hclass : B = N.erase w ∨ B = (N.erase w).erase z :=
        w_free_collision_member_is_double_deletion_candidate F T N B u x w z hTset hxw hxz hwz hdom hBF huB hBU hwB
      rcases hclass with hBw | hBwz
      · rw [hBw]
        simp
      · rw [hBwz]
        simp
    have hpair_card : ({N.erase w, (N.erase w).erase z} : Finset (Finset α)).card ≤ 2 := by
      have h := Finset.card_insert_le (N.erase w) ({(N.erase w).erase z} : Finset (Finset α))
      simpa using h
    have hfree_le_two :
        (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card ≤ 2 :=
      le_trans (Finset.card_le_card hfree_sub) hpair_card
    omega
end D10
namespace D09
theorem maximal_unforced_pair_confines_escaping_singleton_fibers (F : Finset (Finset α)) (T U V : Finset α) (x y : α) (hc : UC F) (hTcard : T.card = 3) (hxT : x ∈ T) (hyT : y ∈ T) (hxy : x ≠ y) (hUT : U ∩ T = ∅) (hpairU : U ∪ ({x, y} : Finset α) ∈ F) (hunforcedU : ¬ (U ∪ ({x} : Finset α) ∈ F ∧ U ∪ ({y} : Finset α) ∈ F)) (hmaxU : ∀ W : Finset α, W ∩ T = ∅ → U ⊆ W → W ∪ ({x, y} : Finset α) ∈ F → ¬ (W ∪ ({x} : Finset α) ∈ F ∧ W ∪ ({y} : Finset α) ∈ F) → W = U) (hVT : V ∩ T = ∅) (hVy : V ∪ ({y} : Finset α) ∈ F) (hVnot : ¬ V ⊆ U) : ∃ W : Finset α, U ⊂ W ∧ W ∩ T = ∅ ∧ W ∪ ({x} : Finset α) ∈ F ∧ W ∪ ({y} : Finset α) ∈ F ∧ V ⊆ W ∧ (∀ V' : Finset α, V' ∩ T = ∅ → V' ∪ ({y} : Finset α) ∈ F → V' ⊆ U ∨ V' ⊆ W) := by
    classical
    let C : Finset (Finset α) := F.filter (fun A => y ∈ A ∧ A.erase y ∩ T = ∅)
    let B : Finset α := C.biUnion (fun A : Finset α => A.erase y)
    let W : Finset α := U ∪ B
    have hBdisj : B ∩ T = ∅ := by
      ext z
      constructor
      · intro hz
        have hzB : z ∈ B := (Finset.mem_inter.mp hz).1
        have hzT : z ∈ T := (Finset.mem_inter.mp hz).2
        simp only [B, Finset.mem_biUnion] at hzB
        rcases hzB with ⟨A, hAC, hzA⟩
        have hAC' := hAC
        simp only [C, Finset.mem_filter] at hAC'
        have hAdisj : A.erase y ∩ T = ∅ := hAC'.2.2
        have hzInter : z ∈ A.erase y ∩ T := Finset.mem_inter.mpr ⟨hzA, hzT⟩
        rw [hAdisj] at hzInter
        simp at hzInter
      · intro hz
        simp at hz
    have hWdisj : W ∩ T = ∅ := by
      ext z
      constructor
      · intro hz
        have hzW : z ∈ W := (Finset.mem_inter.mp hz).1
        have hzT : z ∈ T := (Finset.mem_inter.mp hz).2
        have hzUB : z ∈ U ∪ B := by simpa [W] using hzW
        rcases Finset.mem_union.mp hzUB with hzU | hzB
        · have hzInter : z ∈ U ∩ T := Finset.mem_inter.mpr ⟨hzU, hzT⟩
          rw [hUT] at hzInter
          simp at hzInter
        · have hzInter : z ∈ B ∩ T := Finset.mem_inter.mpr ⟨hzB, hzT⟩
          rw [hBdisj] at hzInter
          simp at hzInter
      · intro hz
        simp at hz
    have hpairW' : U ∪ ({x, y} : Finset α) ∪ B ∈ F := by
      have hmain : ∀ D : Finset (Finset α), D ⊆ C →
          U ∪ ({x, y} : Finset α) ∪ D.biUnion (fun A : Finset α => A.erase y) ∈ F := by
        intro D
        refine Finset.induction_on D ?_ ?_
        · intro hD
          simpa using hpairU
        · intro a s ha ih hsub
          have haC : a ∈ C := hsub (by simp)
          have hsC : s ⊆ C := by
            intro z hz
            exact hsub (by simp [hz])
          have ihs := ih hsC
          have haF : a ∈ F := by
            have haC' := haC
            simp only [C, Finset.mem_filter] at haC'
            exact haC'.1
          have hay : y ∈ a := by
            have haC' := haC
            simp only [C, Finset.mem_filter] at haC'
            exact haC'.2.1
          have hunion : (U ∪ ({x, y} : Finset α) ∪ s.biUnion (fun A : Finset α => A.erase y)) ∪ a ∈ F :=
            hc _ ihs _ haF
          have heq : U ∪ ({x, y} : Finset α) ∪ (insert a s).biUnion (fun A : Finset α => A.erase y)
              = (U ∪ ({x, y} : Finset α) ∪ s.biUnion (fun A : Finset α => A.erase y)) ∪ a := by
            ext z
            by_cases hzy : z = y
            · subst z
              simp [Finset.mem_biUnion]
            · simp [Finset.mem_biUnion, hzy, or_assoc, or_left_comm, or_comm]
          rw [heq]
          exact hunion
      exact hmain C (by intro z hz; exact hz)
    have hpairW : W ∪ ({x, y} : Finset α) ∈ F := by
      have heq : W ∪ ({x, y} : Finset α) = U ∪ ({x, y} : Finset α) ∪ B := by
        ext z
        simp [W, Finset.mem_union, or_assoc, or_left_comm, or_comm]
      rw [heq]
      exact hpairW'
    have hyV : y ∉ V := by
      intro hyh
      have hmem : y ∈ V ∩ T := Finset.mem_inter.mpr ⟨hyh, hyT⟩
      rw [hVT] at hmem
      simp at hmem
    have hVunionErase : (V ∪ ({y} : Finset α)).erase y = V := by
      ext z
      by_cases hzy : z = y
      · subst z
        simp [hyV]
      · simp [hzy]
    have hVC : V ∪ ({y} : Finset α) ∈ C := by
      simp only [C, Finset.mem_filter]
      refine ⟨hVy, ?_⟩
      refine ⟨?_, ?_⟩
      · simp
      · rw [hVunionErase]
        exact hVT
    have hVsubB : V ⊆ B := by
      intro z hz
      simp only [B, Finset.mem_biUnion]
      exact ⟨V ∪ ({y} : Finset α), hVC, by rw [hVunionErase]; exact hz⟩
    have hVsubW : V ⊆ W := by
      intro z hz
      have hzB : z ∈ B := hVsubB hz
      simpa [W] using Finset.mem_union.mpr (Or.inr hzB)
    have hUW : U ⊆ W := by
      intro z hz
      simpa [W] using Finset.mem_union.mpr (Or.inl hz)
    have hUWne : U ≠ W := by
      intro hEq
      apply hVnot
      intro z hz
      have hzW : z ∈ W := hVsubW hz
      rw [← hEq] at hzW
      exact hzW
    have hforced : W ∪ ({x} : Finset α) ∈ F ∧ W ∪ ({y} : Finset α) ∈ F := by
      by_contra hnot
      have hWeq : W = U := hmaxU W hWdisj hUW hpairW hnot
      exact hUWne hWeq.symm
    refine ⟨W, ?_, hWdisj, hforced.1, hforced.2, hVsubW, ?_⟩
    · exact Finset.ssubset_iff_subset_ne.mpr ⟨hUW, hUWne⟩
    · intro V' hV'T hV'y
      by_cases hV'U : V' ⊆ U
      · exact Or.inl hV'U
      · right
        have hyV' : y ∉ V' := by
          intro hyh
          have hmem : y ∈ V' ∩ T := Finset.mem_inter.mpr ⟨hyh, hyT⟩
          rw [hV'T] at hmem
          simp at hmem
        have hV'unionErase : (V' ∪ ({y} : Finset α)).erase y = V' := by
          ext z
          by_cases hzy : z = y
          · subst z
            simp [hyV']
          · simp [hzy]
        have hV'C : V' ∪ ({y} : Finset α) ∈ C := by
          simp only [C, Finset.mem_filter]
          refine ⟨hV'y, ?_⟩
          refine ⟨?_, ?_⟩
          · simp
          · rw [hV'unionErase]
            exact hV'T
        intro z hz
        have hzB : z ∈ B := by
          simp only [B, Finset.mem_biUnion]
          exact ⟨V' ∪ ({y} : Finset α), hV'C, by rw [hV'unionErase]; exact hz⟩
        simpa [W] using Finset.mem_union.mpr (Or.inr hzB)
end D09
namespace D05
theorem maximal_proper_full_trace_witness_union_eq_maximal (F : Finset (Finset α)) (T U W D0 : Finset α) (p : α) (hc : UC F) (hU : U ∈ F) (hW : W ∈ F) (hUtrace : U ∩ T = T) (hWtrace : W ∩ T = T) (hWmax : ∀ V ∈ F, V ∩ T = T → U ⊆ V → W ⊆ V → V = W) (hUmax : ∀ V ∈ F, V ∩ T = T → U ⊂ V → V ⊂ W → False) (hD0 : D0 ∈ F) (hD0trace : (D0 ∩ T).card = 1) (hpD0 : p ∈ D0) (hpU : p ∉ U) : W = U ∪ D0 := by
    have hUW : U ∪ W ∈ F := hc U hU W hW
    have htraceUW : (U ∪ W) ∩ T = T := by
      apply Finset.Subset.antisymm
      · exact Finset.inter_subset_right
      · intro a ha
        have haUT : a ∈ U ∩ T := by
          rw [hUtrace]
          exact ha
        have haU : a ∈ U := (Finset.mem_inter.mp haUT).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haU), ha⟩
    have hUW_eq : U ∪ W = W := by
      apply hWmax (U ∪ W) hUW htraceUW
      · intro a ha
        exact Finset.mem_union.mpr (Or.inl ha)
      · intro a ha
        exact Finset.mem_union.mpr (Or.inr ha)
    have hUsubW : U ⊆ W := by
      intro a ha
      have hmem : a ∈ U ∪ W := Finset.mem_union.mpr (Or.inl ha)
      rw [hUW_eq] at hmem
      exact hmem
    have hWD0 : W ∪ D0 ∈ F := hc W hW D0 hD0
    have htraceWD0 : (W ∪ D0) ∩ T = T := by
      apply Finset.Subset.antisymm
      · exact Finset.inter_subset_right
      · intro a ha
        have haWT : a ∈ W ∩ T := by
          rw [hWtrace]
          exact ha
        have haW : a ∈ W := (Finset.mem_inter.mp haWT).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haW), ha⟩
    have hWD0_eq : W ∪ D0 = W := by
      apply hWmax (W ∪ D0) hWD0 htraceWD0
      · intro a ha
        exact Finset.mem_union.mpr (Or.inl (hUsubW ha))
      · intro a ha
        exact Finset.mem_union.mpr (Or.inl ha)
    have hD0subW : D0 ⊆ W := by
      intro a ha
      have hmem : a ∈ W ∪ D0 := Finset.mem_union.mpr (Or.inr ha)
      rw [hWD0_eq] at hmem
      exact hmem
    have hUD0 : U ∪ D0 ∈ F := hc U hU D0 hD0
    have htraceUD0 : (U ∪ D0) ∩ T = T := by
      apply Finset.Subset.antisymm
      · exact Finset.inter_subset_right
      · intro a ha
        have haUT : a ∈ U ∩ T := by
          rw [hUtrace]
          exact ha
        have haU : a ∈ U := (Finset.mem_inter.mp haUT).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haU), ha⟩
    have hUD0subW : U ∪ D0 ⊆ W := by
      apply Finset.union_subset
      · exact hUsubW
      · exact hD0subW
    have hUssub : U ⊂ U ∪ D0 := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_union_left, ?_⟩
      intro hEq
      have hp : p ∈ U ∪ D0 := Finset.mem_union.mpr (Or.inr hpD0)
      rw [← hEq] at hp
      exact hpU hp
    by_contra hne
    have hne' : U ∪ D0 ≠ W := fun h => hne h.symm
    have hssub : U ∪ D0 ⊂ W := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨hUD0subW, hne'⟩
    exact hUmax (U ∪ D0) hUD0 htraceUD0 hUssub hssub
end D05
namespace D10
theorem greatest_full_collision_not_positive_of_singleton_w_row (F : Finset (Finset α)) (T M W : Finset α) (u x w z : α) (hc : UC F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hM : M ∈ F) (huM : u ∈ M) (hMdel : M.erase u ∈ F) (hTM : T ⊆ M) (hMmax : ∀ N ∈ F, u ∈ N → N.erase u ∈ F → T ⊆ N → N ⊆ M) (hW : W ∈ F) (hWtrace : W ∩ T = {w}) : (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = M ∧ w ∉ A)).card ≤ (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = M ∧ w ∈ A)).card := by
    classical
    let Bfree : Finset (Finset α) :=
      F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = M ∧ w ∉ A)
    let Bcont : Finset (Finset α) :=
      F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = M ∧ w ∈ A)
    let L : Finset (Finset α) :=
      F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = M)
    change Bfree.card ≤ Bcont.card
    have hMT : M ∪ T = M := by
      ext a
      constructor
      · intro ha
        rcases Finset.mem_union.mp ha with haM | haT
        · exact haM
        · exact hTM haT
      · intro haM
        exact Finset.mem_union.mpr (Or.inl haM)
    have hLne : L.Nonempty := by
      refine ⟨M, ?_⟩
      dsimp [L]
      rw [Finset.mem_filter]
      exact ⟨hM, huM, hMdel, hMT⟩
    have hsucc : Bfree.card ≤ Bcont.card + 1 :=
      full_collision_w_free_card_le_w_containing_succ F T M u x w z
        hc hTmem hTset hxw hxz hwz huT hdom hLne
    by_cases hle : Bfree.card ≤ Bcont.card
    · exact hle
    · exfalso
      have hcardEq : Bfree.card = Bcont.card + 1 := by omega
      have hpos : Bfree.card - Bcont.card = 1 := by omega
      let P : Finset α := (M.erase w).erase z
      have hexact : L = {M, M.erase w, P} := by
        dsimp [P]
        exact positive_local_margin_exact_full_collision_fiber F T M u x w z
          hc hTmem hTset hxw hxz hwz huT hdom hpos
      have hPmemL : P ∈ L := by
        rw [hexact]
        simp
      have hPmemFilter :
          P ∈ F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = M) := by
        simpa [L] using hPmemL
      rw [Finset.mem_filter] at hPmemFilter
      rcases hPmemFilter with ⟨hPF, huP, hPdel, hPT⟩
      have hPsubM : P ⊆ M := by
        intro a ha
        rw [← hPT]
        exact Finset.mem_union.mpr (Or.inl ha)
      have hwP : w ∉ P := by
        simp [P]
      have hzP : z ∉ P := by
        simp [P]
      have hwT : w ∈ T := by
        rw [hTset]
        simp
      have hxT : x ∈ T := by
        rw [hTset]
        simp
      have hzT : z ∈ T := by
        rw [hTset]
        simp
      have hzM : z ∈ M := hTM hzT
      have hwW : w ∈ W := by
        have h : w ∈ W ∩ T := by
          rw [hWtrace]
          simp
        exact (Finset.mem_inter.mp h).1
      have hxW : x ∉ W := by
        intro hx
        have hxint : x ∈ W ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
        rw [hWtrace] at hxint
        simp only [Finset.mem_singleton] at hxint
        exact hxw hxint
      have hzW : z ∉ W := by
        intro hz
        have hzint : z ∈ W ∩ T := Finset.mem_inter.mpr ⟨hz, hzT⟩
        rw [hWtrace] at hzint
        simp only [Finset.mem_singleton] at hzint
        exact hwz hzint.symm
      have huW : u ∉ W := by
        intro hu
        exact hxW (hdom W hW hu)
      have heraseUnion : ∀ S : Finset α, (S ∪ W).erase u = S.erase u ∪ W := by
        intro S
        ext a
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hne, hS | hWmem⟩
          · exact Or.inl ⟨hne, hS⟩
          · exact Or.inr hWmem
        · rintro (⟨hne, hS⟩ | hWmem)
          · exact ⟨hne, Or.inl hS⟩
          · exact ⟨fun hEq => huW (hEq ▸ hWmem), Or.inr hWmem⟩
      have hMWmem : M ∪ W ∈ F := hc M hM W hW
      have huMW : u ∈ M ∪ W := Finset.mem_union.mpr (Or.inl huM)
      have hMWdel : (M ∪ W).erase u ∈ F := by
        rw [heraseUnion M]
        exact hc (M.erase u) hMdel W hW
      have hTsubMW : T ⊆ M ∪ W := by
        intro a ha
        exact Finset.mem_union.mpr (Or.inl (hTM ha))
      have hMWsubM : M ∪ W ⊆ M :=
        hMmax (M ∪ W) hMWmem huMW hMWdel hTsubMW
      have hWsubM : W ⊆ M := by
        intro a ha
        exact hMWsubM (Finset.mem_union.mpr (Or.inr ha))
      have hPWmem : P ∪ W ∈ F := hc P hPF W hW
      have huPW : u ∈ P ∪ W := Finset.mem_union.mpr (Or.inl huP)
      have hPWdel : (P ∪ W).erase u ∈ F := by
        rw [heraseUnion P]
        exact hc (P.erase u) hPdel W hW
      have hPWT : (P ∪ W) ∪ T = M := by
        ext a
        constructor
        · intro ha
          rcases Finset.mem_union.mp ha with hPW | hT
          · rcases Finset.mem_union.mp hPW with hP | hWmem
            · exact hPsubM hP
            · exact hWsubM hWmem
          · exact hTM hT
        · intro haM
          have hmPT : a ∈ P ∪ T := by
            rw [hPT]
            exact haM
          rcases Finset.mem_union.mp hmPT with hP | hT
          · exact Finset.mem_union.mpr
              (Or.inl (Finset.mem_union.mpr (Or.inl hP)))
          · exact Finset.mem_union.mpr (Or.inr hT)
      have hPWinL : P ∪ W ∈ L := by
        dsimp [L]
        rw [Finset.mem_filter]
        exact ⟨hPWmem, huPW, hPWdel, hPWT⟩
      rw [hexact] at hPWinL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hPWinL
      have hzPW : z ∉ P ∪ W := by
        intro hz
        rcases Finset.mem_union.mp hz with hzpin | hzwin
        · exact hzP hzpin
        · exact hzW hzwin
      have hwPW : w ∈ P ∪ W := Finset.mem_union.mpr (Or.inr hwW)
      rcases hPWinL with hEqM | hEqMw | hEqP
      · rw [hEqM] at hzPW
        exact hzPW hzM
      · rw [hEqMw] at hwPW
        exact (Finset.mem_erase.mp hwPW).1 rfl
      · rw [hEqP] at hwPW
        exact hwP hwPW
end D10
namespace D09
theorem maximal_unforced_pair_pointwise_forced_extension_or_escaping_containment (F : Finset (Finset α)) (T U W : Finset α) (x y q : α) (hc : UC F) (hxT : x ∈ T) (hyT : y ∈ T) (hxy : x ≠ y) (hUT : U ∩ T = ∅) (hpairU : U ∪ ({x, y} : Finset α) ∈ F) (hunforcedU : ¬ (U ∪ ({x} : Finset α) ∈ F ∧ U ∪ ({y} : Finset α) ∈ F)) (hmaxU : ∀ W' : Finset α, W' ∩ T = ∅ → U ⊆ W' → W' ∪ ({x, y} : Finset α) ∈ F → ¬ (W' ∪ ({x} : Finset α) ∈ F ∧ W' ∪ ({y} : Finset α) ∈ F) → W' = U) (hUW : U ⊆ W) (hqW : q ∈ W) (hqU : q ∉ U) : (∃ P : Finset α, U ⊂ P ∧ P ∩ T = ∅ ∧ P ⊆ W.erase q ∧ P ∪ ({x} : Finset α) ∈ F ∧ P ∪ ({y} : Finset α) ∈ F) ∨ (∀ V : Finset α, V ∩ T = ∅ → V ∪ ({y} : Finset α) ∈ F → V ⊆ W.erase q → V ⊆ U) := by
    by_cases hEsc : ∃ V : Finset α, V ∩ T = ∅ ∧ V ∪ ({y} : Finset α) ∈ F ∧ V ⊆ W.erase q ∧ ¬ V ⊆ U
    · rcases hEsc with ⟨V, hVT, hVy, hVW, hVnot⟩
      let P : Finset α := U ∪ V
      have hUP : U ⊆ P := Finset.subset_union_left
      have hPne : P ≠ U := by
        intro hEq
        apply hVnot
        intro z hzV
        have hzP : z ∈ P := by simp [P, hzV]
        rw [hEq] at hzP
        exact hzP
      have hPssub : U ⊂ P := by
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨hUP, Ne.symm hPne⟩
      have hPdisj : P ∩ T = ∅ := by
        ext z
        constructor
        · intro hz
          have hzP : z ∈ P := (Finset.mem_inter.mp hz).1
          have hzT : z ∈ T := (Finset.mem_inter.mp hz).2
          have hzUV : z ∈ U ∨ z ∈ V := by simpa [P] using hzP
          rcases hzUV with hzU | hzV
          · have hzInter : z ∈ U ∩ T := Finset.mem_inter.mpr ⟨hzU, hzT⟩
            rw [hUT] at hzInter
            exact hzInter
          · have hzInter : z ∈ V ∩ T := Finset.mem_inter.mpr ⟨hzV, hzT⟩
            rw [hVT] at hzInter
            exact hzInter
        · intro hz
          exact False.elim (by simpa using hz)
      have hVW' : V ⊆ W := (Finset.subset_erase.mp hVW).1
      have hqV : q ∉ V := (Finset.subset_erase.mp hVW).2
      have hPsubW : P ⊆ W := by
        intro z hz
        have hzUV : z ∈ U ∨ z ∈ V := by simpa [P] using hz
        rcases hzUV with hzU | hzV
        · exact hUW hzU
        · exact hVW' hzV
      have hqP : q ∉ P := by
        intro hq
        have hqUV : q ∈ U ∨ q ∈ V := by simpa [P] using hq
        rcases hqUV with hqU' | hqV'
        · exact hqU hqU'
        · exact hqV hqV'
      have hPsubWerase : P ⊆ W.erase q := by
        rw [Finset.subset_erase]
        exact ⟨hPsubW, hqP⟩
      have hpairP : P ∪ ({x, y} : Finset α) ∈ F := by
        have h := hc (U ∪ ({x, y} : Finset α)) hpairU (V ∪ ({y} : Finset α)) hVy
        have heq : (U ∪ ({x, y} : Finset α)) ∪ (V ∪ ({y} : Finset α)) = P ∪ ({x, y} : Finset α) := by
          ext z
          simp [P, Finset.mem_union, or_assoc, or_left_comm, or_comm]
        rw [heq] at h
        exact h
      have hforced : P ∪ ({x} : Finset α) ∈ F ∧ P ∪ ({y} : Finset α) ∈ F := by
        by_contra hnot
        have hPeq : P = U := hmaxU P hPdisj hUP hpairP hnot
        exact hPne hPeq
      exact Or.inl ⟨P, hPssub, hPdisj, hPsubWerase, hforced.1, hforced.2⟩
    · right
      intro V hVT hVy hVW
      by_contra hnot
      exact hEsc ⟨V, hVT, hVy, hVW, hnot⟩
end D09
namespace D07
theorem maximal_deficient_core_union_closed_and_greatest (F : Finset (Finset α)) (t : α) (S : Finset (Finset α)) (hc : UC F) (hSsub : S ⊆ F.filter (fun A => t ∉ A)) (hSne : S.Nonempty) (hSdef : (F.filter (fun B => t ∈ B ∧ ∃ A ∈ S, A ∩ B = ∅)).card < S.card) (hSmax : ∀ U : Finset (Finset α), S ⊂ U → U ⊆ F.filter (fun A => t ∉ A) → U.card ≤ (F.filter (fun B => t ∈ B ∧ ∃ A ∈ U, A ∩ B = ∅)).card) : (∀ A ∈ S, ∀ C ∈ S, A ∪ C ∈ S) ∧ (∃ U : Finset α, U ∈ S ∧ ∀ A ∈ S, A ⊆ U) := by
    classical
    let N : Finset (Finset α) → Finset (Finset α) :=
      fun U => F.filter (fun B => t ∈ B ∧ ∃ A ∈ U, A ∩ B = ∅)
    have hclosed : ∀ A ∈ S, ∀ C ∈ S, A ∪ C ∈ S := by
      intro A hAS C hCS
      by_contra hnot
      let Q : Finset α := A ∪ C
      let U : Finset (Finset α) := insert Q S
      have hAX : A ∈ F.filter (fun D => t ∉ D) := hSsub hAS
      have hCX : C ∈ F.filter (fun D => t ∉ D) := hSsub hCS
      have hAF : A ∈ F := (Finset.mem_filter.mp hAX).1
      have hCF : C ∈ F := (Finset.mem_filter.mp hCX).1
      have htA : t ∉ A := (Finset.mem_filter.mp hAX).2
      have htC : t ∉ C := (Finset.mem_filter.mp hCX).2
      have hQF : Q ∈ F := by
        dsimp [Q]
        exact hc A hAF C hCF
      have htQ : t ∉ Q := by
        dsimp [Q]
        simp [htA, htC]
      have hQX : Q ∈ F.filter (fun D => t ∉ D) :=
        Finset.mem_filter.mpr ⟨hQF, htQ⟩
      have hUsub : U ⊆ F.filter (fun D => t ∉ D) := by
        dsimp [U]
        rw [Finset.insert_subset_iff]
        exact ⟨hQX, hSsub⟩
      have hQnot : Q ∉ S := by
        simpa [Q] using hnot
      have hSsubU : S ⊂ U := by
        dsimp [U]
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro D hD
          exact Finset.mem_insert_of_mem hD
        · intro heq
          have hQU : Q ∈ insert Q S := by
            rw [Finset.mem_insert]
            exact Or.inl rfl
          rw [← heq] at hQU
          exact hQnot hQU
      have hN : N U = N S := by
        dsimp [N]
        ext B
        constructor
        · intro hB
          rw [Finset.mem_filter] at hB
          rcases hB with ⟨hBF, hBprop⟩
          rcases hBprop with ⟨htB, D, hDU, hdisj⟩
          rw [Finset.mem_filter]
          refine ⟨hBF, htB, ?_⟩
          dsimp [U] at hDU
          rw [Finset.mem_insert] at hDU
          rcases hDU with hDQ | hDS
          · rw [hDQ] at hdisj
            have hAB : A ∩ B = ∅ := by
              ext x
              constructor
              · intro hx
                rw [Finset.mem_inter] at hx
                have hxQ : x ∈ Q ∩ B := by
                  rw [Finset.mem_inter]
                  refine ⟨?_, hx.2⟩
                  dsimp [Q]
                  rw [Finset.mem_union]
                  exact Or.inl hx.1
                rw [hdisj] at hxQ
                simpa using hxQ
              · intro hx
                simp at hx
            exact ⟨A, hAS, hAB⟩
          · exact ⟨D, hDS, hdisj⟩
        · intro hB
          rw [Finset.mem_filter] at hB
          rcases hB with ⟨hBF, hBprop⟩
          rcases hBprop with ⟨htB, D, hDS, hdisj⟩
          rw [Finset.mem_filter]
          refine ⟨hBF, htB, ?_⟩
          dsimp [U]
          exact ⟨D, Finset.mem_insert_of_mem hDS, hdisj⟩
      have hle := hSmax U hSsubU hUsub
      have hleN : U.card ≤ (N U).card := by
        simpa [N] using hle
      have hUcard : U.card = S.card + 1 := by
        dsimp [U]
        simp [hQnot]
      have hSdefN : (N S).card < S.card := by
        simpa [N] using hSdef
      rw [hN, hUcard] at hleN
      omega
    have hgreat : ∃ U : Finset α, U ∈ S ∧ ∀ A ∈ S, A ⊆ U := by
      have hacc : ∀ R : Finset (Finset α), R ⊆ S → ∃ U : Finset α, U ∈ S ∧ ∀ A ∈ R, A ⊆ U := by
        intro R
        induction R using Finset.induction_on with
        | empty =>
            intro hRsub
            rcases hSne with ⟨U, hUS⟩
            refine ⟨U, hUS, ?_⟩
            intro A hA
            simp at hA
        | insert a R ha ih =>
            intro hRsub
            have haS : a ∈ S := hRsub (by simp)
            have hRsubS : R ⊆ S := by
              intro D hD
              exact hRsub (Finset.mem_insert_of_mem hD)
            obtain ⟨U, hUS, hUR⟩ := ih hRsubS
            refine ⟨U ∪ a, hclosed U hUS a haS, ?_⟩
            intro A hA
            rw [Finset.mem_insert] at hA
            rcases hA with hAeq | hAR
            · subst A
              intro x hx
              rw [Finset.mem_union]
              exact Or.inr hx
            · intro x hx
              have hxU : x ∈ U := hUR A hAR hx
              rw [Finset.mem_union]
              exact Or.inl hxU
      exact hacc S (fun A hA => hA)
    exact ⟨hclosed, hgreat⟩
end D07
namespace D02
theorem minimal_cell_intersects_own_trace_skeleton_as_self_or_skeleton (C H : Finset (Finset α)) (U E Q : Finset α) (p : Finset α → α) (hinter : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C) (hU : U ∈ C) (hH : H ⊆ C) (hpriv : ∀ D ∈ H, p D ∈ U ∧ p D ∉ D ∧ ∀ D' ∈ H, D' ≠ D → p D ∈ D') (hE : E ∈ C) (hQ : Q = E ∩ H.image p) (hminimal : ∀ E' ∈ C, E' ⊂ E → ∃ R : Finset α, R ⊆ H.image p ∧ E' = U.filter (fun x => ∀ D ∈ H, p D ∉ R → x ∈ D)) : E ∩ U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D) = U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D) ∨ E ∩ U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D) = E := by
    classical
    have hInter : ∀ J : Finset (Finset α), J ⊆ H →
        U.filter (fun x => ∀ D ∈ J, x ∈ D) ∈ C := by
      intro J
      refine Finset.induction_on J ?_ ?_
      · intro hJ
        have hEq : U.filter (fun x => ∀ D ∈ (∅ : Finset (Finset α)), x ∈ D) = U := by
          ext x
          simp
        rw [hEq]
        exact hU
      · intro D s hDs ih hJ
        have hD : D ∈ H := hJ (by simp)
        have hs : s ⊆ H := by
          intro A hA
          exact hJ (by simp [hA])
        have ihs : U.filter (fun x => ∀ X ∈ s, x ∈ X) ∈ C := ih hs
        have hEq : U.filter (fun x => ∀ X ∈ insert D s, x ∈ X) =
            (U.filter (fun x => ∀ X ∈ s, x ∈ X)) ∩ D := by
          ext x
          constructor
          · intro hx
            rw [Finset.mem_filter] at hx
            rcases hx with ⟨hxU, hxAll⟩
            rw [Finset.mem_inter, Finset.mem_filter]
            refine ⟨⟨hxU, ?_⟩, ?_⟩
            · intro X hXs
              exact hxAll X (by simp [hXs])
            · exact hxAll D (by simp)
          · intro hx
            rw [Finset.mem_inter, Finset.mem_filter] at hx
            rcases hx with ⟨⟨hxU, hxAlls⟩, hxD⟩
            rw [Finset.mem_filter]
            refine ⟨hxU, ?_⟩
            intro X hXins
            rw [Finset.mem_insert] at hXins
            rcases hXins with rfl | hXs
            · exact hxD
            · exact hxAlls X hXs
        rw [hEq]
        exact hinter (U.filter (fun x => ∀ X ∈ s, x ∈ X)) ihs D (hH hD)
    have hTrace : ∀ R : Finset α, R ⊆ H.image p →
        (U.filter (fun x => ∀ D ∈ H, p D ∉ R → x ∈ D)) ∩ H.image p = R := by
      intro R hR
      ext y
      constructor
      · intro hy
        rw [Finset.mem_inter] at hy
        rcases hy with ⟨hyB, hyP⟩
        rw [Finset.mem_filter] at hyB
        rcases hyB with ⟨hyU, hyAll⟩
        rw [Finset.mem_image] at hyP
        rcases hyP with ⟨D, hDH, hDy⟩
        by_contra hyR
        have hpnotR : p D ∉ R := by
          intro hpR
          apply hyR
          rw [← hDy]
          exact hpR
        have hyD : y ∈ D := hyAll D hDH hpnotR
        have hpDmem : p D ∈ D := by
          rw [hDy]
          exact hyD
        exact (hpriv D hDH).2.1 hpDmem
      · intro hyR
        rw [Finset.mem_inter]
        constructor
        · rw [Finset.mem_filter]
          constructor
          · have hyP : y ∈ H.image p := hR hyR
            rw [Finset.mem_image] at hyP
            rcases hyP with ⟨D, hDH, hDy⟩
            rw [← hDy]
            exact (hpriv D hDH).1
          · intro D hDH hpnotR
            have hyP : y ∈ H.image p := hR hyR
            rw [Finset.mem_image] at hyP
            rcases hyP with ⟨D0, hD0H, hD0y⟩
            have hne : D ≠ D0 := by
              intro hEq
              apply hpnotR
              rw [hEq]
              rw [hD0y]
              exact hyR
            have hpD : p D0 ∈ D := (hpriv D0 hD0H).2.2 D hDH hne
            have hyD : y ∈ D := by
              rw [← hD0y]
              exact hpD
            exact hyD
        · exact hR hyR
    have hQsub : Q ⊆ H.image p := by
      rw [hQ]
      exact Finset.inter_subset_right
    have hBQmem : U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D) ∈ C := by
      have hI : (H.filter (fun D => p D ∉ Q)) ⊆ H := by
        intro D hD
        exact (Finset.mem_filter.mp hD).1
      have hmem := hInter (H.filter (fun D => p D ∉ Q)) hI
      have hEq : U.filter (fun x => ∀ D ∈ H.filter (fun D => p D ∉ Q), x ∈ D) =
          U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D) := by
        ext x
        constructor
        · intro hx
          rw [Finset.mem_filter] at hx
          rcases hx with ⟨hxU, hxAll⟩
          rw [Finset.mem_filter]
          refine ⟨hxU, ?_⟩
          intro D hDH hpnotQ
          exact hxAll D (Finset.mem_filter.mpr ⟨hDH, hpnotQ⟩)
        · intro hx
          rw [Finset.mem_filter] at hx
          rcases hx with ⟨hxU, hxAll⟩
          rw [Finset.mem_filter]
          refine ⟨hxU, ?_⟩
          intro D hD
          have hD' := Finset.mem_filter.mp hD
          exact hxAll D hD'.1 hD'.2
      rw [← hEq]
      exact hmem
    by_cases hEqE : E ∩ U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D) = E
    · exact Or.inr hEqE
    · have hproper : E ∩ U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D) ⊂ E := by
        rw [Finset.ssubset_iff_subset_ne]
        exact ⟨Finset.inter_subset_left, hEqE⟩
      have hXmem : E ∩ U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D) ∈ C :=
        hinter E hE (U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D)) hBQmem
      obtain ⟨R, hRP, hXR⟩ :=
        hminimal (E ∩ U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D)) hXmem hproper
      have hXP : (E ∩ U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D)) ∩ H.image p = Q := by
        calc
          (E ∩ U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D)) ∩ H.image p
              = E ∩ ((U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D)) ∩ H.image p) :=
                Finset.inter_assoc E (U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D)) (H.image p)
          _ = E ∩ Q := by rw [hTrace Q hQsub]
          _ = Q := Finset.inter_eq_right.mpr (by rw [hQ]; exact Finset.inter_subset_left)
      have htR : (U.filter (fun x => ∀ D ∈ H, p D ∉ R → x ∈ D)) ∩ H.image p = Q := by
        rw [← hXR]
        exact hXP
      have hRQ : R = Q := by
        rw [← hTrace R hRP]
        exact htR
      have hfinal : E ∩ U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D) =
          U.filter (fun x => ∀ D ∈ H, p D ∉ Q → x ∈ D) := by
        simpa [hXR, hRQ]
      exact Or.inl hfinal
end D02
namespace D05
theorem maximal_p_free_full_trace_predecessor_dichotomy (F : Finset (Finset α)) (T U D0 : Finset α) (p : α) (hc : UC F) (hU : U ∈ F) (hUtrace : U ∩ T = T) (hD0 : D0 ∈ F) (hD0trace : (D0 ∩ T).card = 1) (hpD0 : p ∈ D0) (hpU : p ∉ U) : ∃ W ∈ F, ∃ V ∈ F, W ∩ T = T ∧ V ∩ T = T ∧ U ⊆ V ∧ V ⊂ W ∧ p ∉ V ∧ U ∪ D0 ⊆ W ∧ (∀ Y ∈ F, Y ∩ T = T → W ⊆ Y → Y = W) ∧ ((∀ X ∈ F, X ∩ T = T → V ⊂ X → X ⊂ W → False) ∨ ∃ X ∈ F, X ∩ T = T ∧ V ⊂ X ∧ X ⊂ W ∧ p ∈ X ∧ (∀ Y ∈ F, Y ∩ T = T → X ⊂ Y → Y ⊂ W → False) ∧ (D0 ⊆ X ∨ X ∪ D0 = W)) := by
    have exists_max_card :
        ∀ S : Finset (Finset α), S.Nonempty →
          ∃ M ∈ S, ∀ Y ∈ S, Y.card ≤ M.card := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          intro hS
          simp at hS
      | insert a S hnot ih =>
          intro hS
          by_cases hSne : S.Nonempty
          · rcases ih hSne with ⟨M, hMS, hmax⟩
            by_cases hle : a.card ≤ M.card
            · refine ⟨M, ?_, ?_⟩
              · simp [hMS]
              · intro Y hY
                simp at hY
                rcases hY with rfl | hYS
                · exact hle
                · exact hmax Y hYS
            · refine ⟨a, ?_, ?_⟩
              · simp
              · intro Y hY
                simp at hY
                rcases hY with rfl | hYS
                · exact le_rfl
                · have hYle : Y.card ≤ M.card := hmax Y hYS
                  omega
          · refine ⟨a, ?_, ?_⟩
            · simp
            · intro Y hY
              simp at hY
              rcases hY with rfl | hYS
              · exact le_rfl
              · exact False.elim (hSne ⟨Y, hYS⟩)
    have hUD0 : U ∪ D0 ∈ F := hc U hU D0 hD0
    have hUD0trace : (U ∪ D0) ∩ T = T := by
      apply Finset.Subset.antisymm
      · exact Finset.inter_subset_right
      · intro a ha
        have haUT : a ∈ U ∩ T := by
          rw [hUtrace]
          exact ha
        have haU : a ∈ U := (Finset.mem_inter.mp haUT).1
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haU), ha⟩
    let SW : Finset (Finset α) := F.filter (fun Y => Y ∩ T = T ∧ U ∪ D0 ⊆ Y)
    have hSW : SW.Nonempty := by
      refine ⟨U ∪ D0, ?_⟩
      exact Finset.mem_filter.mpr ⟨hUD0, hUD0trace, by intro a ha; exact ha⟩
    rcases exists_max_card SW hSW with ⟨W, hWmem, hWmaxcard⟩
    rcases Finset.mem_filter.mp hWmem with ⟨hWF, hWtrace, hWcontains⟩
    have hWmax : ∀ Y ∈ F, Y ∩ T = T → W ⊆ Y → Y = W := by
      intro Y hYF hYtrace hWY
      have hYcand : Y ∈ SW := by
        refine Finset.mem_filter.mpr ⟨hYF, hYtrace, ?_⟩
        exact Finset.Subset.trans hWcontains hWY
      have hle : Y.card ≤ W.card := hWmaxcard Y hYcand
      exact (Finset.eq_of_subset_of_card_le hWY hle).symm
    have hUW : U ⊆ W := by
      intro a ha
      exact hWcontains (Finset.mem_union.mpr (Or.inl ha))
    have hpW : p ∈ W := by
      exact hWcontains (Finset.mem_union.mpr (Or.inr hpD0))
    let SV : Finset (Finset α) :=
      F.filter (fun Y => Y ∩ T = T ∧ U ⊆ Y ∧ Y ⊆ W ∧ p ∉ Y)
    have hSV : SV.Nonempty := by
      refine ⟨U, ?_⟩
      refine Finset.mem_filter.mpr ⟨hU, hUtrace, ?_, ?_, ?_⟩
      · intro a ha
        exact ha
      · exact hUW
      · exact hpU
    rcases exists_max_card SV hSV with ⟨V, hVmem, hVmaxcard⟩
    rcases Finset.mem_filter.mp hVmem with ⟨hVF, hVtrace, hUV, hVW, hpV⟩
    have hVsubW : V ⊂ W := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hVW, ?_⟩
      intro hEq
      have hpV' : p ∈ V := by
        rw [hEq]
        exact hpW
      exact hpV hpV'
    have hInterP : ∀ X ∈ F, X ∩ T = T → V ⊂ X → X ⊂ W → p ∈ X := by
      intro X hXF hXtrace hVX hXW
      by_contra hpX
      have hXcand : X ∈ SV := by
        refine Finset.mem_filter.mpr ⟨hXF, hXtrace, ?_, ?_, ?_⟩
        · exact Finset.Subset.trans hUV (Finset.ssubset_iff_subset_ne.mp hVX).1
        · exact (Finset.ssubset_iff_subset_ne.mp hXW).1
        · exact hpX
      have hle : X.card ≤ V.card := hVmaxcard X hXcand
      have hlt : V.card < X.card := Finset.card_lt_card hVX
      omega
    have hdich :
        (∀ X ∈ F, X ∩ T = T → V ⊂ X → X ⊂ W → False) ∨
          ∃ X ∈ F, X ∩ T = T ∧ V ⊂ X ∧ X ⊂ W ∧ p ∈ X ∧
            (∀ Y ∈ F, Y ∩ T = T → X ⊂ Y → Y ⊂ W → False) ∧
            (D0 ⊆ X ∨ X ∪ D0 = W) := by
      by_cases hnone : ∀ X ∈ F, X ∩ T = T → V ⊂ X → X ⊂ W → False
      · exact Or.inl hnone
      · push_neg at hnone
        rcases hnone with ⟨X0, hX0F, hX0trace, hVX0, hX0W⟩
        rcases hX0W with ⟨hX0W, _⟩
        have hpX0 : p ∈ X0 := hInterP X0 hX0F hX0trace hVX0 hX0W
        let SX : Finset (Finset α) :=
          F.filter (fun X => X ∩ T = T ∧ V ⊂ X ∧ X ⊂ W ∧ p ∈ X)
        have hSX : SX.Nonempty := by
          refine ⟨X0, ?_⟩
          exact Finset.mem_filter.mpr ⟨hX0F, hX0trace, hVX0, hX0W, hpX0⟩
        rcases exists_max_card SX hSX with ⟨X, hXmem, hXmaxcard⟩
        rcases Finset.mem_filter.mp hXmem with ⟨hXF, hXtrace, hVX, hXW, hpX⟩
        have hXno : ∀ Y ∈ F, Y ∩ T = T → X ⊂ Y → Y ⊂ W → False := by
          intro Y hYF hYtrace hXY hYW
          have hpY : p ∈ Y :=
            (Finset.ssubset_iff_subset_ne.mp hXY).1 hpX
          have hYcand : Y ∈ SX := by
            refine Finset.mem_filter.mpr ⟨hYF, hYtrace, ?_, hYW, hpY⟩
            exact lt_trans hVX hXY
          have hle : Y.card ≤ X.card := hXmaxcard Y hYcand
          have hlt : X.card < Y.card := Finset.card_lt_card hXY
          omega
        have hD0dich : D0 ⊆ X ∨ X ∪ D0 = W := by
          have hXD0 : X ∪ D0 ∈ F := hc X hXF D0 hD0
          have hXD0trace : (X ∪ D0) ∩ T = T := by
            apply Finset.Subset.antisymm
            · exact Finset.inter_subset_right
            · intro a ha
              have haXT : a ∈ X ∩ T := by
                rw [hXtrace]
                exact ha
              have haX : a ∈ X := (Finset.mem_inter.mp haXT).1
              exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl haX), ha⟩
          have hD0subW : D0 ⊆ W := by
            intro a ha
            exact hWcontains (Finset.mem_union.mpr (Or.inr ha))
          have hXD0subW : X ∪ D0 ⊆ W := by
            apply Finset.union_subset
            · exact (Finset.ssubset_iff_subset_ne.mp hXW).1
            · exact hD0subW
          by_cases hsub : D0 ⊆ X
          · exact Or.inl hsub
          · right
            by_cases hEq : X ∪ D0 = W
            · exact hEq
            · have hXssub : X ⊂ X ∪ D0 := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨?_, ?_⟩
                · intro a ha
                  exact Finset.mem_union.mpr (Or.inl ha)
                · intro hEq2
                  apply hsub
                  intro a ha
                  have ha' : a ∈ X ∪ D0 := Finset.mem_union.mpr (Or.inr ha)
                  rw [← hEq2] at ha'
                  exact ha'
              have hXUssubW : X ∪ D0 ⊂ W := by
                rw [Finset.ssubset_iff_subset_ne]
                exact ⟨hXD0subW, hEq⟩
              exact False.elim (hXno (X ∪ D0) hXD0 hXD0trace hXssub hXUssubW)
        exact Or.inr ⟨X, hXF, hXtrace, hVX, hXW, hpX, hXno, hD0dich⟩
    refine ⟨W, hWF, V, hVF, hWtrace, hVtrace, hUV, hVsubW, hpV, hWcontains, hWmax, hdich⟩
end D05
namespace D07
theorem maximal_deficient_core_greatest_dominates_entire_t_free_fiber (F : Finset (Finset α)) (t : α) (S : Finset (Finset α)) (U : Finset α) (hc : UC F) (hSsub : S ⊆ F.filter (fun B => t ∉ B)) (hSdef : (F.filter (fun B => t ∈ B ∧ ∃ C ∈ S, C ∩ B = ∅)).card < S.card) (hSmax : ∀ R : Finset (Finset α), S ⊂ R → R ⊆ F.filter (fun B => t ∉ B) → R.card ≤ (F.filter (fun B => t ∈ B ∧ ∃ C ∈ R, C ∩ B = ∅)).card) (hU : U ∈ S) (hUg : ∀ B ∈ S, B ⊆ U) : ∀ A, A ∈ F → t ∉ A → A ⊆ U := by
    intro A hAF htA
    by_contra hAU
    have hUF : U ∈ F := (Finset.mem_filter.mp (hSsub hU)).1
    have htU : t ∉ U := (Finset.mem_filter.mp (hSsub hU)).2
    let Q : Finset α := A ∪ U
    have hQF : Q ∈ F := by
      dsimp [Q]
      exact hc A hAF U hUF
    have htQ : t ∉ Q := by
      simp [Q, htA, htU]
    have hA_sub_Q : A ⊆ Q := by
      intro x hx
      dsimp [Q]
      rw [Finset.mem_union]
      exact Or.inl hx
    have hQnotS : Q ∉ S := by
      intro hQS
      exact hAU (Finset.Subset.trans hA_sub_Q (hUg Q hQS))
    have hQX : Q ∈ F.filter (fun B => t ∉ B) :=
      Finset.mem_filter.mpr ⟨hQF, htQ⟩
    let R : Finset (Finset α) := insert Q S
    have hRsub : R ⊆ F.filter (fun B => t ∉ B) :=
      Finset.insert_subset hQX hSsub
    have hSR : S ⊂ R := by
      dsimp [R]
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro D hD
        exact Finset.mem_insert_of_mem hD
      · intro heq
        have hQR : Q ∈ insert Q S := by
          rw [Finset.mem_insert]
          exact Or.inl rfl
        rw [← heq] at hQR
        exact hQnotS hQR
    let N : Finset (Finset α) → Finset (Finset α) :=
      fun X => F.filter (fun B => t ∈ B ∧ ∃ C ∈ X, C ∩ B = ∅)
    have hN : N R = N S := by
      dsimp [N]
      ext B
      constructor
      · intro hB
        rw [Finset.mem_filter] at hB
        rcases hB with ⟨hBF, htB, C, hCR, hdisj⟩
        rw [Finset.mem_filter]
        refine ⟨hBF, htB, ?_⟩
        dsimp [R] at hCR
        rw [Finset.mem_insert] at hCR
        rcases hCR with hCQ | hCS
        · rw [hCQ] at hdisj
          have hUdisj : U ∩ B = ∅ := by
            ext x
            constructor
            · intro hx
              rw [Finset.mem_inter] at hx
              have hxQ : x ∈ Q ∩ B := by
                rw [Finset.mem_inter]
                refine ⟨?_, hx.2⟩
                dsimp [Q]
                rw [Finset.mem_union]
                exact Or.inr hx.1
              rw [hdisj] at hxQ
              simpa using hxQ
            · intro hx
              simp at hx
          exact ⟨U, hU, hUdisj⟩
        · exact ⟨C, hCS, hdisj⟩
      · intro hB
        rw [Finset.mem_filter] at hB
        rcases hB with ⟨hBF, htB, C, hCS, hdisj⟩
        rw [Finset.mem_filter]
        refine ⟨hBF, htB, ?_⟩
        dsimp [R]
        exact ⟨C, Finset.mem_insert_of_mem hCS, hdisj⟩
    have hle : R.card ≤ (N R).card := by
      simpa [N] using hSmax R hSR hRsub
    have hRcard : R.card = S.card + 1 := by
      dsimp [R]
      simp [hQnotS]
    have hNSlt : (N S).card < S.card := by
      simpa [N] using hSdef
    rw [hN, hRcard] at hle
    omega
end D07
namespace D10
theorem global_w_margin_le_positive_collisions_below_max (F : Finset (Finset α)) (T M W : Finset α) (u x w z : α) (hc : UC F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hM : M ∈ F) (huM : u ∈ M) (hMdel : M.erase u ∈ F) (hTM : T ⊆ M) (hMmax : ∀ N ∈ F, u ∈ N → N.erase u ∈ F → T ⊆ N → N ⊆ M) (hW : W ∈ F) (hWtrace : W ∩ T = {w}) : (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A)).card ≤ (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card + (F.filter (fun N => u ∈ N ∧ N.erase u ∈ F ∧ T ⊆ N ∧ (N ⊂ M) ∧ (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card = (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card + 1)).card := by
    classical
    let C : Finset (Finset α) :=
      F.filter (fun A => u ∈ A ∧ A.erase u ∈ F)
    let Cfree : Finset (Finset α) :=
      F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A)
    let Ccont : Finset (Finset α) :=
      F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)
    let I : Finset (Finset α) := C.image (fun A => A ∪ T)
    let fN : Finset α → Finset (Finset α) := fun N =>
      F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)
    let gN : Finset α → Finset (Finset α) := fun N =>
      F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)
    let a : Finset α → ℕ := fun N => (fN N).card
    let b : Finset α → ℕ := fun N => (gN N).card
    let P : Finset α → Prop := fun N => N ⊂ M ∧ a N = b N + 1
    let Pos : Finset (Finset α) :=
      F.filter (fun N => u ∈ N ∧ N.erase u ∈ F ∧ T ⊆ N ∧ N ⊂ M ∧
        (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card =
        (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card + 1)
    change Cfree.card ≤ Ccont.card + Pos.card
    have hdisj_free : (I : Set (Finset α)).PairwiseDisjoint fN := by
      intro N1 hN1 N2 hN2 hne
      change Disjoint (fN N1) (fN N2)
      rw [Finset.disjoint_left]
      intro A hA1 hA2
      dsimp only [fN] at hA1 hA2
      simp only [Finset.mem_filter] at hA1 hA2
      exact hne (hA1.2.2.2.1.symm.trans hA2.2.2.2.1)
    have hdisj_cont : (I : Set (Finset α)).PairwiseDisjoint gN := by
      intro N1 hN1 N2 hN2 hne
      change Disjoint (gN N1) (gN N2)
      rw [Finset.disjoint_left]
      intro A hA1 hA2
      dsimp only [gN] at hA1 hA2
      simp only [Finset.mem_filter] at hA1 hA2
      exact hne (hA1.2.2.2.1.symm.trans hA2.2.2.2.1)
    have hbi_free : I.biUnion fN = Cfree := by
      ext A
      constructor
      · intro hA
        rw [Finset.mem_biUnion] at hA
        rcases hA with ⟨N, hNI, hAf⟩
        dsimp only [fN] at hAf
        simp only [Finset.mem_filter] at hAf
        dsimp only [Cfree]
        rw [Finset.mem_filter]
        exact ⟨hAf.1, hAf.2.1, hAf.2.2.1, hAf.2.2.2.2⟩
      · intro hA
        dsimp only [Cfree] at hA
        simp only [Finset.mem_filter] at hA
        rw [Finset.mem_biUnion]
        refine ⟨A ∪ T, ?_, ?_⟩
        · dsimp only [I]
          rw [Finset.mem_image]
          refine ⟨A, ?_, rfl⟩
          dsimp only [C]
          rw [Finset.mem_filter]
          exact ⟨hA.1, hA.2.1, hA.2.2.1⟩
        · dsimp only [fN]
          rw [Finset.mem_filter]
          exact ⟨hA.1, hA.2.1, hA.2.2.1, rfl, hA.2.2.2⟩
    have hbi_cont : I.biUnion gN = Ccont := by
      ext A
      constructor
      · intro hA
        rw [Finset.mem_biUnion] at hA
        rcases hA with ⟨N, hNI, hAg⟩
        dsimp only [gN] at hAg
        simp only [Finset.mem_filter] at hAg
        dsimp only [Ccont]
        rw [Finset.mem_filter]
        exact ⟨hAg.1, hAg.2.1, hAg.2.2.1, hAg.2.2.2.2⟩
      · intro hA
        dsimp only [Ccont] at hA
        simp only [Finset.mem_filter] at hA
        rw [Finset.mem_biUnion]
        refine ⟨A ∪ T, ?_, ?_⟩
        · dsimp only [I]
          rw [Finset.mem_image]
          refine ⟨A, ?_, rfl⟩
          dsimp only [C]
          rw [Finset.mem_filter]
          exact ⟨hA.1, hA.2.1, hA.2.2.1⟩
        · dsimp only [gN]
          rw [Finset.mem_filter]
          exact ⟨hA.1, hA.2.1, hA.2.2.1, rfl, hA.2.2.2⟩
    have hcard_free : Cfree.card = ∑ N ∈ I, a N := by
      rw [← hbi_free]
      exact Finset.card_biUnion hdisj_free
    have hcard_cont : Ccont.card = ∑ N ∈ I, b N := by
      rw [← hbi_cont]
      exact Finset.card_biUnion hdisj_cont
    have hdata : ∀ N ∈ I, N ∈ F ∧ u ∈ N ∧ N.erase u ∈ F ∧ T ⊆ N ∧ N ⊆ M := by
      intro N hNI
      dsimp only [I] at hNI
      rw [Finset.mem_image] at hNI
      rcases hNI with ⟨A, hAC, hAN⟩
      dsimp only [C] at hAC
      simp only [Finset.mem_filter] at hAC
      rcases hAC with ⟨hAF, hAC2⟩
      rcases hAC2 with ⟨huA, hAdel⟩
      have hNmem : N ∈ F := by
        rw [← hAN]
        exact hc A hAF T hTmem
      have huN : u ∈ N := by
        rw [← hAN]
        exact Finset.mem_union.mpr (Or.inl huA)
      have hEraseEq : (A ∪ T).erase u = A.erase u ∪ T := by
        ext q
        simp only [Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hqu, hqA | hqT⟩
          · exact Or.inl ⟨hqu, hqA⟩
          · exact Or.inr hqT
        · rintro (⟨hqu, hqA⟩ | hqT)
          · exact ⟨hqu, Or.inl hqA⟩
          · refine ⟨?_, Or.inr hqT⟩
            intro hqu
            exact huT (hqu ▸ hqT)
      have hNdel : N.erase u ∈ F := by
        rw [← hAN]
        rw [hEraseEq]
        exact hc (A.erase u) hAdel T hTmem
      have hTN : T ⊆ N := by
        intro q hqT
        rw [← hAN]
        exact Finset.mem_union.mpr (Or.inr hqT)
      have hNM : N ⊆ M := hMmax N hNmem huN hNdel hTN
      exact ⟨hNmem, huN, hNdel, hTN, hNM⟩
    have hfiber_nonempty : ∀ N ∈ I,
        (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N)).Nonempty := by
      intro N hNI
      dsimp only [I] at hNI
      rw [Finset.mem_image] at hNI
      rcases hNI with ⟨A, hAC, hAN⟩
      dsimp only [C] at hAC
      simp only [Finset.mem_filter] at hAC
      rcases hAC with ⟨hAF, hAC2⟩
      rcases hAC2 with ⟨huA, hAdel⟩
      refine ⟨A, ?_⟩
      simp only [Finset.mem_filter]
      exact ⟨hAF, huA, hAdel, hAN⟩
    have hpoint : ∀ N ∈ I, a N ≤ b N + (if P N then 1 else 0) := by
      intro N hNI
      rcases hdata N hNI with ⟨hNmem, huN, hNdel, hTN, hNM⟩
      have hbound : a N ≤ b N + 1 :=
        full_collision_w_free_card_le_w_containing_succ F T N u x w z
          hc hTmem hTset hxw hxz hwz huT hdom (hfiber_nonempty N hNI)
      by_cases hle : a N ≤ b N
      · have hb_le : b N ≤ b N + (if P N then (1 : ℕ) else 0) :=
          Nat.le_add_right _ _
        exact le_trans hle hb_le
      · have heq : a N = b N + 1 := by omega
        have hNMne : N ≠ M := by
          intro hEq
          have hMbound : a M ≤ b M :=
            greatest_full_collision_not_positive_of_singleton_w_row
              F T M W u x w z hc hTmem hTset hxw hxz hwz huT hdom
              hM huM hMdel hTM hMmax hW hWtrace
          have hNMle : a N ≤ b N := by
            rw [hEq]
            exact hMbound
          exact hle hNMle
        have hstrict : N ⊂ M := lt_of_le_of_ne hNM hNMne
        have hPN : P N := ⟨hstrict, heq⟩
        rw [if_pos hPN]
        exact le_of_eq heq
    have hsum_le : ∀ s : Finset (Finset α), s ⊆ I →
        (∑ N ∈ s, a N) ≤
          ∑ N ∈ s, (b N + (if P N then (1 : ℕ) else 0)) := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · intro hs
        simp
      · intro N s hNs ih hs
        have hNI : N ∈ I := hs (by simp)
        have hsI : s ⊆ I := by
          intro X hX
          exact hs (by simp [hX])
        have ih' := ih hsI
        rw [Finset.sum_insert hNs, Finset.sum_insert hNs]
        exact Nat.add_le_add (hpoint N hNI) ih'
    have hsum1 : (∑ N ∈ I, a N) ≤
        ∑ N ∈ I, (b N + (if P N then (1 : ℕ) else 0)) :=
      hsum_le I (fun X hX => hX)
    have hsum_if : (∑ N ∈ I, (if P N then (1 : ℕ) else 0)) =
        (I.filter P).card := by
      rw [← Finset.sum_filter]
      exact (Finset.card_eq_sum_ones (I.filter P)).symm
    have hsum2 : (∑ N ∈ I, (b N + (if P N then (1 : ℕ) else 0))) =
        (∑ N ∈ I, b N) + (I.filter P).card := by
      rw [Finset.sum_add_distrib, hsum_if]
    have hsum_free_le : Cfree.card ≤ Ccont.card + (I.filter P).card := by
      calc Cfree.card = ∑ N ∈ I, a N := hcard_free
        _ ≤ ∑ N ∈ I, (b N + (if P N then (1 : ℕ) else 0)) := hsum1
        _ = (∑ N ∈ I, b N) + (I.filter P).card := hsum2
        _ = Ccont.card + (I.filter P).card := by rw [← hcard_cont]
    have hPsubsetPos : I.filter P ⊆ Pos := by
      intro N hN
      simp only [Finset.mem_filter] at hN
      rcases hN with ⟨hNI, hPN⟩
      dsimp only [P] at hPN
      rcases hPN with ⟨hstrict, heq⟩
      rcases hdata N hNI with ⟨hNmem, huN, hNdel, hTN, hNM⟩
      dsimp only [Pos]
      rw [Finset.mem_filter]
      dsimp only [a, b, fN, gN] at heq
      exact ⟨hNmem, huN, hNdel, hTN, hstrict, heq⟩
    have hposle : (I.filter P).card ≤ Pos.card := Finset.card_le_card hPsubsetPos
    have hright : Ccont.card + (I.filter P).card ≤ Ccont.card + Pos.card := by omega
    exact le_trans hsum_free_le hright
end D10
namespace D09
theorem distinct_maximal_triple_avoiders_force_double_containment (F : Finset (Finset α)) (Ma Mb Mc : Finset α) (a b c : α) (hc : UC F) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hMa : Ma ∈ F) (hMb : Mb ∈ F) (hMc : Mc ∈ F) (haMa : a ∉ Ma) (hbMb : b ∉ Mb) (hcMc : c ∉ Mc) (hmaxa : ∀ A ∈ F, a ∉ A → A ⊆ Ma) (hmaxb : ∀ A ∈ F, b ∉ A → A ⊆ Mb) (hmaxc : ∀ A ∈ F, c ∉ A → A ⊆ Mc) (hMaMb : Ma ≠ Mb) (hMaMc : Ma ≠ Mc) (hMbMc : Mb ≠ Mc) : (b ∈ Ma ∧ c ∈ Ma) ∨ (a ∈ Mb ∧ c ∈ Mb) ∨ (a ∈ Mc ∧ b ∈ Mc) := by
    have h1 : b ∈ Ma ∨ a ∈ Mb := by
      by_contra h
      have hb : b ∉ Ma := fun hb => h (Or.inl hb)
      have ha : a ∉ Mb := fun ha => h (Or.inr ha)
      have hs1 : Ma ⊆ Mb := hmaxb Ma hMa hb
      have hs2 : Mb ⊆ Ma := hmaxa Mb hMb ha
      exact hMaMb (Finset.Subset.antisymm hs1 hs2)
    have h2 : c ∈ Ma ∨ a ∈ Mc := by
      by_contra h
      have hcMa : c ∉ Ma := fun hcMa => h (Or.inl hcMa)
      have haMc : a ∉ Mc := fun haMc => h (Or.inr haMc)
      have hs1 : Ma ⊆ Mc := hmaxc Ma hMa hcMa
      have hs2 : Mc ⊆ Ma := hmaxa Mc hMc haMc
      exact hMaMc (Finset.Subset.antisymm hs1 hs2)
    have h3 : c ∈ Mb ∨ b ∈ Mc := by
      by_contra h
      have hcMb : c ∉ Mb := fun hcMb => h (Or.inl hcMb)
      have hbMc : b ∉ Mc := fun hbMc => h (Or.inr hbMc)
      have hs1 : Mb ⊆ Mc := hmaxc Mb hMb hcMb
      have hs2 : Mc ⊆ Mb := hmaxb Mc hMc hbMc
      exact hMbMc (Finset.Subset.antisymm hs1 hs2)
    by_contra hgoal
    rcases h1 with hbMa | haMb
    · have hcMa : c ∉ Ma := fun hc => hgoal (Or.inl ⟨hbMa, hc⟩)
      have haMc : a ∈ Mc := by
        rcases h2 with hcMa' | haMc
        · exact False.elim (hcMa hcMa')
        · exact haMc
      have hbMc : b ∉ Mc := fun hb => hgoal (Or.inr (Or.inr ⟨haMc, hb⟩))
      have hcMb : c ∈ Mb := by
        rcases h3 with hcMb | hbMc'
        · exact hcMb
        · exact False.elim (hbMc hbMc')
      have haMb : a ∉ Mb := fun ha => hgoal (Or.inr (Or.inl ⟨ha, hcMb⟩))
      have hMaMc : Ma ⊆ Mc := hmaxc Ma hMa hcMa
      have hMcMb : Mc ⊆ Mb := hmaxb Mc hMc hbMc
      have hMbMa : Mb ⊆ Ma := hmaxa Mb hMb haMb
      have hMaMbSub : Ma ⊆ Mb := fun x hx => hMcMb (hMaMc hx)
      exact hMaMb (Finset.Subset.antisymm hMaMbSub hMbMa)
    · have hcMb : c ∉ Mb := fun hc => hgoal (Or.inr (Or.inl ⟨haMb, hc⟩))
      have hbMc : b ∈ Mc := by
        rcases h3 with hcMb' | hbMc
        · exact False.elim (hcMb hcMb')
        · exact hbMc
      have haMc : a ∉ Mc := fun ha => hgoal (Or.inr (Or.inr ⟨ha, hbMc⟩))
      have hcMa : c ∈ Ma := by
        rcases h2 with hcMa | haMc'
        · exact hcMa
        · exact False.elim (haMc haMc')
      have hbMa : b ∉ Ma := fun hb => hgoal (Or.inl ⟨hb, hcMa⟩)
      have hMaMbSub : Ma ⊆ Mb := hmaxb Ma hMa hbMa
      have hMbMcSub : Mb ⊆ Mc := hmaxc Mb hMb hcMb
      have hMcMaSub : Mc ⊆ Ma := hmaxa Mc hMc haMc
      have hMbMaSub : Mb ⊆ Ma := fun x hx => hMcMaSub (hMbMcSub hx)
      exact hMaMb (Finset.Subset.antisymm hMaMbSub hMbMaSub)
end D09
namespace D07
theorem omitted_t_free_row_fresh_neighbors_hit_greatest_core_difference (F : Finset (Finset α)) (t : α) (S : Finset (Finset α)) (A U : Finset α) (hc : UC F) (hSsub : S ⊆ F.filter (fun B => t ∉ B)) (hSdef : (F.filter (fun B => t ∈ B ∧ ∃ C ∈ S, C ∩ B = ∅)).card < S.card) (hSmax : ∀ R : Finset (Finset α), S ⊂ R → R ⊆ F.filter (fun B => t ∉ B) → R.card ≤ (F.filter (fun B => t ∈ B ∧ ∃ C ∈ R, C ∩ B = ∅)).card) (hU : U ∈ S) (hUg : ∀ C ∈ S, C ⊆ U) (hA : A ∈ F) (htA : t ∉ A) (hAnot : A ∉ S) : A ⊂ U ∧ 2 ≤ ((F.filter (fun B => t ∈ B ∧ A ∩ B = ∅)) \ (F.filter (fun B => t ∈ B ∧ ∃ C ∈ S, C ∩ B = ∅))).card ∧ ∀ B ∈ ((F.filter (fun B => t ∈ B ∧ A ∩ B = ∅)) \ (F.filter (fun B => t ∈ B ∧ ∃ C ∈ S, C ∩ B = ∅))), (B ∩ (U \ A)).Nonempty := by
    have hAU : A ⊆ U :=
      maximal_deficient_core_greatest_dominates_entire_t_free_fiber F t S U hc hSsub hSdef hSmax hU hUg A hA htA
    have hAneU : A ≠ U := by
      intro h
      apply hAnot
      rw [h]
      exact hU
    have hAsub : A ⊂ U := by
      rw [Finset.ssubset_iff_subset_ne]
      exact ⟨hAU, hAneU⟩
    let X : Finset (Finset α) := F.filter (fun B => t ∉ B)
    let N : Finset (Finset α) → Finset (Finset α) :=
      fun R => F.filter (fun B => t ∈ B ∧ ∃ C ∈ R, C ∩ B = ∅)
    let M : Finset (Finset α) :=
      F.filter (fun B => t ∈ B ∧ A ∩ B = ∅)
    have hA_X : A ∈ X :=
      Finset.mem_filter.mpr ⟨hA, htA⟩
    have hRsub : ({A} : Finset (Finset α)) ⊆ X \ S := by
      intro C hC
      rw [Finset.mem_singleton] at hC
      rw [hC]
      exact Finset.mem_sdiff.mpr ⟨hA_X, hAnot⟩
    have hRne : ({A} : Finset (Finset α)).Nonempty :=
      ⟨A, by simp⟩
    have hsur : S.card + ({A} : Finset (Finset α)).card ≤
        (N S).card + ((N {A}) \ (N S)).card := by
      simpa [N] using
        maximal_deficient_core_complement_surplus F t S {A} hSsub hSdef hSmax hRsub hRne
    have hNsing : N {A} = M := by
      dsimp [N, M]
      ext B
      simp
    have hsur' : S.card + 1 ≤ (N S).card + (M \ N S).card := by
      rw [hNsing] at hsur
      simpa using hsur
    have hSdefN : (N S).card < S.card := by
      simpa [N] using hSdef
    have hfresh : 2 ≤ (M \ N S).card := by
      omega
    refine ⟨hAsub, ?_, ?_⟩
    · simpa [M, N] using hfresh
    · intro B hB
      have hB' : B ∈ M \ N S := by
        simpa [M, N] using hB
      rw [Finset.mem_sdiff] at hB'
      rcases hB' with ⟨hBM, hBN⟩
      rcases Finset.mem_filter.mp hBM with ⟨hBF, htB, hdisjAB⟩
      have hBU : (B ∩ U).Nonempty := by
        by_contra hnot
        have hdisjUB : U ∩ B = ∅ := by
          ext x
          constructor
          · intro hx
            rw [Finset.mem_inter] at hx
            exact False.elim (hnot ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1⟩⟩)
          · intro hx
            exact False.elim (by simpa using hx)
        have hB_N : B ∈ N S := by
          dsimp [N]
          exact Finset.mem_filter.mpr ⟨hBF, htB, U, hU, hdisjUB⟩
        exact hBN hB_N
      rcases hBU with ⟨x, hxBU⟩
      rw [Finset.mem_inter] at hxBU
      rcases hxBU with ⟨hxB, hxU⟩
      have hxA : x ∉ A := by
        intro hxA
        have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
        rw [hdisjAB] at hxAB
        simpa using hxAB
      have hxUA : x ∈ U \ A := Finset.mem_sdiff.mpr ⟨hxU, hxA⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hxB, hxUA⟩⟩
end D07
namespace D09
theorem ab_coincident_avoiders_force_twin_and_subset_iff (F : Finset (Finset α)) (Ma Mb : Finset α) (a b : α) (ha : a ∉ Ma) (hb : b ∉ Mb) (hmaxa : ∀ A ∈ F, a ∉ A → A ⊆ Ma) (hmaxb : ∀ A ∈ F, b ∉ A → A ⊆ Mb) (hEq : Ma = Mb) : (∀ A ∈ F, a ∈ A ↔ b ∈ A) ∧ (∀ A ∈ F, A ⊆ Ma ↔ (a ∉ A ∧ b ∉ A)) := by
    subst Mb
    constructor
    · intro A hA
      constructor
      · intro haA
        by_contra hbA
        exact ha ((hmaxb A hA hbA) haA)
      · intro hbA
        by_contra haA
        exact hb ((hmaxa A hA haA) hbA)
    · intro A hA
      constructor
      · intro hsub
        exact ⟨fun haA => ha (hsub haA), fun hbA => hb (hsub hbA)⟩
      · intro h
        exact hmaxa A hA h.1
end D09
namespace D10
theorem positive_global_w_margin_forces_positive_fiber_below_greatest_collision (F : Finset (Finset α)) (T M : Finset α) (u x w z : α) (hc : UC F) (hbad : ¬ Winner F) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ F, A.card) ≤ ∑ A ∈ K, A.card) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hno : ∀ v : α, v ∉ T → 2 * freq F v + 1 ≠ F.card) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hM : M ∈ F) (huM : u ∈ M) (hMdel : M.erase u ∈ F) (hTM : T ⊆ M) (hMmax : ∀ N ∈ F, u ∈ N → N.erase u ∈ F → T ⊆ N → N ⊆ M) (hglobalpos : 0 < (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A)).card - (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card) : ∃ N ∈ F, u ∈ N ∧ N.erase u ∈ F ∧ T ⊆ N ∧ N ⊂ M ∧ (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card = (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card + 1 := by
    have hcardT : T.card = 3 := by
      rw [hTset]
      simp [hxw, hxz, hwz]
    have hwT : w ∈ T := by
      rw [hTset]
      simp
    obtain ⟨W, hW, hWtrace, _hWirr, _hWrest⟩ :=
      Frankl.incidence_minimizer_singleton_trace_common_omission F hc hbad hmin T hTmem hcardT hno w hwT
    have hle :=
      Frankl.D10.global_w_margin_le_positive_collisions_below_max F T M W u x w z hc hTmem hTset hxw hxz hwz huT hdom hM huM hMdel hTM hMmax hW hWtrace
    let Pos : Finset (Finset α) :=
      F.filter (fun N =>
        u ∈ N ∧ N.erase u ∈ F ∧ T ⊆ N ∧ N ⊂ M ∧
          (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card =
          (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card + 1)
    change (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A)).card ≤
      (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card + Pos.card at hle
    have hlt :
        (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card <
          (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A)).card :=
      Nat.sub_pos_iff_lt.mp hglobalpos
    have hPosCard : 0 < Pos.card := by
      omega
    obtain ⟨N, hNPos⟩ := Finset.card_pos.mp hPosCard
    have hN := hNPos
    simp only [Pos, Finset.mem_filter] at hN
    rcases hN with ⟨hNF, huN, hNdel, hTN, hNM, heq⟩
    refine ⟨N, hNF, ?_⟩
    exact ⟨huN, hNdel, hTN, hNM, heq⟩
end D10
namespace D02
theorem two_supermember_low_triple_frequency_or_escape (C : Finset (Finset α)) (U T S M N : Finset α) (hC : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C) (hsubU : ∀ A ∈ C, A ⊆ U) (hT3 : T.card = 3) (hS : S = U \ T) (hM : M ∈ C) (hN : N ∈ C) (hSM : S ⊆ M) (hSN : S ⊆ N) (hMmax : ∀ D ∈ C, S ⊆ D → M ⊆ D → D = M) (hNmax : ∀ D ∈ C, S ⊆ D → N ⊆ D → D = N) (hMN : M ≠ N) : (∃ x ∈ T, 2 * freq C x ≤ C.card) ∨ (∃ D ∈ C, ¬ (D ⊆ M) ∧ ¬ (D ⊆ N)) := by
    rcases Frankl.D02.coatom_meet_trace_card_le_one_above_co3 C U T S M N
        hC hsubU hT3 hS hM hN hSM hSN hMmax hNmax hMN with
      ⟨hMNmem, hSMN, htrace, hstrictM, hstrictN⟩
    have hnotM : ¬ (M ∩ T ⊆ (M ∩ N) ∩ T) := by
      intro hrev
      have hsub : (M ∩ N) ∩ T ⊆ M ∩ T :=
        (Finset.ssubset_iff_subset_ne.mp hstrictM).1
      have hne : (M ∩ N) ∩ T ≠ M ∩ T :=
        (Finset.ssubset_iff_subset_ne.mp hstrictM).2
      exact hne (le_antisymm hsub hrev)
    rcases Finset.not_subset.mp hnotM with ⟨a, ha, ha_not⟩
    have haM : a ∈ M := (Finset.mem_inter.mp ha).1
    have haT : a ∈ T := (Finset.mem_inter.mp ha).2
    have haN : a ∉ N := by
      intro haN
      exact ha_not (Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨haM, haN⟩, haT⟩)
    have hnotN : ¬ (N ∩ T ⊆ (M ∩ N) ∩ T) := by
      intro hrev
      have hsub : (M ∩ N) ∩ T ⊆ N ∩ T :=
        (Finset.ssubset_iff_subset_ne.mp hstrictN).1
      have hne : (M ∩ N) ∩ T ≠ N ∩ T :=
        (Finset.ssubset_iff_subset_ne.mp hstrictN).2
      exact hne (le_antisymm hsub hrev)
    rcases Finset.not_subset.mp hnotN with ⟨b, hb, hb_not⟩
    have hbN : b ∈ N := (Finset.mem_inter.mp hb).1
    have hbT : b ∈ T := (Finset.mem_inter.mp hb).2
    have hbM : b ∉ M := by
      intro hbM
      exact hb_not (Finset.mem_inter.mpr
        ⟨Finset.mem_inter.mpr ⟨hbM, hbN⟩, hbT⟩)
    by_cases hlow : ∃ x ∈ T, 2 * freq C x ≤ C.card
    · exact Or.inl hlow
    · right
      by_contra hesc
      have hcover : ∀ D ∈ C, D ⊆ M ∨ D ⊆ N := by
        intro D hD
        by_cases hDM : D ⊆ M
        · exact Or.inl hDM
        · right
          by_contra hDN
          exact hesc ⟨D, hD, hDM, hDN⟩
      let Fa : Finset (Finset α) := C.filter (fun D => a ∈ D)
      let Fb : Finset (Finset α) := C.filter (fun D => b ∈ D)
      have hinter : Fa ∩ Fb = ∅ := by
        ext D
        constructor
        · intro hD
          have hDa : D ∈ Fa := (Finset.mem_inter.mp hD).1
          have hDb : D ∈ Fb := (Finset.mem_inter.mp hD).2
          have hDC : D ∈ C := (Finset.mem_filter.mp hDa).1
          have haD : a ∈ D := (Finset.mem_filter.mp hDa).2
          have hbD : b ∈ D := (Finset.mem_filter.mp hDb).2
          rcases hcover D hDC with hDM | hDN
          · exact (hbM (hDM hbD)).elim
          · exact (haN (hDN haD)).elim
        · intro hD
          have hfalse : False := by
            simpa using hD
          exact hfalse.elim
      have hsubUnion : Fa ∪ Fb ⊆ C := by
        intro D hD
        rcases Finset.mem_union.mp hD with hDa | hDb
        · exact (Finset.mem_filter.mp hDa).1
        · exact (Finset.mem_filter.mp hDb).1
      have hleUnion : (Fa ∪ Fb).card ≤ C.card := Finset.card_le_card hsubUnion
      have hcard := Finset.card_union_add_card_inter Fa Fb
      rw [hinter] at hcard
      simp at hcard
      have hfa : freq C a = Fa.card := rfl
      have hfb : freq C b = Fb.card := rfl
      have hna : C.card < 2 * freq C a := by
        have hnot : ¬ 2 * freq C a ≤ C.card := by
          intro hle
          exact hlow ⟨a, haT, hle⟩
        omega
      have hnb : C.card < 2 * freq C b := by
        have hnot : ¬ 2 * freq C b ≤ C.card := by
          intro hle
          exact hlow ⟨b, hbT, hle⟩
        omega
      omega
end D02
namespace D10
theorem positive_global_margin_yields_exact_three_member_collision_below_max (F : Finset (Finset α)) (T M W : Finset α) (u x w z : α) (hc : UC F) (hTmem : T ∈ F) (hTset : T = {x, w, z}) (hxw : x ≠ w) (hxz : x ≠ z) (hwz : w ≠ z) (huT : u ∉ T) (hdom : ∀ A ∈ F, u ∈ A → x ∈ A) (hM : M ∈ F) (huM : u ∈ M) (hMdel : M.erase u ∈ F) (hTM : T ⊆ M) (hMmax : ∀ N ∈ F, u ∈ N → N.erase u ∈ F → T ⊆ N → N ⊆ M) (hW : W ∈ F) (hWtrace : W ∩ T = {w}) (hglobalpos : 0 < (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A)).card - (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card) : ∃ N : Finset α, N ∈ F ∧ u ∈ N ∧ N.erase u ∈ F ∧ T ⊆ N ∧ N ⊂ M ∧ (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N)) = {N, N.erase w, (N.erase w).erase z} := by
    have hle := Frankl.D10.global_w_margin_le_positive_collisions_below_max F T M W u x w z hc hTmem hTset hxw hxz hwz huT hdom hM huM hMdel hTM hMmax hW hWtrace
    let Pos : Finset (Finset α) :=
      F.filter (fun N =>
        u ∈ N ∧ N.erase u ∈ F ∧ T ⊆ N ∧ N ⊂ M ∧
          (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card =
          (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card + 1)
    change (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A)).card ≤
      (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card + Pos.card at hle
    have hlt :
        (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∈ A)).card <
          (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ w ∉ A)).card :=
      Nat.sub_pos_iff_lt.mp hglobalpos
    have hPosCard : 0 < Pos.card := by
      omega
    obtain ⟨N, hNPos⟩ := Finset.card_pos.mp hPosCard
    simp only [Pos, Finset.mem_filter] at hNPos
    rcases hNPos with ⟨hNF, huN, hNdel, hTN, hNM, heq⟩
    have hloc :
        (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∉ A)).card -
          (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N ∧ w ∈ A)).card = 1 := by
      omega
    have hfiber :
        (F.filter (fun A => u ∈ A ∧ A.erase u ∈ F ∧ A ∪ T = N)) =
          {N, N.erase w, (N.erase w).erase z} :=
      Frankl.D10.positive_local_margin_exact_full_collision_fiber F T N u x w z hc hTmem hTset hxw hxz hwz huT hdom hloc
    refine ⟨N, hNF, huN, hNdel, hTN, hNM, ?_⟩
    exact hfiber
end D10
namespace D07
theorem fresh_neighbor_triple_trace_or_distinct_union_rows (F : Finset (Finset α)) (T : Finset α) (t x : α) (S : Finset (Finset α)) (U A B : Finset α) (hc : UC F) (hT : T ∈ F) (hTcard : T.card = 3) (htT : t ∈ T) (hx : x ∈ U ∩ (T \ {t})) (hSsub : S ⊆ F.filter (fun C => t ∉ C)) (hSdef : (F.filter (fun C => t ∈ C ∧ ∃ D ∈ S, D ∩ C = ∅)).card < S.card) (hSmax : ∀ R : Finset (Finset α), S ⊂ R → R ⊆ F.filter (fun C => t ∉ C) → R.card ≤ (F.filter (fun C => t ∈ C ∧ ∃ D ∈ R, D ∩ C = ∅)).card) (hU : U ∈ S) (hUg : ∀ C ∈ S, C ⊆ U) (hA : A ∈ F) (htA : t ∉ A) (hAnot : A ∉ S) (hB : B ∈ F) (htB : t ∈ B) (hAB : A ∩ B = ∅) (hBfresh : ¬ ∃ C ∈ S, C ∩ B = ∅) : A ∪ B ∈ F ∧ A ∪ T ∈ F ∧ ((x ∈ A ∧ x ∉ B ∧ ∃ y ∈ B ∩ (U \ A), y ≠ x ∧ (2 ≤ (B ∩ T).card ∨ (y ∉ T ∧ A ∪ B ≠ A ∪ T))) ∨ (x ∉ A ∧ x ∈ B ∧ 2 ≤ (B ∩ T).card) ∨ (x ∉ A ∧ x ∉ B ∧ ∃ y ∈ B ∩ (U \ A), y ≠ x ∧ (2 ≤ (B ∩ T).card ∨ (y ∉ T ∧ A ∪ B ≠ A ∪ T)))) := by
    have hD07 := omitted_t_free_row_fresh_neighbors_hit_greatest_core_difference (F := F) (t := t) (S := S) (A := A) (U := U) (hc := hc) (hSsub := hSsub) (hSdef := hSdef) (hSmax := hSmax) (hU := hU) (hUg := hUg) (hA := hA) (htA := htA) (hAnot := hAnot)
    have hABunion : A ∪ B ∈ F := hc A hA B hB
    have hATunion : A ∪ T ∈ F := hc A hA T hT
    have hBfreshmem : B ∈ (F.filter (fun C => t ∈ C ∧ A ∩ C = ∅)) \ (F.filter (fun C => t ∈ C ∧ ∃ D ∈ S, D ∩ C = ∅)) := by
      rw [Finset.mem_sdiff]
      constructor
      · rw [Finset.mem_filter]
        exact ⟨hB, htB, hAB⟩
      · intro hmem
        rw [Finset.mem_filter] at hmem
        rcases hmem with ⟨hBF, htB', hExists⟩
        exact hBfresh hExists
    have hBU : (B ∩ (U \ A)).Nonempty := hD07.2.2 B hBfreshmem
    rcases hBU with ⟨y, hy⟩
    have hy' := Finset.mem_inter.mp hy
    have hyB : y ∈ B := hy'.1
    have hyUA : y ∈ U \ A := hy'.2
    have hyU : y ∈ U := (Finset.mem_sdiff.mp hyUA).1
    have hyNotA : y ∉ A := (Finset.mem_sdiff.mp hyUA).2
    have hxTdiff : x ∈ T \ {t} := (Finset.mem_inter.mp hx).2
    have hxT : x ∈ T := (Finset.mem_sdiff.mp hxTdiff).1
    have hxnotTsing : x ∉ ({t} : Finset α) := (Finset.mem_sdiff.mp hxTdiff).2
    have hxt : x ≠ t := by
      intro h
      apply hxnotTsing
      rw [h]
      simp
    have htU : t ∉ U := by
      have hUf : U ∈ F.filter (fun C => t ∉ C) := hSsub hU
      exact (Finset.mem_filter.mp hUf).2
    have hyt : y ≠ t := by
      intro h
      apply htU
      rw [← h]
      exact hyU
    have hy_alt : 2 ≤ (B ∩ T).card ∨ (y ∉ T ∧ A ∪ B ≠ A ∪ T) := by
      by_cases hcard : 2 ≤ (B ∩ T).card
      · exact Or.inl hcard
      · have hyNotT : y ∉ T := by
          intro hyT
          have hpairsub : ({t, y} : Finset α) ⊆ B ∩ T := by
            intro z hz
            simp at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨htB, htT⟩
            · exact Finset.mem_inter.mpr ⟨hyB, hyT⟩
          have hty : t ≠ y := fun h => hyt h.symm
          have hpaircard : ({t, y} : Finset α).card = 2 := by
            simp [hty]
          have hge : 2 ≤ (B ∩ T).card := by
            calc
              2 = ({t, y} : Finset α).card := hpaircard.symm
              _ ≤ (B ∩ T).card := Finset.card_le_card hpairsub
          exact hcard hge
        have hneq : A ∪ B ≠ A ∪ T := by
          intro hEq
          have hyAB : y ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hyB)
          rw [hEq] at hyAB
          rw [Finset.mem_union] at hyAB
          rcases hyAB with hyA | hyT
          · exact hyNotA hyA
          · exact hyNotT hyT
        exact Or.inr ⟨hyNotT, hneq⟩
    refine ⟨hABunion, hATunion, ?_⟩
    by_cases hxA : x ∈ A
    · have hxnotB : x ∉ B := by
        intro hxB
        have hxint : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
        rw [hAB] at hxint
        simpa using hxint
      have hyx : y ≠ x := by
        intro h
        apply hxnotB
        rw [h] at hyB
        exact hyB
      exact Or.inl ⟨hxA, hxnotB, y, hy, hyx, hy_alt⟩
    · by_cases hxB : x ∈ B
      · have hpairsub : ({t, x} : Finset α) ⊆ B ∩ T := by
          intro z hz
          simp at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨htB, htT⟩
          · exact Finset.mem_inter.mpr ⟨hxB, hxT⟩
        have htx : t ≠ x := fun h => hxt h.symm
        have hpaircard : ({t, x} : Finset α).card = 2 := by
          simp [htx]
        have hcard2 : 2 ≤ (B ∩ T).card := by
          calc
            2 = ({t, x} : Finset α).card := hpaircard.symm
            _ ≤ (B ∩ T).card := Finset.card_le_card hpairsub
        exact Or.inr (Or.inl ⟨hxA, hxB, hcard2⟩)
      · have hyx : y ≠ x := by
          intro h
          apply hxB
          rw [h] at hyB
          exact hyB
        exact Or.inr (Or.inr ⟨hxA, hxB, y, hy, hyx, hy_alt⟩)
end D07
namespace D06
theorem maximal_triple_avoider_chain_forces_ordered_trace_support (F : Finset (Finset α)) (T Ma Mb Mc : Finset α) (a b c : α) (hc : UC F) (hT : T ∈ F) (hTset : T = {a, b, c}) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hMa : Ma ∈ F) (hMb : Mb ∈ F) (hMc : Mc ∈ F) (haMa : a ∉ Ma) (hbMb : b ∉ Mb) (hcMc : c ∉ Mc) (hmaxa : ∀ A ∈ F, a ∉ A → A ⊆ Ma) (hmaxb : ∀ A ∈ F, b ∉ A → A ⊆ Mb) (hmaxc : ∀ A ∈ F, c ∉ A → A ⊆ Mc) (hchainab : Ma ⊂ Mb) (hchainbc : Mb ⊂ Mc) : ∀ A ∈ F, A ∩ T = ∅ ∨ A ∩ T = {a} ∨ A ∩ T = {a, b} ∨ T ⊆ A := by
    intro A hA
    have hMaMb : Ma ⊆ Mb := (Finset.ssubset_iff_subset_ne.mp hchainab).1
    have hMbMc : Mb ⊆ Mc := (Finset.ssubset_iff_subset_ne.mp hchainbc).1
    have hcMb : c ∉ Mb := fun h => hcMc (hMbMc h)
    have hbMa : b ∉ Ma := fun h => hbMb (hMaMb h)
    have hcMa : c ∉ Ma := fun h => hcMb (hMaMb h)
    have haMb : a ∈ Mb := by
      by_contra h
      have hMbMa : Mb ⊆ Ma := hmaxa Mb hMb h
      have hEq : Ma = Mb := Finset.Subset.antisymm hMaMb hMbMa
      exact (Finset.ssubset_iff_subset_ne.mp hchainab).2 hEq
    have haMc : a ∈ Mc := hMbMc haMb
    have hbMc : b ∈ Mc := by
      by_contra h
      have hMcMb : Mc ⊆ Mb := hmaxb Mc hMc h
      have hEq : Mb = Mc := Finset.Subset.antisymm hMbMc hMcMb
      exact (Finset.ssubset_iff_subset_ne.mp hchainbc).2 hEq
    by_cases haA : a ∈ A
    · by_cases hbA : b ∈ A
      · by_cases hcA : c ∈ A
        · right
          right
          right
          intro x hx
          simp [hTset] at hx
          rcases hx with hxa | hxb | hxc
          · rw [hxa]
            exact haA
          · rw [hxb]
            exact hbA
          · rw [hxc]
            exact hcA
        · right
          right
          left
          have hAmc : A ⊆ Mc := hmaxc A hA hcA
          apply Finset.ext
          intro x
          constructor
          · intro hx
            have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
            have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
            have hxMc : x ∈ Mc := hAmc hxA
            simp [hTset] at hxT
            rcases hxT with hxa | hxb | hxc
            · simpa [hxa]
            · simpa [hxb]
            · rw [hxc] at hxMc
              exact False.elim (hcMc hxMc)
          · intro hx
            have hxab : x = a ∨ x = b := by
              simpa using hx
            rcases hxab with hxa | hxb
            · rw [hxa]
              exact Finset.mem_inter.mpr ⟨haA, by simp [hTset]⟩
            · rw [hxb]
              exact Finset.mem_inter.mpr ⟨hbA, by simp [hTset]⟩
      · right
        left
        have hAmb : A ⊆ Mb := hmaxb A hA hbA
        apply Finset.ext
        intro x
        constructor
        · intro hx
          have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
          have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
          have hxMb : x ∈ Mb := hAmb hxA
          simp [hTset] at hxT
          rcases hxT with hxa | hxb | hxc
          · simpa [hxa]
          · rw [hxb] at hxMb
            exact False.elim (hbMb hxMb)
          · rw [hxc] at hxMb
            exact False.elim (hcMb hxMb)
        · intro hx
          have hxa : x = a := by
            simpa using hx
          rw [hxa]
          exact Finset.mem_inter.mpr ⟨haA, by simp [hTset]⟩
    · left
      have hAma : A ⊆ Ma := hmaxa A hA haA
      apply Finset.ext
      intro x
      constructor
      · intro hx
        have hxA : x ∈ A := (Finset.mem_inter.mp hx).1
        have hxT : x ∈ T := (Finset.mem_inter.mp hx).2
        have hxMa : x ∈ Ma := hAma hxA
        simp [hTset] at hxT
        rcases hxT with hxa | hxb | hxc
        · rw [hxa] at hxMa
          exact False.elim (haMa hxMa)
        · rw [hxb] at hxMa
          exact False.elim (hbMa hxMa)
        · rw [hxc] at hxMa
          exact False.elim (hcMa hxMa)
      · intro hx
        have hempty : ¬ x ∈ (∅ : Finset α) := by simp
        exact False.elim (hempty hx)
end D06
end Frankl


#print axioms Frankl.D10.erasable_split_member_eq_double_deletion
#check Frankl.D10.erasable_split_member_eq_double_deletion

#print axioms Frankl.D06.two_cycle_unit_gap_trace_dichotomy
#check Frankl.D06.two_cycle_unit_gap_trace_dichotomy

#print axioms Frankl.D05.complementary_singleton_union_collision_splits_full_trace_or_hits_pair_union
#check Frankl.D05.complementary_singleton_union_collision_splits_full_trace_or_hits_pair_union

#print axioms Frankl.D08.singleton_supports_join_to_unique_pair_supports
#check Frankl.D08.singleton_supports_join_to_unique_pair_supports

#print axioms Frankl.D02.maximal_private_point_dual_degree_sum_bound
#check Frankl.D02.maximal_private_point_dual_degree_sum_bound

#print axioms Frankl.D09.maximal_pair_absorber_blocks_singleton_trace_extensions
#check Frankl.D09.maximal_pair_absorber_blocks_singleton_trace_extensions

#print axioms Frankl.D10.irreducible_singleton_generator_removal_makes_w_z_abundant
#check Frankl.D10.irreducible_singleton_generator_removal_makes_w_z_abundant

#print axioms Frankl.D02.cofinal_private_cover_contains_triple_frequency_sum
#check Frankl.D02.cofinal_private_cover_contains_triple_frequency_sum

#print axioms Frankl.D05.maximal_complementary_collision_preserves_u_and_descends_to_erasure
#check Frankl.D05.maximal_complementary_collision_preserves_u_and_descends_to_erasure

#print axioms Frankl.D09.pair_absorber_strict_split_or_private_point
#check Frankl.D09.pair_absorber_strict_split_or_private_point

#print axioms Frankl.D08.third_singleton_over_pair_absorber_forces_pair_trace_extensions
#check Frankl.D08.third_singleton_over_pair_absorber_forces_pair_trace_extensions

#print axioms Frankl.D10.nonerasable_singleton_generator_is_not_u_erasable
#check Frankl.D10.nonerasable_singleton_generator_is_not_u_erasable

#print axioms Frankl.D06.first_branch_maximal_c_avoider_unit_extension
#check Frankl.D06.first_branch_maximal_c_avoider_unit_extension

#print axioms Frankl.D03.private_pair_point_singleton_union_dichotomy
#check Frankl.D03.private_pair_point_singleton_union_dichotomy

#print axioms Frankl.D02.dual_helly_private_outside_triple_collapses_below_coatom
#check Frankl.D02.dual_helly_private_outside_triple_collapses_below_coatom

#print axioms Frankl.D09.singleton_trace_variation_common_to_other_singleton_fibers
#check Frankl.D09.singleton_trace_variation_common_to_other_singleton_fibers

#print axioms Frankl.D08.maximal_pair_absorber_join_or_pair_submember_or_private_point
#check Frankl.D08.maximal_pair_absorber_join_or_pair_submember_or_private_point

#print axioms Frankl.D01.cyclic_pointwise_trace_containment_under_pair_trace_absence
#check Frankl.D01.cyclic_pointwise_trace_containment_under_pair_trace_absence

#print axioms Frankl.D07.no_proper_hall_obstruction_forces_two_disjoint_neighbors
#check Frankl.D07.no_proper_hall_obstruction_forces_two_disjoint_neighbors

#print axioms Frankl.D10.nonerasable_singleton_generator_rank_and_strict_double_deletion
#check Frankl.D10.nonerasable_singleton_generator_rank_and_strict_double_deletion

#print axioms Frankl.D04.distinct_singleton_traces_force_pair_trace_at_max_row
#check Frankl.D04.distinct_singleton_traces_force_pair_trace_at_max_row

#print axioms Frankl.D06.c_free_union_d_collision_yields_c_join_dichotomy
#check Frankl.D06.c_free_union_d_collision_yields_c_join_dichotomy

#print axioms Frankl.D03.private_confinement_forces_c_avoider_absorber_and_frequency_relation
#check Frankl.D03.private_confinement_forces_c_avoider_absorber_and_frequency_relation

#print axioms Frankl.D02.co3_unique_private_cover_trace_subset
#check Frankl.D02.co3_unique_private_cover_trace_subset

#print axioms Frankl.D01.coincident_singleton_pair_unions_dual_pair_absorber_dichotomy
#check Frankl.D01.coincident_singleton_pair_unions_dual_pair_absorber_dichotomy

#print axioms Frankl.D05.minimal_upper_triple_member_unique_complementary_cross_union
#check Frankl.D05.minimal_upper_triple_member_unique_complementary_cross_union

#print axioms Frankl.D08.maximal_pair_trace_submember_absorbs_singleton_joins
#check Frankl.D08.maximal_pair_trace_submember_absorbs_singleton_joins

#print axioms Frankl.D10.nonerasable_split_z_member_erasure_missing_below_double_deletion
#check Frankl.D10.nonerasable_split_z_member_erasure_missing_below_double_deletion

#print axioms Frankl.D02.trace_cover_full_member_and_unique_private_miss_bound
#check Frankl.D02.trace_cover_full_member_and_unique_private_miss_bound

#print axioms Frankl.D01.third_pair_absorber_common_union_or_full_trace_growth
#check Frankl.D01.third_pair_absorber_common_union_or_full_trace_growth

#print axioms Frankl.D05.maximal_complementary_collision_singleton_overlap_forces_unit_full_trace_gap
#check Frankl.D05.maximal_complementary_collision_singleton_overlap_forces_unit_full_trace_gap

#print axioms Frankl.D08.pair_trace_cover_charges_subtrace_member_to_block
#check Frankl.D08.pair_trace_cover_charges_subtrace_member_to_block

#print axioms Frankl.D03.confinement_c_free_union_image_intersection_bound
#check Frankl.D03.confinement_c_free_union_image_intersection_bound

#print axioms Frankl.D09.triple_full_trace_multiplicity_or_common_outside_part
#check Frankl.D09.triple_full_trace_multiplicity_or_common_outside_part

#print axioms Frankl.D06.maximal_c_avoider_pair_subrow_singleton_absorption_or_strict_c_gap
#check Frankl.D06.maximal_c_avoider_pair_subrow_singleton_absorption_or_strict_c_gap

#print axioms Frankl.D10.nonerasable_z_split_member_has_strict_full_trace_factor_below_M
#check Frankl.D10.nonerasable_z_split_member_has_strict_full_trace_factor_below_M

#print axioms Frankl.D08.maximal_pair_block_splits_singleton_supports_into_collapse_or_full_cover
#check Frankl.D08.maximal_pair_block_splits_singleton_supports_into_collapse_or_full_cover

#print axioms Frankl.D03.independent_union_trace_complement_pair_bound
#check Frankl.D03.independent_union_trace_complement_pair_bound

#print axioms Frankl.D10.singleton_and_z_split_join_erasure_forces_maximal_union
#check Frankl.D10.singleton_and_z_split_join_erasure_forces_maximal_union

#print axioms Frankl.D09.absent_pair_trace_forces_three_full_trace_members
#check Frankl.D09.absent_pair_trace_forces_three_full_trace_members

#print axioms Frankl.D07.exists_minimal_deficient_disjointness_core_with_double_preimages
#check Frankl.D07.exists_minimal_deficient_disjointness_core_with_double_preimages

#print axioms Frankl.D08.full_cover_pair_block_yields_singleton_trace_match_or_full_trace_reduction
#check Frankl.D08.full_cover_pair_block_yields_singleton_trace_match_or_full_trace_reduction

#print axioms Frankl.D08.strict_pair_cover_fiber_over_Q_charged_to_singleton_b
#check Frankl.D08.strict_pair_cover_fiber_over_Q_charged_to_singleton_b

#print axioms Frankl.D09.absent_pair_incomparable_absorbers_full_trace_multiplicity
#check Frankl.D09.absent_pair_incomparable_absorbers_full_trace_multiplicity

#print axioms Frankl.D02.unique_full_private_trace_dichotomy
#check Frankl.D02.unique_full_private_trace_dichotomy

#print axioms Frankl.D03.no_winner_triple_forces_global_x_free_absorber_and_frequency_dominance
#check Frankl.D03.no_winner_triple_forces_global_x_free_absorber_and_frequency_dominance

#print axioms Frankl.D06.pair_trace_subrow_triple_trace_support_or_avoider_gap
#check Frankl.D06.pair_trace_subrow_triple_trace_support_or_avoider_gap

#print axioms Frankl.D05.no_intermediate_full_trace_collision_forces_equal_outside_and_unique_preimage
#check Frankl.D05.no_intermediate_full_trace_collision_forces_equal_outside_and_unique_preimage

#print axioms Frankl.D09.outside_point_above_comparable_pair_absorbers_occurs_only_in_full_trace
#check Frankl.D09.outside_point_above_comparable_pair_absorbers_occurs_only_in_full_trace

#print axioms Frankl.D07.minimal_hall_core_translated_row_has_no_unique_preimage
#check Frankl.D07.minimal_hall_core_translated_row_has_no_unique_preimage

#print axioms Frankl.D10.positive_local_w_margin_forces_double_deletion_chain
#check Frankl.D10.positive_local_w_margin_forces_double_deletion_chain

#print axioms Frankl.D05.minimal_full_trace_pair_split_singletons_share_outside
#check Frankl.D05.minimal_full_trace_pair_split_singletons_share_outside

#print axioms Frankl.D03.absorber_omission_pair_split
#check Frankl.D03.absorber_omission_pair_split

#print axioms Frankl.D06.four_trace_abundance_or_empty_trace_c_unit_gap
#check Frankl.D06.four_trace_abundance_or_empty_trace_c_unit_gap

#print axioms Frankl.D01.two_generator_join_excess_point_full_support_only
#check Frankl.D01.two_generator_join_excess_point_full_support_only

#print axioms Frankl.D03.confined_x_omission_absorber_outside_split
#check Frankl.D03.confined_x_omission_absorber_outside_split

#print axioms Frankl.D10.positive_local_margin_forces_point_outside_triple_and_u
#check Frankl.D10.positive_local_margin_forces_point_outside_triple_and_u

#print axioms Frankl.D04.trace_fiber_singleton_le_pairs_succ
#check Frankl.D04.trace_fiber_singleton_le_pairs_succ

#print axioms Frankl.D05.three_pair_trace_absorbers_above_minimal_full_trace
#check Frankl.D05.three_pair_trace_absorbers_above_minimal_full_trace

#print axioms Frankl.D10.positive_margin_collision_w_subset_contains_z
#check Frankl.D10.positive_margin_collision_w_subset_contains_z

#print axioms Frankl.D08.join_defect_canonicalizes_singleton_support_collisions
#check Frankl.D08.join_defect_canonicalizes_singleton_support_collisions

#print axioms Frankl.D01.pair_join_maximal_fiber_excess_dichotomy
#check Frankl.D01.pair_join_maximal_fiber_excess_dichotomy

#print axioms Frankl.D07.maximal_deficient_core_complement_surplus
#check Frankl.D07.maximal_deficient_core_complement_surplus

#print axioms Frankl.D10.w_free_collision_member_is_double_deletion_candidate
#check Frankl.D10.w_free_collision_member_is_double_deletion_candidate

#print axioms Frankl.D03.minimal_pair_trace_cross_collision_or_intermediate_full_trace
#check Frankl.D03.minimal_pair_trace_cross_collision_or_intermediate_full_trace

#print axioms Frankl.D01.pair_join_excess_selects_pairwise_third_support_or_proper_join
#check Frankl.D01.pair_join_excess_selects_pairwise_third_support_or_proper_join

#print axioms Frankl.D10.positive_margin_collision_fiber_member_classification
#check Frankl.D10.positive_margin_collision_fiber_member_classification

#print axioms Frankl.D08.maximal_dy_free_unit_extension_v_only_at_triple_fiber_top
#check Frankl.D08.maximal_dy_free_unit_extension_v_only_at_triple_fiber_top

#print axioms Frankl.D05.maximal_full_trace_point_location_among_three_pair_absorbers
#check Frankl.D05.maximal_full_trace_point_location_among_three_pair_absorbers

#print axioms Frankl.D06.two_cycle_forces_common_and_third_avoider_trace_pair
#check Frankl.D06.two_cycle_forces_common_and_third_avoider_trace_pair

#print axioms Frankl.D10.positive_local_margin_exact_full_collision_fiber
#check Frankl.D10.positive_local_margin_exact_full_collision_fiber

#print axioms Frankl.D05.singleton_point_in_3105_hits_pair_absorber
#check Frankl.D05.singleton_point_in_3105_hits_pair_absorber

#print axioms Frankl.D01.maximal_proper_occurring_supports_pairwise_join
#check Frankl.D01.maximal_proper_occurring_supports_pairwise_join

#print axioms Frankl.D02.co_three_helly_core_prunes_original_private_points
#check Frankl.D02.co_three_helly_core_prunes_original_private_points

#print axioms Frankl.D03.no_intermediate_full_trace_collision_classifies_c_free_members
#check Frankl.D03.no_intermediate_full_trace_collision_classifies_c_free_members

#print axioms Frankl.D10.full_collision_w_free_card_le_w_containing_succ
#check Frankl.D10.full_collision_w_free_card_le_w_containing_succ

#print axioms Frankl.D09.maximal_unforced_pair_confines_escaping_singleton_fibers
#check Frankl.D09.maximal_unforced_pair_confines_escaping_singleton_fibers

#print axioms Frankl.D05.maximal_proper_full_trace_witness_union_eq_maximal
#check Frankl.D05.maximal_proper_full_trace_witness_union_eq_maximal

#print axioms Frankl.D10.greatest_full_collision_not_positive_of_singleton_w_row
#check Frankl.D10.greatest_full_collision_not_positive_of_singleton_w_row

#print axioms Frankl.D09.maximal_unforced_pair_pointwise_forced_extension_or_escaping_containment
#check Frankl.D09.maximal_unforced_pair_pointwise_forced_extension_or_escaping_containment

#print axioms Frankl.D07.maximal_deficient_core_union_closed_and_greatest
#check Frankl.D07.maximal_deficient_core_union_closed_and_greatest

#print axioms Frankl.D02.minimal_cell_intersects_own_trace_skeleton_as_self_or_skeleton
#check Frankl.D02.minimal_cell_intersects_own_trace_skeleton_as_self_or_skeleton

#print axioms Frankl.D05.maximal_p_free_full_trace_predecessor_dichotomy
#check Frankl.D05.maximal_p_free_full_trace_predecessor_dichotomy

#print axioms Frankl.D07.maximal_deficient_core_greatest_dominates_entire_t_free_fiber
#check Frankl.D07.maximal_deficient_core_greatest_dominates_entire_t_free_fiber

#print axioms Frankl.D10.global_w_margin_le_positive_collisions_below_max
#check Frankl.D10.global_w_margin_le_positive_collisions_below_max

#print axioms Frankl.D09.distinct_maximal_triple_avoiders_force_double_containment
#check Frankl.D09.distinct_maximal_triple_avoiders_force_double_containment

#print axioms Frankl.D07.omitted_t_free_row_fresh_neighbors_hit_greatest_core_difference
#check Frankl.D07.omitted_t_free_row_fresh_neighbors_hit_greatest_core_difference

#print axioms Frankl.D09.ab_coincident_avoiders_force_twin_and_subset_iff
#check Frankl.D09.ab_coincident_avoiders_force_twin_and_subset_iff

#print axioms Frankl.D10.positive_global_w_margin_forces_positive_fiber_below_greatest_collision
#check Frankl.D10.positive_global_w_margin_forces_positive_fiber_below_greatest_collision

#print axioms Frankl.D02.two_supermember_low_triple_frequency_or_escape
#check Frankl.D02.two_supermember_low_triple_frequency_or_escape

#print axioms Frankl.D10.positive_global_margin_yields_exact_three_member_collision_below_max
#check Frankl.D10.positive_global_margin_yields_exact_three_member_collision_below_max

#print axioms Frankl.D07.fresh_neighbor_triple_trace_or_distinct_union_rows
#check Frankl.D07.fresh_neighbor_triple_trace_or_distinct_union_rows

#print axioms Frankl.D06.maximal_triple_avoider_chain_forces_ordered_trace_support
#check Frankl.D06.maximal_triple_avoider_chain_forces_ordered_trace_support
