-- Copyright 2026 Khmura Ivan. SPDX-License-Identifier: Apache-2.0
import AuditCE
open Finset
namespace Frankl.Literature.LongAudit

-- Specialize the table C argument in V3Frozen and keep the scalar bound
-- before rounding. For zero shadow density use the smaller early E cap.
theorem tableC_five_over_thirty_six : Covered (7 / 3) (1 / 3) 0 (5 / 36) := by
    have hF : ∀ d j : ℕ, F d j =
        ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2 := fun _ _ => rfl
    have hB : ∀ d j : ℕ, B d j = d * j - 2 * F d j := fun _ _ => rfl
    obtain ⟨_, hQuarter, hHalf, hRatio, _, _⟩ :=
      long_dyadic_boundary_quarter_identities_and_c_e_ratios F B hF hB
    have cRange (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 3) :
        0 ≤ 2 * u / (1 - u) ∧ 2 * u / (1 - u) ≤ 1 := by
      have hPos : 0 < 1 - u := by linarith
      exact ⟨div_nonneg (by linarith) hPos.le, (div_le_iff₀ hPos).mpr (by linarith)⟩
    have capAll (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 3) :
        Cap (7 / 3) u (2 * u / (1 - u)) (5 / 36) := by
      intro d T S x m hT hX hMass hm hAllCuts
      let D : ℝ := (2 : ℝ) ^ d
      let z (j : ℕ) : ℝ := (j : ℝ) / D
      let phi (j : ℕ) : ℝ := (B d j : ℝ) / D
      let defect (j : ℕ) : ℝ := phi j - 2 * z j
      let U (i : ℕ) : ℝ := defect (m i)
      let R : ℝ := (∑ i ∈ Finset.range T, x i) - x 0 - x 1
      let c : ℝ := 2 * u / (1 - u)
      let A (l j : ℕ) : ℝ :=
        ((7 / 3 : ℝ) + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
          (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
      let Ecut (l j : ℕ) : ℝ := if l ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0
      have hD : 0 < D := pow_pos (by norm_num) d
      have hz0 (j : ℕ) : 0 ≤ z j := div_nonneg (Nat.cast_nonneg _) hD.le
      have hZ (i : ℕ) (hi : i < T) : z (m i) = ∑ r ∈ Finset.range (i + 1), x r := (hm i hi).2
      have hzLe (i : ℕ) (hi : i < T) : z (m i) ≤ u := by
        change (m i : ℝ) / (2 : ℝ) ^ d ≤ u
        rw [(hm i hi).2]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hi))
          (fun r hr _ => hX r (Finset.mem_range.mp hr))).trans hMass
      obtain ⟨hMinor, hTwice⟩ := long_folded_profile_minorizes_dyadic_boundary F B hF hB
      have hU (i : ℕ) (hi : i < T) : 0 ≤ U i := by
        exact sub_nonneg.mpr ((hTwice 0 (z (m i)) (hz0 (m i)) ((hzLe i hi).trans hu)).trans
          (hMinor 0 d (m i) (hm i hi).1))
      have hFourDensity (j : ℕ) : z (4 * j) = 4 * z j := by
        unfold z
        push_cast
        ring
      have hDefQuarter (j : ℕ) (hj : z j ≤ 1 / 6) : 4 * defect j = phi (4 * j) := by
        have hj' : z j ≤ 1 / 4 := hj.trans (by norm_num)
        have hmReal : (j : ℝ) ≤ (1 / 4 : ℝ) * D := (div_le_iff₀ hD).mp hj'
        have hMul : 4 * (j : ℝ) ≤ D := by linarith
        change (4 : ℝ) * (j : ℝ) ≤ (2 : ℝ) ^ d at hMul
        have hmNat : 4 * j ≤ 2 ^ d := by exact_mod_cast hMul
        have hRaw : 4 * (B d j : ℝ) = 8 * (j : ℝ) + (B d (4 * j) : ℝ) := by
          exact_mod_cast hQuarter d j hmNat
        unfold defect phi z
        calc
          _ = (4 * (B d j : ℝ) - 8 * (j : ℝ)) / D := by ring
          _ = _ := by rw [hRaw]; ring
      have hSlope (j : ℕ) (hj : z j ≤ 1 / 6) : z j ≤ defect j := by
        have h := (long_dyadic_boundary_three_and_nine_fourths_small_density_bounds F B hF hB d j).1 hj
        change 3 * z j ≤ phi j at h
        unfold defect
        linarith
      have hSmall (j : ℕ) (hj : z j ≤ 1 / 24) : 3 * z j ≤ defect j := by
        have hq := hDefQuarter j (hj.trans (by norm_num))
        have h4 : z (4 * j) ≤ 1 / 6 := by rw [hFourDensity]; linarith
        have h := (long_dyadic_boundary_three_and_nine_fourths_small_density_bounds F B hF hB d (4 * j)).1 h4
        change 3 * z (4 * j) ≤ phi (4 * j) at h
        rw [hFourDensity] at h
        linarith only [hq, h]
      have hMiddle (j : ℕ) (hj0 : 1 / 24 ≤ z j) (hj1 : z j ≤ 1 / 6) : 1 / 8 ≤ defect j := by
        have hLo : 1 / 6 ≤ z (4 * j) := by rw [hFourDensity]; linarith
        have hHi : z (4 * j) ≤ 5 / 6 := by rw [hFourDensity]; linarith
        have h : (1 / 2 : ℝ) ≤ phi (4 * j) := hHalf d (4 * j) hLo hHi
        linarith only [h, hDefQuarter j hj1]
      have hLarge (i : ℕ) (hi : i < T) (hiLow : 1 / 6 ≤ z (m i)) :
          1 / 2 ≤ U i + 2 * z (m i) := by
        have hiHigh : z (m i) ≤ 5 / 6 := (hzLe i hi).trans (hu.trans (by norm_num))
        have h : (1 / 2 : ℝ) ≤ phi (m i) := hHalf d (m i) hiLow hiHigh
        unfold U defect
        linarith
      have h0 : 0 < T := by omega
      have h1 : 1 < T := by omega
      have hzFirst : z (m 0) = x 0 := by simpa [Finset.sum_range_succ] using hZ 0 h0
      have hzSecond : z (m 1) = x 0 + x 1 := by simpa [Finset.sum_range_succ] using hZ 1 h1
      have hSubCut (l : ℕ) (hl : l = 1 ∨ l = 2 ∨ l = 4) :
          S ≤ ∑ i ∈ Finset.range T, (A l (i + 1) * x i - Ecut l (i + 1) * U i) := by
        have hLower : 1 ≤ l := by rcases hl with rfl | rfl | rfl <;> norm_num
        have hUpper : l ≤ 512 := by rcases hl with rfl | rfl | rfl <;> norm_num
        exact hAllCuts l hLower hUpper
      obtain ⟨hR, hOne, hTwo, hThree⟩ :=
        long_table_c_residual_finite_cut_reduction_to_leading_masses
          F hF c S (cRange u hu0 hu).1 (cRange u hu0 hu).2 T (by omega) x U hX hU hSubCut
      have hMassR : x 0 + x 1 + R ≤ u := by unfold R; linarith only [hMass]
      have hdSmall (hx : x 0 ≤ 1 / 24) : 3 * x 0 ≤ U 0 := by
        have h := hSmall (m 0) (hzFirst.symm ▸ hx)
        simpa only [hzFirst] using h
      have hdMiddle (hlo : 1 / 24 ≤ x 0) (hhi : x 0 ≤ 1 / 6) : 1 / 8 ≤ U 0 :=
        hMiddle (m 0) (hzFirst.symm ▸ hlo) (hzFirst.symm ▸ hhi)
      have hdLarge (hx : 1 / 6 ≤ x 0) : 1 / 2 ≤ U 0 + 2 * x 0 := by
        simpa only [hzFirst] using hLarge 0 h0 (hzFirst.symm ▸ hx)
      have heSmall (hx : x 0 + x 1 ≤ 1 / 6) : x 0 + x 1 ≤ U 1 := by
        simpa only [hzSecond] using hSlope (m 1) (hzSecond.symm ▸ hx)
      have heLarge (hx : 1 / 6 ≤ x 0 + x 1) : 1 / 2 ≤ U 1 + 2 * (x 0 + x 1) := by
        simpa only [hzSecond] using hLarge 1 h1 (hzSecond.symm ▸ hx)
      have hScalar : S ≤ 5 / 36 ∧ (5 / 36 : ℝ) < 139 / 1000 :=
        long_table_c_four_region_scalar_score_bound u (x 0) (x 1) R (U 0) (U 1) S
          hu0 hu (hX 0 h0) (hX 1 h1) hR hMassR (hU 0 h0) (hU 1 h1)
          hdSmall hdMiddle hdLarge heSmall heLarge hOne hTwo hThree
      exact hScalar.1
    intro u beta hu0 hu huBeta hBeta _
    by_cases huEq : u = 0
    · have hEarly : Cap (7 / 3) (3 / 13) 0 (63 / 500) :=
        (long_analytic_early_unit_cut_caps_for_tables_a_b_c_e F B hF hB).2.2.2.2
      refine ⟨3 / 13, 0, by norm_num, by norm_num, by rw [huEq]; norm_num, le_rfl, zero_le_one, ?_, ?_⟩
      · intro d m hm
        simp
      · intro d T S x m hT hx hMass hm hCuts
        exact (hEarly d T S x m hT hx hMass hm hCuts).trans (by norm_num)
    · have huPos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huEq)
      exact ⟨u, 2 * u / (1 - u), huPos, hu, le_rfl, (cRange u hu0 hu).1, (cRange u hu0 hu).2,
        hRatio u beta hu0 hu huBeta hBeta, capAll u hu0 hu⟩

#print axioms tableC_five_over_thirty_six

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
  by_cases ne : E.Nonempty
  · have kai : (K A i).Nonempty := by
      obtain ⟨Y,hy⟩ := ne
      obtain ⟨ys,hyD⟩ := (hE Y).mp hy
      have im : i ∉ Y := fun h => (Finset.mem_erase.mp (hR ▸ ys h)).1 rfl
      exact ⟨∅, (hK A i ∅).mpr ⟨Finset.empty_subset _, A ∪ Y, hyD,
        fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp hi.1).2 im,
        Finset.union_subset_union (Finset.Subset.refl _) (Finset.empty_subset _)⟩⟩
    have pos := Finset.card_pos.mpr kai
    have rne : R.Nonempty := by
      by_contra hn
      have h := hi.2.1
      rw [← hR, Finset.not_nonempty_iff_eq_empty.mp hn] at h
      simp only [Finset.card_empty, pow_zero] at h
      omega
    obtain ⟨hj,hmin⟩ := hNext rne
    have emp : (∅ : Finset α) ∈ E := by
      obtain ⟨Y,hY,small⟩ := Finset.exists_min_image E Finset.card ne
      obtain ⟨ys,hyD⟩ := (hE Y).mp hY
      suffices Y = ∅ by rwa [← this]
      by_contra bad
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr bad
      have xr := ys hx
      rw [hR] at xr
      have xa := (Finset.mem_erase.mp xr).2
      have xk := hi.2.2 x xa
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le pos xk)
      obtain ⟨_,Z,hZ,hxz,sub⟩ := (hK A x y).mp hy
      have az : A ⊆ Z := fun _ h => sub (Finset.mem_union_left _ h)
      have eq : A ∪ (Y ∩ Z) = (A ∪ Y) ∩ Z := by
        ext t
        simp only [Finset.mem_inter,Finset.mem_union]
        exact ⟨fun h => h.elim (fun a => ⟨Or.inl a,az a⟩) (fun b => ⟨Or.inr b.1,b.2⟩),
          fun h => h.1.elim Or.inl (fun b => Or.inr ⟨b,h.2⟩)⟩
      have yz : Y ∩ Z ∈ E := (hE _).mpr ⟨(Finset.inter_subset_left).trans ys, by rw [eq]; exact hMeet _ hyD _ hZ⟩
      exact (not_lt_of_ge (small _ yz)) (Finset.card_lt_card ⟨Finset.inter_subset_left,
          fun h => hxz (Finset.mem_inter.mp (h hx)).2⟩)
    let score := fun (H : Finset (Finset α)) (a : ℝ) =>
        (a * (H.card : ℝ) + ∑ k ∈ R, ∑ X ∈ H, if k ∈ X then (1:ℝ) else -1) / (2:ℝ)^R.card
    have w (a M : ℝ) (hM : 0 ≤ M) (small : ∀ H : Finset (Finset α), H.Nonempty → H ⊆ E →
        (∀ X ∈ H, ∀ Y ∈ E, Y ⊆ X → Y ∈ H) → score H a ≤ M) : S a ≤ M := by
      rw [hs,div_le_iff₀ (by positivity)]
      let g := fun X : Finset α => 2 * (X.card : ℝ) - (R.card : ℝ) + a
      have bound := long_weighted_row_sum_bound_of_relative_ideals E W g 1 (M * 2^R.card)
        (by norm_num) (by positivity) hp hw (fun X x Y y h => hd Y y X x h) (by
          intro H sub neH down
          have t := (div_le_iff₀ (by positivity : (0:ℝ)<2^R.card)).mp (small H neH sub down)
          have id := (long_finite_threshold_score_lift_and_mass_sign_bridge (α:=α)).2 R H a
            (fun X h => ((hE X).mp (sub h)).1)
          exact id.trans_le t)
      simpa only [one_mul] using bound
    apply w (7 / 3) (5 / 36) (by norm_num)
    intro H hne hsub hdown
    obtain ⟨C, H0, cl, J, T, x, m, _, _, _, _, _, _, _, _, _, hMassPositive, hMassLeU,
      huThird, _, hvThird, h512, hX, _, hMassCap, hZ, hCuts⟩ :=
      long_actual_chosen_ideal_arrays_satisfy_all_range_cuts I A R D E H i j K
        hD hMeet hAI hR hK hi hj hmin hE emp hne hsub hdown u v hu hv F B
        (fun _ _ => rfl) (fun _ _ => rfl) (score H) (fun _ => rfl)
    have hu0 : 0 ≤ u := hMassPositive.le.trans hMassLeU
    have hBetaThird : max u v ≤ 1 / 3 := max_le huThird.le hvThird.le
    have hBeta0 : 0 ≤ max u v := hu0.trans (le_max_left _ _)
    have hBetaSource : max u v ≤ u ∨ max u v ≤ v := by
      rcases le_total u v with hUV | hVU
      · exact Or.inr (max_le hUV le_rfl)
      · exact Or.inl (max_le le_rfl hVU)
    obtain ⟨h,c,_,hh,huh,hc0,hc1,hProfile,hCap⟩ :=
      tableC_five_over_thirty_six u (max u v) hu0 huThird.le (le_max_left _ _) hBetaThird hBeta0
    exact hCap R.card T (score H (7 / 3)) x m h512 (fun r _ => hX r)
      (hMassCap h huh hh) hZ (hCuts (max u v) c hBetaSource hc0 hc1 hProfile (7 / 3))
  · rw [hs, Finset.not_nonempty_iff_eq_empty.mp ne]
    norm_num

theorem tableC_aggregation :
    let P := fun (x y z : ℚ) =>
      (67/2000/2 + x/4 + y/8 + z/16 + (4/3 + 1)/48) / (4/3)
    P (7/1000) (67/2000) (5/36) = 3839/64000 ∧
    P (1/100) (67/2000) (63/500) = 11509/192000 ∧
    P (1/100) (11/400) (5/36) = 3839/64000 ∧
    (5759/96000 : ℚ) - 3839/64000 = 1/192000 := by
  norm_num

#print axioms weighted_tableC
#print axioms tableC_aggregation
end Frankl.Literature.LongAudit
