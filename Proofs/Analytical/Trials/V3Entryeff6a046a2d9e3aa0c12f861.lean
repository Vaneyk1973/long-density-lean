import GenG0_13x778628bc23ad
import GenG0_16xb7a06ec0727c
import GenG0_17x129ca3933e9c
import GenG0_15x82afe50af678
import GenG0_14x1820af5bcb3e
import V3Entrya3fe15cbb438c9d78e59ab75
import V3Entrya880928600ccdb540ab3c211
import V3Entryddcaa1e6502f599c72403530
import V3Entry569b2e53f1f69be212d6a466
import V3Entry22f83784301e8cbad29ef27d
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytic_table_g_full_cap : LongTargets.G_cap := by
    let P (i : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64, 96, 128, 256, 512] : List ℕ)[i]?).getD 0
    let p (i : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 2, 3, 1, 1] : List ℕ)[i]?).getD 0
    let D (i : ℕ) : ℕ := (([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 32, 32, 128, 256] : List ℕ)[i]?).getD 0
    let E (i : ℕ) : ℕ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5, 7, 8] : List ℕ)[i]?).getD 0
    let J (i : ℕ) : ℕ := (([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 209664, 174720, 147840, 126720, 109824, 96096, 160160, 128128, 104832, 87360, 73920, 63360, 54912, 48048, 144144, 96096, 68640, 51480, 120120, 60060, 90090, 45045] : List ℕ)[i]?).getD 0
    let K (i : ℕ) : ℕ := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0
    let R (i : ℕ) : ℕ := (([1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ)[i]?).getD 0
    have hGrid : P 0 = 1 ∧ P 31 = 512 ∧ StrictMonoOn P (Set.Icc 0 31) ∧
        (∀ q < 31, 1 ≤ p q ∧ p q ≤ 15 ∧ 1 ≤ D q ∧ D q = (2 : ℕ) ^ E q ∧
          (p q = 8 → D q ≤ 2) ∧ P q = p q * D q ∧
          P (q + 1) = (p q + 1) * D q ∧ p q * P (q + 1) * J q = 23063040) ∧
        (∀ k < 24, K k < 31 ∧ R k ≤ 31 ∧ P (R k) = 2 * P (K k)) :=
      long_table_b_g_shared_aligned_knots_scales_and_doubles
    have hAligned : ∀ q < 31, ∃ i k : ℕ, 1 ≤ i ∧ i ≤ 15 ∧ (i = 8 → 2 ^ k ≤ 2) ∧
        P q = i * 2 ^ k ∧ P (q + 1) = (i + 1) * 2 ^ k := by
      intro q hq
      obtain ⟨hPos, hSmall, _, hPow, hEight, hStart, hEnd, _⟩ := hGrid.2.2.2.1 q hq
      refine ⟨p q, E q, hPos, hSmall, ?_, ?_, ?_⟩
      · intro he
        rw [← hPow]
        exact hEight he
      · rw [← hPow]
        exact hStart
      · rw [← hPow]
        exact hEnd
    refine long_shared_cap_of_ordered_aggregate_cut_bounds 4 31 P hGrid.1 hGrid.2.1
      hGrid.2.2.1 hAligned (7 / 24) (101 / 112) (11 / 400)
      (by norm_num) (by norm_num) (by norm_num) ?_
    intro d S Y U hRange hMono hLift hCut
    have hRaw (k : ℕ) (hk : k < 24) :=
      hCut (K k) (hGrid.2.2.2.2 k hk).1
        ⟨R k, (hGrid.2.2.2.2 k hk).2.1, (hGrid.2.2.2.2 k hk).2.2⟩
    let t (j : ℕ) : ℤ := ([2, 5, -9, 3, 7, -6, 1, 4, -9, 2, 5, 9, -10, -6, 3, 12, 4, 0] : List ℤ)[j]?.getD 0
    let v (j : ℕ) : ℤ := ([2994, 9150, 1824, 3108, 11220, 690, 498, 6120, 3084, 1524, 4884, 9642, 4920, 2604, 1176, 8586, 2112, 0] : List ℤ)[j]?.getD 0
    let shift (s w : ℤ) (i : ℕ) (box : ℤ × ℤ) : ℤ × ℤ :=
      (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
       if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2)
    let Holds (F : ℕ → ℤ × ℤ) : Prop :=
      ∀ i < 31, ((F i).1 : ℝ) / 60000 ≤ Y i ∧ Y i ≤ ((F i).2 : ℝ) / 60000
    let before (j i : ℕ) : ℤ × ℤ :=
      (List.range j).foldl (fun box k => shift (-t k) (v k) i box) (0, 17500)
    let trial (j i : ℕ) : ℤ × ℤ := shift (t j) (v j) i (before j i)
    have transfer (F : ℕ → ℤ × ℤ) (l u : ℕ → ℤ)
        (he : (List.range 31).map F = (List.range 31).map (fun q => (l q, u q)))
        (hTrial : Holds F) :
        ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000 := by
      intro q hq
      have hAt : F q = (l q, u q) := by
        simpa [List.getElem?_map, List.getElem?_range, hq] using
          congrArg (fun xs : List (ℤ × ℤ) => (xs[q]?).getD (0, 0)) he
      simpa only [hAt] using hTrial q hq
    have joinBoxes (F G : ℕ → ℤ × ℤ)
        (hm0 : ([0, 1, 2, 3, 4] : List ℕ).map F = [0, 1, 2, 3, 4].map G)
        (hm1 : ([5, 6, 7, 8, 9] : List ℕ).map F = [5, 6, 7, 8, 9].map G)
        (hm2 : ([10, 11, 12, 13, 14] : List ℕ).map F = [10, 11, 12, 13, 14].map G)
        (hm3 : ([15, 16, 17, 18, 19] : List ℕ).map F = [15, 16, 17, 18, 19].map G)
        (hm4 : ([20, 21, 22, 23, 24] : List ℕ).map F = [20, 21, 22, 23, 24].map G)
        (hm5 : ([25, 26, 27, 28, 29] : List ℕ).map F = [25, 26, 27, 28, 29].map G)
        (hm6 : ([30] : List ℕ).map F = [30].map G) :
        (List.range 31).map F = (List.range 31).map G := by
      have hSegments : List.range 31 = [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] ++ [20, 21, 22, 23, 24] ++ [25, 26, 27, 28, 29] ++ [30] := by rfl
      simp only [hSegments, List.map_append, hm0, hm1, hm2, hm3, hm4, hm5, hm6]
    have score (j : ℕ) (hj : j < 18) (hTrial : Holds (trial j)) : S ≤ (11 : ℝ) / 400 := by
      have hIndex : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
      rcases hIndex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · let l (q : ℕ) : ℤ := if q < 1 then 0 else 2994
        let u (q : ℕ) : ℤ := 17500
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_analytical_table_g_first_trial_score_bound d S Y U hRange hMono hBox hLift hRaw
        refine hScore (transfer (trial 0) l u ?_ hTrial)
        exact joinBoxes (trial 0) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([2994, 2994, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_analytical_table_g_second_trial_score_bound d S Y U hMono hBox hLift hRaw
        refine hScore (transfer (trial 1) l u ?_ hTrial)
        exact joinBoxes (trial 1) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_analytical_table_g_trial_3_score_bound d S Y U hMono hBox hLift hRaw
        refine hScore (transfer (trial 2) l u ?_ hTrial)
        exact joinBoxes (trial 2) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([2994, 2994, 9150, 9150, 9150, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_analytical_table_g_trial_4_score_bound d S Y U hMono hBox hLift hRaw
        refine hScore (transfer (trial 3) l u ?_ hTrial)
        exact joinBoxes (trial 3) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([2994, 2994, 3108, 9150, 9150, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          (long_analytical_table_g_trials_5_and_6_score_bounds d S Y U hMono hLift hRaw).1 hBox
        refine hScore (transfer (trial 4) l u ?_ hTrial)
        exact joinBoxes (trial 4) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([690, 690, 690, 690, 690, 690, 11220, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          (long_analytical_table_g_trials_5_and_6_score_bounds d S Y U hMono hLift hRaw).2 hBox
        refine hScore (transfer (trial 5) l u ?_ hTrial)
        exact joinBoxes (trial 5) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([498, 498, 498, 498, 498, 690, 690, 690, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([2994, 2994, 3108, 9150, 9150, 11220, 11220, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_analytical_table_g_trial_7_score_bound d S Y U hMono hBox hLift hRaw
        refine hScore (transfer (trial 6) l u ?_ hTrial)
        exact joinBoxes (trial 6) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120, 6120] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([498, 2994, 3108, 9150, 9150, 11220, 11220, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          (long_analytical_table_g_trials_8_and_9_score_bounds d S Y U hMono hLift hRaw).1 hBox
        refine hScore (transfer (trial 7) l u ?_ hTrial)
        exact joinBoxes (trial 7) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 690, 690, 690, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([498, 2994, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          (long_analytical_table_g_trials_8_and_9_score_bounds d S Y U hMono hLift hRaw).2 hBox
        refine hScore (transfer (trial 8) l u ?_ hTrial)
        exact joinBoxes (trial 8) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 1524, 1524, 1524, 1524, 1524, 1524, 1524, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([498, 2994, 3108, 6120, 9150, 11220, 11220, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_analytical_table_g_trial_10_score_bound d S Y U hMono hBox hLift hRaw
        refine hScore (transfer (trial 9) l u ?_ hTrial)
        exact joinBoxes (trial 9) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884, 4884] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([498, 1524, 3108, 6120, 9150, 11220, 11220, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          (long_analytical_table_g_trials_11_and_12_score_bounds d S Y U hMono hLift hRaw).1 hBox
        refine hScore (transfer (trial 10) l u ?_ hTrial)
        exact joinBoxes (trial 10) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 690, 690, 690, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642, 9642] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([498, 1524, 3108, 4884, 4884, 11220, 11220, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          (long_analytical_table_g_trials_11_and_12_score_bounds d S Y U hMono hLift hRaw).2 hBox
        refine hScore (transfer (trial 11) l u ?_ hTrial)
        exact joinBoxes (trial 11) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 690, 690, 690, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084, 3084] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([498, 1524, 3108, 4884, 4884, 4920, 4920, 4920, 4920, 4920, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_analytical_table_g_trial_13_score_bound d S Y U hMono hBox hLift hRaw
        refine hScore (transfer (trial 12) l u ?_ hTrial)
        exact joinBoxes (trial 12) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 690, 690, 690, 3084, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([498, 1524, 2604, 2604, 2604, 2604, 9642, 9642, 9642, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_auto_g_r0_j13 d S Y U hMono hLift hRaw hBox
        refine hScore (transfer (trial 13) l u ?_ hTrial)
        exact joinBoxes (trial 13) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 1176, 1176, 1176, 2604, 2604, 2604, 3084, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([498, 1524, 3108, 4884, 4884, 9642, 9642, 9642, 9642, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_auto_g_r0_j14 d S Y U hMono hLift hRaw hBox
        refine hScore (transfer (trial 14) l u ?_ hTrial)
        exact joinBoxes (trial 14) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 2604, 2604, 2604, 3084, 4920, 4920, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 8586] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([498, 1176, 1176, 4884, 4884, 9642, 9642, 9642, 9642, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_auto_g_r0_j15 d S Y U hMono hLift hRaw hBox
        refine hScore (transfer (trial 15) l u ?_ hTrial)
        exact joinBoxes (trial 15) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 2112, 2112, 2604, 2604, 2604, 3084, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([498, 1176, 1176, 4884, 4884, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_auto_g_r0_j16 d S Y U hMono hLift hRaw hBox
        refine hScore (transfer (trial 16) l u ?_ hTrial)
        exact joinBoxes (trial 16) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 2604, 2604, 2604, 3084, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920, 4920] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([498, 1176, 1176, 2112, 4884, 8586, 8586, 8586, 8586, 8586, 8586, 8586, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (11 : ℝ) / 400 :=
          long_auto_g_r0_j17 d S Y U hMono hLift hRaw hBox
        refine hScore (transfer (trial 17) l u ?_ hTrial)
        exact joinBoxes (trial 17) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
    have hInitial : Holds (fun _ => (0, 17500)) := by
      intro i hi
      change (0 : ℝ) / 60000 ≤ Y i ∧ Y i ≤ (17500 : ℝ) / 60000
      refine ⟨?_, ?_⟩
      · simpa only [zero_div] using (hRange i hi).1
      · have hRat : (17500 : ℝ) / 60000 = 7 / 24 := by norm_num
        simpa only [hRat] using (hRange i hi).2.1
    have hFinalTrial : trial 17 = before 17 := by
      funext i
      change shift (t 17) (v 17) i (before 17 i) = before 17 i
      have ht : t 17 = 0 := by rfl
      rw [ht]
      have shiftZero (w : ℤ) (box : ℤ × ℤ) : shift 0 w i box = box := by
        rcases box with ⟨lo, hi⟩
        simp [shift]
      exact shiftZero (v 17) (before 17 i)
    have propagate : Holds (fun _ => (0, 17500)) →
        (∀ j < 17, Holds (trial j) → S ≤ (11 : ℝ) / 400) →
        (Holds (before 17) → S ≤ (11 : ℝ) / 400) → S ≤ (11 : ℝ) / 400 :=
      long_signed_threshold_chain_propagation 31 17 60000 (by norm_num) S (11 / 400)
        Y hMono (fun _ => 0) (fun _ => 17500) t v
    refine propagate hInitial (fun j hj => score j (by omega)) ?_
    intro hFinal
    apply score 17 (by omega)
    rwa [hFinalTrial]
end Frankl.Literature


#print axioms Frankl.Literature.long_analytic_table_g_full_cap
#check Frankl.Literature.long_analytic_table_g_full_cap
