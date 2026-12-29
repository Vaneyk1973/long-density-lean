import GenA0_14x69786e496399
import GenA0_15x3609b188e909
import GenA0_16xdc947e537410
import GenA0_17xd94521dfe02a
import V3Entry0cb71f9a26e3e7f4c3802f5e
import V3Entry7d5a1d9111efa0181f532d5f
import V3Entry9f9cc5460bcf7cf3f38d939e
import V3Entry57ca76ce7db3775a1567c4db
import V3Entry7a5a37e0c3df925f89c8b18a
import V3Entrycc4452df401f5eccf5bb94f7
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytic_table_a_tail_of_trials_after_region_zero_prefix_eighteen :
        (fun (P : ℕ → ℕ) (counts : List ℕ) (ts vs : List (List ℤ)) =>
          (fun (count : ℕ → ℕ) (t v : ℕ → ℕ → ℤ)
            (shift : ℤ → ℤ → ℕ → (ℤ × ℤ) → ℤ × ℤ) =>
            (fun initial : ℕ → ℕ → ℤ × ℤ =>
              (fun trial : ℕ → ℕ → ℕ → ℤ × ℤ =>
                (∀ (h c : ℝ), 1 / 4 ≤ h → h ≤ 1 / 3 →
                  c = 2 / 3 + (128 / 33 : ℝ) * (h - 1 / 4) →
                  (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
                    ∀ (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ),
                      (∀ q < 20, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) →
                      (∀ q : ℕ, q + 1 < 20 → Y q ≤ Y (q + 1)) →
                      (∀ q < 20, ∀ lo hi s b : ℝ,
                        ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
                          ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
                            (if q + 1 = 20 then h ≤ hi else Y (q + 1) ≤ hi))) →
                        (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
                          lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
                          s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
                            (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
                        s * Y q + b ≤ U q) →
                      (∀ t < 20, (∃ r ≤ 20, P r = 2 * P t) → S ≤ ((4 : ℝ) / 3 + 7) * h / 512 +
                        ∑ q ∈ Finset.range 20, ((A (P t) (P q) - A (P t) (P (q + 1))) * Y q -
                          (if t ≤ q then (1 : ℝ) else 0) * H q * U q)) →
                      ∀ r < 4,
                        ((if r < 2 then 1 / 4 ≤ h ∧ h ≤ 9 / 32 else 9 / 32 ≤ h ∧ h ≤ 1 / 3) ∧
                          (if r % 2 = 0 then Y 3 ≤ 1 / 16 else 1 / 16 ≤ Y 3)) →
                        ∀ j ≤ count r, (r ≠ 0 ∨ 18 ≤ j) →
                          (∀ i < 20, ((trial r j i).1 : ℝ) / 60000 ≤ Y i ∧
                            Y i ≤ ((trial r j i).2 : ℝ) / 60000) → S ≤ 67 / 2000)
                    (fun l j => ((4 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
                      (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
                    (fun q => 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ))) →
                LongTargets.A_tail)
                (fun r j i => shift (t r j) (v r j) i
                  ((List.range j).foldl (fun box k => shift (-t r k) (v r k) i box) (initial r i))))
              (fun r i => shift (if r % 2 = 0 then -4 else 4) 3750 i
                (0, if r < 2 then 16875 else 20000)))
            (fun r => (counts[r]?).getD 0)
            (fun r j => (((ts[r]?).getD [])[j]?).getD 0)
            (fun r j => (((vs[r]?).getD [])[j]?).getD 0)
            (fun s w i box =>
              (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
               if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2)))
          (fun q => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[q]?).getD 0)
          [24,23,31,29]
          [
            [1,2,3,5,6,7,8,9,-12,-11,-10,-9,-8,-7,-6,-5,1,2,3,4,5,6,8,9,0],
            [1,2,3,4,5,6,7,8,-12,-11,-10,-9,-7,-6,-5,-4,-3,-2,1,2,4,5,6,0],
            [1,2,5,6,7,8,9,-12,-11,-10,-9,-7,-6,-5,-4,-3,1,2,3,6,7,8,9,-12,-11,-10,-9,-7,-6,-5,-4,0],
            [1,2,3,4,5,6,7,8,9,-12,-11,-10,-9,-3,-2,1,2,3,4,5,9,-12,-11,-10,-9,-8,-7,-6,-3,0]]
          [
            [420,1470,2448,4620,4878,5442,8046,8076,3852,4512,3720,3480,3204,1338,1290,1014,168,534,1020,2448,2742,3300,6630,4782,0],
            [528,1980,2442,5700,5832,6264,7908,15264,13128,13026,12870,13074,4566,4506,4314,3870,678,582,138,1008,4974,4926,4752,0],
            [588,2004,6096,7662,8130,9810,9810,4686,4488,3630,3486,1794,1716,1380,900,120,258,984,1914,4728,5472,8220,7974,7434,7212,6954,6726,3462,3492,3450,3480,0],
            [978,3324,4026,7908,8040,8958,11658,16098,16224,9108,7458,7014,6186,192,96,450,1986,2508,6240,6114,15108,10362,9612,9012,10032,13956,5820,5802,1800,0]] := by
      intro hRemaining
      apply long_analytic_table_a_tail_of_trials_after_region_zero_prefix_nine
      intro h c hh0 hh1 hc d S Y U hData hY hLift hRaw r hr hRegion j hj hOld hHolds
      by_cases hLater : r ≠ 0 ∨ 18 ≤ j
      · exact hRemaining h c hh0 hh1 hc d S Y U hData hY hLift hRaw
          r hr hRegion j hj hLater hHolds
      have hr0 : r = 0 := by omega
      subst r
      have hRange : (1 : ℝ) / 4 ≤ h ∧ h ≤ 9 / 32 := hRegion.1
      let shift (s w : ℤ) (i : ℕ) (box : ℤ × ℤ) : ℤ × ℤ :=
        (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
         if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2)
      let t (j : ℕ) : ℤ := (([1, 2, 3, 5, 6, 7, 8, 9, -12, -11, -10, -9, -8, -7, -6, -5, 1, 2, 3, 4, 5, 6, 8, 9, 0] : List ℤ)[j]?).getD 0
      let v (j : ℕ) : ℤ := (([420, 1470, 2448, 4620, 4878, 5442, 8046, 8076, 3852, 4512, 3720, 3480, 3204, 1338, 1290, 1014, 168, 534, 1020, 2448, 2742, 3300, 6630, 4782, 0] : List ℤ)[j]?).getD 0
      let initial (i : ℕ) : ℤ × ℤ := shift (-4) 3750 i (0, 16875)
      let before (j i : ℕ) : ℤ × ℤ :=
        (List.range j).foldl (fun box k => shift (-t k) (v k) i box) (initial i)
      let trial (j i : ℕ) : ℤ × ℤ := shift (t j) (v j) i (before j i)
      let Holds (F : ℕ → ℤ × ℤ) : Prop :=
        ∀ q < 20, ((F q).1 : ℝ) / 60000 ≤ Y q ∧ Y q ≤ ((F q).2 : ℝ) / 60000
      have transfer (F : ℕ → ℤ × ℤ) (l u : ℕ → ℤ)
          (he : (List.range 20).map F = (List.range 20).map (fun q => (l q, u q)))
          (hTrial : Holds F) :
          ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000 := by
        intro q hq
        have hAt : F q = (l q, u q) := by
          simpa [List.getElem?_map, List.getElem?_range, hq] using
            congrArg (fun xs : List (ℤ × ℤ) => (xs[q]?).getD (0, 0)) he
        simpa only [hAt] using hTrial q hq
      have joinBoxes (F G : ℕ → ℤ × ℤ)
          (hm0 : ([0, 1, 2, 3, 4] : List ℕ).map F = [0, 1, 2, 3, 4].map G)
          (hm1 : ([5, 6, 7, 8, 9] : List ℕ).map F = [5, 6, 7, 8, 9].map G)
          (hm2 : ([10, 11, 12, 13, 14] : List ℕ).map F = [10, 11, 12, 13, 14].map G)
          (hm3 : ([15, 16, 17, 18, 19] : List ℕ).map F = [15, 16, 17, 18, 19].map G) :
          (List.range 20).map F = (List.range 20).map G := by
        have hSegments : List.range 20 = [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] := by rfl
        simp only [hSegments, List.map_append, hm0, hm1, hm2, hm3]
      have hCases : j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3852, 3852, 3852, 3852, 3852, 3852, 3852, 3852, 3852] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420, 1470, 2448, 3750, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 9) := hHolds
        have hBox := transfer (trial 9) l u
          (joinBoxes (trial 9) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_tenth_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420, 1470, 2448, 3720, 3720, 3720, 3720, 3720, 3720, 3720, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 10) := hHolds
        have hBox := transfer (trial 10) l u
          (joinBoxes (trial 10) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_eleventh_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 3720, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420, 1470, 2448, 3480, 3480, 3480, 3480, 3480, 3480, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 11) := hHolds
        have hBox := transfer (trial 11) l u
          (joinBoxes (trial 11) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_twelfth_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 3480, 3720, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420, 1470, 2448, 3204, 3204, 3204, 3204, 3204, 8076, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 12) := hHolds
        have hBox := transfer (trial 12) l u
          (joinBoxes (trial 12) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_thirteenth_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 3204, 3480, 3720, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420, 1338, 1338, 1338, 1338, 1338, 1338, 8046, 8076, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 13) := hHolds
        have hBox := transfer (trial 13) l u
          (joinBoxes (trial 13) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_fourteenth_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 1338, 3204, 3480, 3720, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420, 1290, 1290, 1290, 1290, 1290, 5442, 8046, 8076, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 14) := hHolds
        have hBox := transfer (trial 14) l u
          (joinBoxes (trial 14) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r0_j14
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 1290, 1338, 3204, 3480, 3720, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420, 1014, 1014, 1014, 1014, 4878, 5442, 8046, 8076, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 15) := hHolds
        have hBox := transfer (trial 15) l u
          (joinBoxes (trial 15) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r0_j15
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([168, 168, 168, 168, 1014, 1290, 1338, 3204, 3480, 3720, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420, 1470, 2448, 3750, 4620, 4878, 5442, 8046, 8076, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 16) := hHolds
        have hBox := transfer (trial 16) l u
          (joinBoxes (trial 16) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r0_j16
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 534, 534, 534, 1014, 1290, 1338, 3204, 3480, 3720, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512, 4512] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([168, 1470, 2448, 3750, 4620, 4878, 5442, 8046, 8076, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875, 16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 17) := hHolds
        have hBox := transfer (trial 17) l u
          (joinBoxes (trial 17) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r0_j17
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
end Frankl.Literature


#print axioms Frankl.Literature.long_analytic_table_a_tail_of_trials_after_region_zero_prefix_eighteen
#check Frankl.Literature.long_analytic_table_a_tail_of_trials_after_region_zero_prefix_eighteen
