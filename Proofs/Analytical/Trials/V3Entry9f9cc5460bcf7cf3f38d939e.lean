import V3Entryb5b21e04acb2c93979932c24
import V3Entry335e85bb103183b8d48e4747
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytic_table_a_tail_of_trials_after_region_zero_prefix_nine :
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
                        ∀ j ≤ count r, (r ≠ 0 ∨ 9 ≤ j) →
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
      apply long_analytic_table_a_tail_of_remaining_ordered_trials
      intro h c hh0 hh1 hc d S Y U hData hY hLift hRaw r hr hRegion j hj hOld hHolds
      by_cases hLater : r ≠ 0 ∨ 9 ≤ j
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
      have hCases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · let l (q : ℕ) : ℤ := (((0 : ℤ) :: List.replicate 19 1470)[q]?).getD 0
        let u (q : ℕ) : ℤ := ((([420, 3750, 3750, 3750] : List ℤ) ++ List.replicate 16 16875)[q]?).getD 0
        have hTrial : Holds (trial 1) := hHolds
        have hBox := transfer (trial 1) l u
          (joinBoxes (trial 1) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_second_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := ((([0,0] : List ℤ) ++ List.replicate 18 2448)[q]?).getD 0
        let u (q : ℕ) : ℤ := ((([420, 1470, 3750, 3750] : List ℤ) ++ List.replicate 16 16875)[q]?).getD 0
        have hTrial : Holds (trial 2) := hHolds
        have hBox := transfer (trial 2) l u
          (joinBoxes (trial 2) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_third_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0,0,0,0,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420,1470,2448,3750,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 3) := hHolds
        have hBox := transfer (trial 3) l u
          (joinBoxes (trial 3) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_fourth_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0,0,0,0,0,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420,1470,2448,3750,4620,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 4) := hHolds
        have hBox := transfer (trial 4) l u
          (joinBoxes (trial 4) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_fifth_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0,0,0,0,0,0,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420,1470,2448,3750,4620,4878,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 5) := hHolds
        have hBox := transfer (trial 5) l u
          (joinBoxes (trial 5) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_sixth_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0,0,0,0,0,0,0,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420,1470,2448,3750,4620,4878,5442,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 6) := hHolds
        have hBox := transfer (trial 6) l u
          (joinBoxes (trial 6) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_seventh_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0,0,0,0,0,0,0,0,8076,8076,8076,8076,8076,8076,8076,8076,8076,8076,8076,8076] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420,1470,2448,3750,4620,4878,5442,8046,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 7) := hHolds
        have hBox := transfer (trial 7) l u
          (joinBoxes (trial 7) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_eighth_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([420,1470,2448,3750,3852,3852,3852,3852,3852,3852,3852,3852,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 8) := hHolds
        have hBox := transfer (trial 8) l u
          (joinBoxes (trial 8) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_analytic_table_a_region_zero_ninth_trial_score_bound
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
end Frankl.Literature


#print axioms Frankl.Literature.long_analytic_table_a_tail_of_trials_after_region_zero_prefix_nine
#check Frankl.Literature.long_analytic_table_a_tail_of_trials_after_region_zero_prefix_nine
