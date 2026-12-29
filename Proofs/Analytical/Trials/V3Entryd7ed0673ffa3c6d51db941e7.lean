import V3Entry7896628c27c1002dbec22ef7
import V3Entry476b2fc292bb12a152eb4e5a
import V3Entry5b51021cc66480a5606742d3
import V3Entryd465a452b0610ca9b8730242
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytical_table_b_tail_of_trials_from_thirteen :
        (fun (P K : ℕ → ℕ) (t v : ℕ → ℤ) =>
          (fun (shift : ℤ → ℤ → ℕ → ℤ × ℤ → ℤ × ℤ) (A : ℝ → ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
            (fun trial : ℕ → ℕ → ℤ × ℤ =>
              (∀ (h : ℝ) (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ),
                1 / 4 ≤ h → h ≤ 1 / 3 →
                (∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) →
                (∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1)) →
                (∀ q < 31, ∀ lo hi s b : ℝ,
                  ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
                    ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
                      (if q + 1 = 31 then h ≤ hi else Y (q + 1) ≤ hi))) →
                  (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
                    lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
                    s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
                      (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
                  s * Y q + b ≤ U q) →
                (∀ k < 24, S ≤ ((1 : ℝ) / 3 + 7) * h / 512 + ∑ q ∈ Finset.range 31,
                  ((A h (P (K k)) (P q) - A h (P (K k)) (P (q + 1))) * Y q -
                    (if K k ≤ q then (1 : ℝ) else 0) * H q * U q)) →
                ∀ j : ℕ, 13 ≤ j → j ≤ 30 →
                  (∀ i < 31, ((trial j i).1 : ℝ) / 60000 ≤ Y i ∧
                    Y i ≤ ((trial j i).2 : ℝ) / 60000) → S ≤ 1 / 100) →
              LongTargets.B_tail)
              (fun j i => shift (t j) (v j) i
                ((List.range j).foldl (fun box k => shift (-t k) (v k) i box) (0, 20000))))
            (fun s w i box =>
              (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
               if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2))
            (fun h l j => ((1 : ℝ) / 3 +
              (1 - (2 / 3 + (128 / 33) * (h - 1 / 4)) * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
              (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
            (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
          (fun i => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56,
            64, 96, 128, 256, 512] : List ℕ)[i]?.getD 0)
          (fun i => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?.getD 0)
          (fun i => ([6, 8, 10, 14, 17, -24, -18, 4, -28, -26, -24, -20, -16, 19, 8, 22, 9, 12, -12, -17, 6, -19, -23,
            -26, -20, 21, 17, 13, 9, -24, 0] : List ℤ)[i]?.getD 0)
          (fun i => ([2940, 3960, 4050, 5874, 8676, 2580, 1302, 1026, 8934, 6708, 5136, 2862, 1332, 8994, 3036, 10200,
            2838, 3102, 624, 2574, 1092, 3300, 3618, 8394, 3624, 6618, 4482, 2160, 1524, 8406, 0] : List ℤ)[i]?.getD 0) := by
    let t (i : ℕ) : ℤ := ([6, 8, 10, 14, 17, -24, -18, 4, -28, -26, -24, -20, -16, 19, 8, 22, 9, 12, -12, -17, 6, -19, -23, -26,
      -20, 21, 17, 13, 9, -24, 0] : List ℤ)[i]?.getD 0
    let v (i : ℕ) : ℤ := ([2940, 3960, 4050, 5874, 8676, 2580, 1302, 1026, 8934, 6708, 5136, 2862, 1332, 8994, 3036, 10200, 2838,
      3102, 624, 2574, 1092, 3300, 3618, 8394, 3624, 6618, 4482, 2160, 1524, 8406, 0] : List ℤ)[i]?.getD 0
    let shift (s w : ℤ) (i : ℕ) (box : ℤ × ℤ) : ℤ × ℤ :=
      (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
       if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2)
    let before (j i : ℕ) : ℤ × ℤ :=
      (List.range j).foldl (fun box k => shift (-t k) (v k) i box) (0, 20000)
    let trial (j i : ℕ) : ℤ × ℤ := shift (t j) (v j) i (before j i)
    intro hRest
    apply long_analytical_table_b_tail_of_remaining_ordered_trials
    intro h d S Y U hLow hHigh hBounds hY hLift hCuts j hjStart hjEnd hTrial
    by_cases hjLater : 13 ≤ j
    · exact hRest h d S Y U hLow hHigh hBounds hY hLift hCuts j hjLater hjEnd hTrial
    · apply le_of_not_gt
      intro hBad
      let Holds (F : ℕ → ℤ × ℤ) : Prop :=
        ∀ i < 31, ((F i).1 : ℝ) / 60000 ≤ Y i ∧ Y i ≤ ((F i).2 : ℝ) / 60000
      change Holds (trial j) at hTrial
      have hRetained0 : Y 5 < 2940 / 60000 := by
        apply lt_of_not_ge
        intro hAt5
        have hThreshold : (49 : ℝ) / 1000 ≤ Y 5 := by linarith only [hAt5]
        have hFromFive : ∀ i : ℕ, 5 ≤ i → i < 31 → Y 5 ≤ Y i := by
          intro i
          induction i with
          | zero => omega
          | succ i ih =>
              intro hiLower hiUpper
              by_cases he : i + 1 = 5
              · rw [he]
              · exact (ih (by omega) (by omega)).trans (hY i hiUpper)
        have hLine (q : ℕ) (hqLower : 5 ≤ q) (hqUpper : q < 31) :
            (-64300 / 100000 : ℝ) * Y q + 987648000000 / 6144000000000 ≤ U q := by
          apply hLift q hqUpper (49 / 1000) (1 / 3) (-64300 / 100000) (987648000000 / 6144000000000)
          · by_cases he : q = 5
            · subst q
              exact Or.inl ⟨by rfl, hThreshold, (hBounds 5 (by omega)).2.1.trans hHigh⟩
            · refine Or.inr ⟨?_, ?_⟩
              · rw [ite_eq_right (show q ≠ 0 by omega)]
                exact hThreshold.trans (hFromFive (q - 1) (by omega) (by omega))
              · by_cases hFinal : q + 1 = 31
                · simpa only [ite_eq_left hFinal] using hHigh
                · simpa only [ite_eq_right hFinal] using (hBounds (q + 1) (by omega)).2.1.trans hHigh
          · intro k _ _ hlo hhi
            exact long_analytical_table_b_first_trial_defect_line_transfer.1 d k hlo hhi
        exact (not_le_of_gt hBad) (long_analytical_table_b_first_trial_compressed_score
          Y U S h hLow hHigh hBounds hY hThreshold hLine hCuts)
      have hRetained1 : Y 7 < 3960 / 60000 := by
        apply lt_of_not_ge
        intro hTest
        have hUpper5 : Y 5 ≤ 49 / 1000 := by linarith only [hRetained0.le]
        have hLower7 : 66 / 1000 ≤ Y 7 := by linarith only [hTest]
        exact (not_le_of_gt hBad) (long_analytical_table_b_second_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hUpper5 hLower7 hLift hCuts)
      have hRetained2 : Y 9 < 4050 / 60000 := by
        apply lt_of_not_ge
        intro hTest
        have hUpper5 : Y 5 ≤ 49 / 1000 := by linarith only [hRetained0.le]
        have hUpper7 : Y 7 ≤ 66 / 1000 := by linarith only [hRetained1.le]
        have hLower9 : 675 / 10000 ≤ Y 9 := by linarith only [hTest]
        exact (not_le_of_gt hBad) (long_analytical_table_b_third_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hUpper5 hUpper7 hLower9 hLift hCuts)
      have hRetained3 : Y 13 < 5874 / 60000 := by
        apply lt_of_not_ge
        intro hTest
        exact (not_le_of_gt hBad) (long_analytical_table_b_fourth_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hTest hRetained0.le hRetained1.le hRetained2.le hLift hCuts)
      have hRetained4 : Y 16 < 8676 / 60000 := by
        apply lt_of_not_ge
        intro hTest
        exact (not_le_of_gt hBad) (long_analytical_table_b_fifth_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hTest hRetained0.le hRetained1.le hRetained2.le hRetained3.le hLift hCuts)
      have hRetained5 : 2580 / 60000 < Y 23 := by
        apply lt_of_not_ge
        intro hTest
        exact (not_le_of_gt hBad) (long_analytical_table_b_sixth_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hTest hLift hCuts)
      have hRetained6 : 1302 / 60000 < Y 17 := by
        apply lt_of_not_ge
        intro hTest
        exact (not_le_of_gt hBad) (long_analytical_table_b_seventh_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hRetained5.le hTest hLift hCuts)
      have hRetained7 : Y 3 < 1026 / 60000 := by
        apply lt_of_not_ge
        intro hTest
        exact (not_le_of_gt hBad) (long_analytical_table_b_eighth_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hTest hRetained6.le hRetained5.le hRetained0.le hRetained1.le hRetained2.le hRetained3.le hRetained4.le hLift hCuts)
      have hRetained8 : 8934 / 60000 < Y 27 := by
        apply lt_of_not_ge
        intro hTest
        exact (not_le_of_gt hBad) (long_analytical_table_b_ninth_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hRetained6.le hRetained5.le hRetained7.le hRetained0.le hRetained1.le hRetained2.le hRetained3.le hRetained4.le hTest hLift hCuts)
      have hRetained9 : 6708 / 60000 < Y 25 := by
        apply lt_of_not_ge
        intro hTest
        exact (not_le_of_gt hBad) (long_analytical_table_b_tenth_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hRetained6.le hRetained5.le hRetained8.le hRetained7.le hRetained0.le hRetained1.le hRetained2.le hRetained3.le hTest hLift hCuts)
      have hRetained10 : 5136 / 60000 < Y 23 := by
        apply lt_of_not_ge
        intro hTest
        exact (not_le_of_gt hBad) (long_analytical_table_b_eleventh_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hRetained6.le hRetained5.le hRetained9.le hRetained8.le hRetained7.le hRetained0.le hRetained1.le hRetained2.le hTest hLift hCuts)
      have hRetained11 : 2862 / 60000 < Y 19 := by
        apply lt_of_not_ge
        intro hTest
        exact (not_le_of_gt hBad) (long_analytical_table_b_twelfth_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hRetained6.le hRetained10.le hRetained9.le hRetained8.le hRetained7.le hTest hLift hCuts)
      have hRetained12 : 1332 / 60000 < Y 15 := by
        apply lt_of_not_ge
        intro hTest
        exact (not_le_of_gt hBad) (long_analytical_table_b_thirteenth_trial_compressed_score
          d Y U S h hLow hHigh hBounds hY hRetained6.le hRetained11.le hRetained10.le hRetained9.le hRetained8.le hRetained7.le hTest hRetained4.le hLift hCuts)
      have hPositive (s w : ℤ) (i : ℕ) (box : ℤ × ℤ)
          (hs : 0 < s ∧ s.natAbs ≤ i + 1)
          (hBox : ((shift s w i box).1 : ℝ) / 60000 ≤ Y i) : (w : ℝ) / 60000 ≤ Y i := by
        change ((if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1 : ℤ) : ℝ) /
          60000 ≤ Y i at hBox
        rw [ite_eq_left hs] at hBox
        have hw : (w : ℝ) ≤ ((max box.1 w : ℤ) : ℝ) := by
          exact_mod_cast (le_max_right box.1 w)
        exact (div_le_div_of_nonneg_right hw (by norm_num)).trans hBox
      have hNegative (s w : ℤ) (i : ℕ) (box : ℤ × ℤ)
          (hs : s < 0 ∧ i + 1 ≤ s.natAbs)
          (hBox : Y i ≤ ((shift s w i box).2 : ℝ) / 60000) : Y i ≤ (w : ℝ) / 60000 := by
        change Y i ≤ ((if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2 : ℤ) : ℝ) /
          60000 at hBox
        rw [ite_eq_left hs] at hBox
        have hw : ((min box.2 w : ℤ) : ℝ) ≤ (w : ℝ) := by
          exact_mod_cast (min_le_right box.2 w)
        exact hBox.trans (div_le_div_of_nonneg_right hw (by norm_num))
      have hCases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (not_le_of_gt hRetained1)
          (hPositive (t 1) (v 1) 7 (before 1 7) (by norm_num [t])
            (hTrial 7 (by omega)).1)
      · exact (not_le_of_gt hRetained2)
          (hPositive (t 2) (v 2) 9 (before 2 9) (by norm_num [t])
            (hTrial 9 (by omega)).1)
      · exact (not_le_of_gt hRetained3)
          (hPositive (t 3) (v 3) 13 (before 3 13) (by norm_num [t])
            (hTrial 13 (by omega)).1)
      · exact (not_le_of_gt hRetained4)
          (hPositive (t 4) (v 4) 16 (before 4 16) (by norm_num [t])
            (hTrial 16 (by omega)).1)
      · exact (not_le_of_gt hRetained5)
          (hNegative (t 5) (v 5) 23 (before 5 23) (by norm_num [t])
            (hTrial 23 (by omega)).2)
      · exact (not_le_of_gt hRetained6)
          (hNegative (t 6) (v 6) 17 (before 6 17) (by norm_num [t])
            (hTrial 17 (by omega)).2)
      · exact (not_le_of_gt hRetained7)
          (hPositive (t 7) (v 7) 3 (before 7 3) (by norm_num [t])
            (hTrial 3 (by omega)).1)
      · exact (not_le_of_gt hRetained8)
          (hNegative (t 8) (v 8) 27 (before 8 27) (by norm_num [t])
            (hTrial 27 (by omega)).2)
      · exact (not_le_of_gt hRetained9)
          (hNegative (t 9) (v 9) 25 (before 9 25) (by norm_num [t])
            (hTrial 25 (by omega)).2)
      · exact (not_le_of_gt hRetained10)
          (hNegative (t 10) (v 10) 23 (before 10 23) (by norm_num [t])
            (hTrial 23 (by omega)).2)
      · exact (not_le_of_gt hRetained11)
          (hNegative (t 11) (v 11) 19 (before 11 19) (by norm_num [t])
            (hTrial 19 (by omega)).2)
      · exact (not_le_of_gt hRetained12)
          (hNegative (t 12) (v 12) 15 (before 12 15) (by norm_num [t])
            (hTrial 15 (by omega)).2)
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_tail_of_trials_from_thirteen
#check Frankl.Literature.long_analytical_table_b_tail_of_trials_from_thirteen
