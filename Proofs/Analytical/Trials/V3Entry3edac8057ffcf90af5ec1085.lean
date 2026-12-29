import GenA3_00x592c709d713e
import GenA3_01xca412f25ab08
import GenA3_02xf2032d0ee7ee
import GenA3_03x16a7f7df5f2f
import GenA3_04x432e2c63e9a3
import GenA3_05xa2f58fd5410b
import GenA3_06x89e38c4e1a79
import GenA3_07x7a85ef0f2bdb
import GenA3_08x8fdb8dbfa792
import GenA3_10xda86282de9c6
import GenA3_11x4fab1385b9ac
import GenA3_09xa9d57444c070
import GenA3_12xce1078fa8c41
import V3BatchLeaf0
import V3BatchLeaf1
import V3BatchLeaf2
import V3BatchLeaf3
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytic_table_a_region_three_j0_through_j12_ordered_trial_scores :
        (fun (P : ℕ → ℕ) (counts : List ℕ) (ts vs : List (List ℤ)) =>
          (fun (count : ℕ → ℕ) (t v : ℕ → ℕ → ℤ)
            (shift : ℤ → ℤ → ℕ → (ℤ × ℤ) → ℤ × ℤ) =>
            (fun initial : ℕ → ℕ → ℤ × ℤ =>
              (fun trial : ℕ → ℕ → ℕ → ℤ × ℤ =>
                ∀ (h c : ℝ), 1 / 4 ≤ h → h ≤ 1 / 3 →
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
                        ∀ j ≤ count r, (r = 3 ∧ 0 ≤ j ∧ j ≤ 12) →
                          (∀ i < 20, ((trial r j i).1 : ℝ) / 60000 ≤ Y i ∧
                            Y i ≤ ((trial r j i).2 : ℝ) / 60000) → S ≤ 67 / 2000)
                    (fun l j => ((4 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
                      (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
                    (fun q => 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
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
      intro h c hh0 hh1 hc d S Y U hData hY hLift hRaw r hr hRegion j hj hBlock hHolds
      rcases hBlock with ⟨rfl, hjStart, hjStop⟩
      have hRange : (9 : ℝ) / 32 ≤ h ∧ h ≤ 1 / 3 := hRegion.1
      let shift (s w : ℤ) (i : ℕ) (box : ℤ × ℤ) : ℤ × ℤ :=
        (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
         if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2)
      let t (j : ℕ) : ℤ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, -12, -11, -10, -9, -3, -2, 1, 2, 3, 4, 5, 9, -12, -11, -10, -9, -8, -7, -6, -3, 0] : List ℤ)[j]?).getD 0
      let v (j : ℕ) : ℤ := (([978, 3324, 4026, 7908, 8040, 8958, 11658, 16098, 16224, 9108, 7458, 7014, 6186, 192, 96, 450, 1986, 2508, 6240, 6114, 15108, 10362, 9612, 9012, 10032, 13956, 5820, 5802, 1800, 0] : List ℤ)[j]?).getD 0
      let initial (i : ℕ) : ℤ × ℤ := shift (4) 3750 i (0, 20000)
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
      have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · let l (q : ℕ) : ℤ := (([978, 978, 978, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 0) := hHolds
        have hBox := transfer (trial 0) l u
          (joinBoxes (trial 0) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j00
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 3324, 3324, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 1) := hHolds
        have hBox := transfer (trial 1) l u
          (joinBoxes (trial 1) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j01
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 4026, 4026, 4026, 4026, 4026, 4026, 4026, 4026, 4026, 4026, 4026, 4026, 4026, 4026, 4026, 4026, 4026, 4026] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 2) := hHolds
        have hBox := transfer (trial 2) l u
          (joinBoxes (trial 2) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j02
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 7908, 7908, 7908, 7908, 7908, 7908, 7908, 7908, 7908, 7908, 7908, 7908, 7908, 7908, 7908, 7908, 7908] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 4026, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 3) := hHolds
        have hBox := transfer (trial 3) l u
          (joinBoxes (trial 3) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j03
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 3750, 8040, 8040, 8040, 8040, 8040, 8040, 8040, 8040, 8040, 8040, 8040, 8040, 8040, 8040, 8040, 8040] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 4026, 7908, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 4) := hHolds
        have hBox := transfer (trial 4) l u
          (joinBoxes (trial 4) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j04
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 3750, 3750, 8958, 8958, 8958, 8958, 8958, 8958, 8958, 8958, 8958, 8958, 8958, 8958, 8958, 8958, 8958] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 4026, 7908, 8040, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 5) := hHolds
        have hBox := transfer (trial 5) l u
          (joinBoxes (trial 5) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j05
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 3750, 3750, 3750, 11658, 11658, 11658, 11658, 11658, 11658, 11658, 11658, 11658, 11658, 11658, 11658, 11658, 11658] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 4026, 7908, 8040, 8958, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 6) := hHolds
        have hBox := transfer (trial 6) l u
          (joinBoxes (trial 6) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j06
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 3750, 3750, 3750, 3750, 16098, 16098, 16098, 16098, 16098, 16098, 16098, 16098, 16098, 16098, 16098, 16098, 16098] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 4026, 7908, 8040, 8958, 11658, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 7) := hHolds
        have hBox := transfer (trial 7) l u
          (joinBoxes (trial 7) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j07
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 3750, 3750, 3750, 3750, 3750, 16224, 16224, 16224, 16224, 16224, 16224, 16224, 16224, 16224, 16224, 16224, 16224] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 4026, 7908, 8040, 8958, 11658, 16098, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 8) := hHolds
        have hBox := transfer (trial 8) l u
          (joinBoxes (trial 8) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j08
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 4026, 7908, 8040, 8958, 9108, 9108, 9108, 9108, 9108, 9108, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 9) := hHolds
        have hBox := transfer (trial 9) l u
          (joinBoxes (trial 9) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j09
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 4026, 7458, 7458, 7458, 7458, 7458, 7458, 7458, 7458, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 10) := hHolds
        have hBox := transfer (trial 10) l u
          (joinBoxes (trial 10) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j10
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 3750, 3750, 3750, 3750, 3750, 3750, 3750, 7458, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 4026, 7014, 7014, 7014, 7014, 7014, 7014, 7014, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 11) := hHolds
        have hBox := transfer (trial 11) l u
          (joinBoxes (trial 11) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j11
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 3750, 3750, 3750, 3750, 3750, 3750, 7014, 7458, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 4026, 6186, 6186, 6186, 6186, 6186, 6186, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hTrial : Holds (trial 12) := hHolds
        have hBox := transfer (trial 12) l u
          (joinBoxes (trial 12) (fun q => (l q, u q)) (by rfl) (by rfl) (by rfl) (by rfl)) hTrial
        exact long_auto_a_r3_j12
          h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
end Frankl.Literature


#print axioms Frankl.Literature.long_analytic_table_a_region_three_j0_through_j12_ordered_trial_scores
#check Frankl.Literature.long_analytic_table_a_region_three_j0_through_j12_ordered_trial_scores
