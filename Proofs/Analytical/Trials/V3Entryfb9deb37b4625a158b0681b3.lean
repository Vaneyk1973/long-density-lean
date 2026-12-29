import GenA3_13x9697edc15da2
import GenA3_14x650da91db563
import GenA3_15x44c4b79ba943
import GenA3_16xf09853b277dc
import GenA3_17xa04bf934b76f
import GenA3_18x4d7f2353a378
import GenA3_19xb920e73c5f81
import GenA3_20x1ec8020f1a70
import GenA3_21x232e3d1805b0
import GenA3_22xaa5a1f924f0e
import GenA3_23xac72ea33ba6d
import GenA3_24x1babdd4ce59d
import GenA3_25xdac59fd5de2a
import GenA3_26xf2118a3ada66
import GenA3_27x441c77981ce3
import GenA3_28xe715afe86bf7
import GenA3_29x6e5aaa067895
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
theorem long_analytic_table_a_region_three_j13_through_j29_ordered_trial_scores :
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
                        ∀ j ≤ count r, (r = 3 ∧ 13 ≤ j ∧ j ≤ 29) →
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
      let tagged (F : ℕ → ℤ × ℤ) : List (ℕ × ℤ × ℤ) :=
        (List.range 20).map (fun i => (i, F i))
      let update (s w : ℤ) (box : ℕ × ℤ × ℤ) : ℕ × ℤ × ℤ :=
        (box.1, shift s w box.1 box.2)
      have beforeStep (j : ℕ) : before (j + 1) = fun i => shift (-t j) (v j) i (before j i) := by
        funext i
        simp only [before, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have tagShift (F : ℕ → ℤ × ℤ) (s w : ℤ) :
          tagged (fun i => shift s w i (F i)) = (tagged F).map (update s w) := by
        simp only [tagged, List.map_map, update]
        rfl
      have advance (j : ℕ) (row next : List (ℕ × ℤ × ℤ))
          (he : tagged (before j) = row)
          (hn : row.map (update (-t j) (v j)) = next) :
          tagged (before (j + 1)) = next := by
        calc
          _ = tagged (fun i => shift (-t j) (v j) i (before j i)) := congrArg tagged (beforeStep j)
          _ = (tagged (before j)).map (update (-t j) (v j)) := tagShift (before j) (-t j) (v j)
          _ = row.map (update (-t j) (v j)) := congrArg (fun xs => xs.map (update (-t j) (v j))) he
          _ = next := hn
      have transfer (j : ℕ) (l u : ℕ → ℤ) (row : List (ℕ × ℤ × ℤ))
          (he : tagged (before j) = row)
          (hm : (row.map (update (t j) (v j))).map Prod.snd =
              (List.range 20).map (fun q => (l q, u q)))
          (hTrial : ∀ q < 20, ((trial j q).1 : ℝ) / 60000 ≤ Y q ∧
            Y q ≤ ((trial j q).2 : ℝ) / 60000) :
          ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000 := by
        have hTags : tagged (trial j) = row.map (update (t j) (v j)) :=
          (tagShift (before j) (t j) (v j)).trans (congrArg (fun xs => xs.map (update (t j) (v j))) he)
        have hMap : (List.range 20).map (trial j) = (List.range 20).map (fun q => (l q, u q)) := by
          calc
            _ = (tagged (trial j)).map Prod.snd := by
              simp only [tagged, List.map_map]
              rfl
            _ = (row.map (update (t j) (v j))).map Prod.snd := congrArg (fun xs => xs.map Prod.snd) hTags
            _ = _ := hm
        intro q hq
        have hAt : trial j q = (l q, u q) := by
          simpa [List.getElem?_map, List.getElem?_range, hq] using
            congrArg (fun xs : List (ℤ × ℤ) => (xs[q]?).getD (0, 0)) hMap
        simpa only [hAt] using hTrial q hq
      let row13 : List (ℕ × ℤ × ℤ) := [(0, 0, 978), (1, 0, 3324), (2, 0, 4026), (3, 3750, 7908), (4, 3750, 8040), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 16098), (8, 6186, 16224), (9, 7014, 20000), (10, 7458, 20000), (11, 9108, 20000), (12, 9108, 20000), (13, 9108, 20000), (14, 9108, 20000), (15, 9108, 20000), (16, 9108, 20000), (17, 9108, 20000), (18, 9108, 20000), (19, 9108, 20000)]
      have rowEq13 : tagged (before 13) = row13 := by rfl
      let row14 : List (ℕ × ℤ × ℤ) := [(0, 0, 978), (1, 0, 3324), (2, 192, 4026), (3, 3750, 7908), (4, 3750, 8040), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 16098), (8, 6186, 16224), (9, 7014, 20000), (10, 7458, 20000), (11, 9108, 20000), (12, 9108, 20000), (13, 9108, 20000), (14, 9108, 20000), (15, 9108, 20000), (16, 9108, 20000), (17, 9108, 20000), (18, 9108, 20000), (19, 9108, 20000)]
      have rowEq14 : tagged (before 14) = row14 :=
        advance 13 row13 row14 rowEq13 (by rfl)
      let row15 : List (ℕ × ℤ × ℤ) := [(0, 0, 978), (1, 96, 3324), (2, 192, 4026), (3, 3750, 7908), (4, 3750, 8040), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 16098), (8, 6186, 16224), (9, 7014, 20000), (10, 7458, 20000), (11, 9108, 20000), (12, 9108, 20000), (13, 9108, 20000), (14, 9108, 20000), (15, 9108, 20000), (16, 9108, 20000), (17, 9108, 20000), (18, 9108, 20000), (19, 9108, 20000)]
      have rowEq15 : tagged (before 15) = row15 :=
        advance 14 row14 row15 rowEq14 (by rfl)
      let row16 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 3324), (2, 192, 4026), (3, 3750, 7908), (4, 3750, 8040), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 16098), (8, 6186, 16224), (9, 7014, 20000), (10, 7458, 20000), (11, 9108, 20000), (12, 9108, 20000), (13, 9108, 20000), (14, 9108, 20000), (15, 9108, 20000), (16, 9108, 20000), (17, 9108, 20000), (18, 9108, 20000), (19, 9108, 20000)]
      have rowEq16 : tagged (before 16) = row16 :=
        advance 15 row15 row16 rowEq15 (by rfl)
      let row17 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 4026), (3, 3750, 7908), (4, 3750, 8040), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 16098), (8, 6186, 16224), (9, 7014, 20000), (10, 7458, 20000), (11, 9108, 20000), (12, 9108, 20000), (13, 9108, 20000), (14, 9108, 20000), (15, 9108, 20000), (16, 9108, 20000), (17, 9108, 20000), (18, 9108, 20000), (19, 9108, 20000)]
      have rowEq17 : tagged (before 17) = row17 :=
        advance 16 row16 row17 rowEq16 (by rfl)
      let row18 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 2508), (3, 3750, 7908), (4, 3750, 8040), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 16098), (8, 6186, 16224), (9, 7014, 20000), (10, 7458, 20000), (11, 9108, 20000), (12, 9108, 20000), (13, 9108, 20000), (14, 9108, 20000), (15, 9108, 20000), (16, 9108, 20000), (17, 9108, 20000), (18, 9108, 20000), (19, 9108, 20000)]
      have rowEq18 : tagged (before 18) = row18 :=
        advance 17 row17 row18 rowEq17 (by rfl)
      let row19 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 2508), (3, 3750, 6240), (4, 3750, 8040), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 16098), (8, 6186, 16224), (9, 7014, 20000), (10, 7458, 20000), (11, 9108, 20000), (12, 9108, 20000), (13, 9108, 20000), (14, 9108, 20000), (15, 9108, 20000), (16, 9108, 20000), (17, 9108, 20000), (18, 9108, 20000), (19, 9108, 20000)]
      have rowEq19 : tagged (before 19) = row19 :=
        advance 18 row18 row19 rowEq18 (by rfl)
      let row20 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 2508), (3, 3750, 6114), (4, 3750, 6114), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 16098), (8, 6186, 16224), (9, 7014, 20000), (10, 7458, 20000), (11, 9108, 20000), (12, 9108, 20000), (13, 9108, 20000), (14, 9108, 20000), (15, 9108, 20000), (16, 9108, 20000), (17, 9108, 20000), (18, 9108, 20000), (19, 9108, 20000)]
      have rowEq20 : tagged (before 20) = row20 :=
        advance 19 row19 row20 rowEq19 (by rfl)
      let row21 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 2508), (3, 3750, 6114), (4, 3750, 6114), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 15108), (8, 6186, 15108), (9, 7014, 20000), (10, 7458, 20000), (11, 9108, 20000), (12, 9108, 20000), (13, 9108, 20000), (14, 9108, 20000), (15, 9108, 20000), (16, 9108, 20000), (17, 9108, 20000), (18, 9108, 20000), (19, 9108, 20000)]
      have rowEq21 : tagged (before 21) = row21 :=
        advance 20 row20 row21 rowEq20 (by rfl)
      let row22 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 2508), (3, 3750, 6114), (4, 3750, 6114), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 15108), (8, 6186, 15108), (9, 7014, 20000), (10, 7458, 20000), (11, 10362, 20000), (12, 10362, 20000), (13, 10362, 20000), (14, 10362, 20000), (15, 10362, 20000), (16, 10362, 20000), (17, 10362, 20000), (18, 10362, 20000), (19, 10362, 20000)]
      have rowEq22 : tagged (before 22) = row22 :=
        advance 21 row21 row22 rowEq21 (by rfl)
      let row23 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 2508), (3, 3750, 6114), (4, 3750, 6114), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 15108), (8, 6186, 15108), (9, 7014, 20000), (10, 9612, 20000), (11, 10362, 20000), (12, 10362, 20000), (13, 10362, 20000), (14, 10362, 20000), (15, 10362, 20000), (16, 10362, 20000), (17, 10362, 20000), (18, 10362, 20000), (19, 10362, 20000)]
      have rowEq23 : tagged (before 23) = row23 :=
        advance 22 row22 row23 rowEq22 (by rfl)
      let row24 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 2508), (3, 3750, 6114), (4, 3750, 6114), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 15108), (8, 6186, 15108), (9, 9012, 20000), (10, 9612, 20000), (11, 10362, 20000), (12, 10362, 20000), (13, 10362, 20000), (14, 10362, 20000), (15, 10362, 20000), (16, 10362, 20000), (17, 10362, 20000), (18, 10362, 20000), (19, 10362, 20000)]
      have rowEq24 : tagged (before 24) = row24 :=
        advance 23 row23 row24 rowEq23 (by rfl)
      let row25 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 2508), (3, 3750, 6114), (4, 3750, 6114), (5, 3750, 8958), (6, 3750, 11658), (7, 3750, 15108), (8, 10032, 15108), (9, 10032, 20000), (10, 10032, 20000), (11, 10362, 20000), (12, 10362, 20000), (13, 10362, 20000), (14, 10362, 20000), (15, 10362, 20000), (16, 10362, 20000), (17, 10362, 20000), (18, 10362, 20000), (19, 10362, 20000)]
      have rowEq25 : tagged (before 25) = row25 :=
        advance 24 row24 row25 rowEq24 (by rfl)
      let row26 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 2508), (3, 3750, 6114), (4, 3750, 6114), (5, 3750, 8958), (6, 3750, 11658), (7, 13956, 15108), (8, 13956, 15108), (9, 13956, 20000), (10, 13956, 20000), (11, 13956, 20000), (12, 13956, 20000), (13, 13956, 20000), (14, 13956, 20000), (15, 13956, 20000), (16, 13956, 20000), (17, 13956, 20000), (18, 13956, 20000), (19, 13956, 20000)]
      have rowEq26 : tagged (before 26) = row26 :=
        advance 25 row25 row26 rowEq25 (by rfl)
      let row27 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 2508), (3, 3750, 6114), (4, 3750, 6114), (5, 3750, 8958), (6, 5820, 11658), (7, 13956, 15108), (8, 13956, 15108), (9, 13956, 20000), (10, 13956, 20000), (11, 13956, 20000), (12, 13956, 20000), (13, 13956, 20000), (14, 13956, 20000), (15, 13956, 20000), (16, 13956, 20000), (17, 13956, 20000), (18, 13956, 20000), (19, 13956, 20000)]
      have rowEq27 : tagged (before 27) = row27 :=
        advance 26 row26 row27 rowEq26 (by rfl)
      let row28 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 192, 2508), (3, 3750, 6114), (4, 3750, 6114), (5, 5802, 8958), (6, 5820, 11658), (7, 13956, 15108), (8, 13956, 15108), (9, 13956, 20000), (10, 13956, 20000), (11, 13956, 20000), (12, 13956, 20000), (13, 13956, 20000), (14, 13956, 20000), (15, 13956, 20000), (16, 13956, 20000), (17, 13956, 20000), (18, 13956, 20000), (19, 13956, 20000)]
      have rowEq28 : tagged (before 28) = row28 :=
        advance 27 row27 row28 rowEq27 (by rfl)
      let row29 : List (ℕ × ℤ × ℤ) := [(0, 0, 450), (1, 96, 1986), (2, 1800, 2508), (3, 3750, 6114), (4, 3750, 6114), (5, 5802, 8958), (6, 5820, 11658), (7, 13956, 15108), (8, 13956, 15108), (9, 13956, 20000), (10, 13956, 20000), (11, 13956, 20000), (12, 13956, 20000), (13, 13956, 20000), (14, 13956, 20000), (15, 13956, 20000), (16, 13956, 20000), (17, 13956, 20000), (18, 13956, 20000), (19, 13956, 20000)]
      have rowEq29 : tagged (before 29) = row29 :=
        advance 28 row28 row29 rowEq28 (by rfl)
      have hCases : j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨ j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · let l (q : ℕ) : ℤ := (([0, 0, 0, 3750, 3750, 3750, 3750, 3750, 6186, 7014, 7458, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([192, 192, 192, 7908, 8040, 8958, 11658, 16098, 16224, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j13 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 13 l u row13 rowEq13 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 0, 192, 3750, 3750, 3750, 3750, 3750, 6186, 7014, 7458, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([96, 96, 4026, 7908, 8040, 8958, 11658, 16098, 16224, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j14 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 14 l u row14 rowEq14 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([450, 450, 450, 3750, 3750, 3750, 3750, 3750, 6186, 7014, 7458, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([978, 3324, 4026, 7908, 8040, 8958, 11658, 16098, 16224, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j15 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 15 l u row15 rowEq15 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 1986, 1986, 3750, 3750, 3750, 3750, 3750, 6186, 7014, 7458, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 3324, 4026, 7908, 8040, 8958, 11658, 16098, 16224, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j16 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 16 l u row16 rowEq16 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 2508, 3750, 3750, 3750, 3750, 3750, 6186, 7014, 7458, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 4026, 7908, 8040, 8958, 11658, 16098, 16224, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j17 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 17 l u row17 rowEq17 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 192, 6240, 6240, 6240, 6240, 6240, 6240, 7014, 7458, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 2508, 7908, 8040, 8958, 11658, 16098, 16224, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j18 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 18 l u row18 rowEq18 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 192, 3750, 6114, 6114, 6114, 6114, 6186, 7014, 7458, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 2508, 6240, 8040, 8958, 11658, 16098, 16224, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j19 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 19 l u row19 rowEq19 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 192, 3750, 3750, 3750, 3750, 3750, 15108, 15108, 15108, 15108, 15108, 15108, 15108, 15108, 15108, 15108, 15108, 15108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 2508, 6114, 6114, 8958, 11658, 16098, 16224, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j20 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 20 l u row20 rowEq20 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 192, 3750, 3750, 3750, 3750, 3750, 6186, 7014, 7458, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108, 9108] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 2508, 6114, 6114, 8958, 10362, 10362, 10362, 10362, 10362, 10362, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j21 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 21 l u row21 rowEq21 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 192, 3750, 3750, 3750, 3750, 3750, 6186, 7014, 7458, 10362, 10362, 10362, 10362, 10362, 10362, 10362, 10362, 10362] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 2508, 6114, 6114, 8958, 9612, 9612, 9612, 9612, 9612, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j22 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 22 l u row22 rowEq22 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 192, 3750, 3750, 3750, 3750, 3750, 6186, 7014, 9612, 10362, 10362, 10362, 10362, 10362, 10362, 10362, 10362, 10362] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 2508, 6114, 6114, 8958, 9012, 9012, 9012, 9012, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j23 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 23 l u row23 rowEq23 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 192, 3750, 3750, 3750, 3750, 3750, 6186, 9012, 9612, 10362, 10362, 10362, 10362, 10362, 10362, 10362, 10362, 10362] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 2508, 6114, 6114, 8958, 10032, 10032, 10032, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j24 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 24 l u row24 rowEq24 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 192, 3750, 3750, 3750, 3750, 3750, 10032, 10032, 10032, 10362, 10362, 10362, 10362, 10362, 10362, 10362, 10362, 10362] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 2508, 6114, 6114, 8958, 11658, 13956, 15108, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j25 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 25 l u row25 rowEq25 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 192, 3750, 3750, 3750, 3750, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 2508, 5820, 5820, 5820, 5820, 15108, 15108, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j26 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 26 l u row26 rowEq26 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 192, 3750, 3750, 3750, 5820, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 2508, 5802, 5802, 5802, 11658, 15108, 15108, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j27 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 27 l u row27 rowEq27 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 192, 3750, 3750, 5802, 5820, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1800, 1800, 6114, 6114, 8958, 11658, 15108, 15108, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j28 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 28 l u row28 rowEq28 (by rfl) hHolds)
      · let l (q : ℕ) : ℤ := (([0, 96, 1800, 3750, 3750, 5802, 5820, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956, 13956] : List ℤ)[q]?).getD 0
        let u (q : ℕ) : ℤ := (([450, 1986, 2508, 6114, 6114, 8958, 11658, 15108, 15108, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
        have hScore (hBox : ∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
            S ≤ (67 : ℝ) / 2000 :=
          long_auto_a_r3_j29 h c hRange.1 hRange.2 hc d S Y U hData hY hLift hRaw hBox
        exact hScore (transfer 29 l u row29 rowEq29 (by rfl) hHolds)
end Frankl.Literature


#print axioms Frankl.Literature.long_analytic_table_a_region_three_j13_through_j29_ordered_trial_scores
#check Frankl.Literature.long_analytic_table_a_region_three_j13_through_j29_ordered_trial_scores
