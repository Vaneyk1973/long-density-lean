import GenB0_24xc9d94621eed5
import GenB0_25xdc676ad4d89c
import GenB0_27x66b12e8a8522
import GenB0_26x832e1ed8c87d
import GenB0_28x1658807d81cb
import GenB0_29xaed223b9d0eb
import GenB0_30xa8b48d060c42
import V3Entryfb5cc8a92bdb6ea3e062b352
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytical_table_b_tail : LongTargets.B_tail := by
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
    apply long_analytical_table_b_tail_of_trials_from_twenty_four
    intro h d S Y U hLow hHigh hBounds hY hLift hRaw j hFirst hLast hBox
    change (∀ i < 31, ((trial j i).1 : ℝ) / 60000 ≤ Y i ∧
      Y i ≤ ((trial j i).2 : ℝ) / 60000) at hBox
    let c : ℝ := 2 / 3 + (128 / 33 : ℝ) * (h - 1 / 4)
    have hc : c = 2 / 3 + (128 / 33 : ℝ) * (h - 1 / 4) := rfl
    let tagged (F : ℕ → ℤ × ℤ) : List (ℕ × ℤ × ℤ) :=
      (List.range 31).map (fun i => (i, F i))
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
            (List.range 31).map (fun q => (l q, u q)))
        (hTrial : ∀ q < 31, ((trial j q).1 : ℝ) / 60000 ≤ Y q ∧
          Y q ≤ ((trial j q).2 : ℝ) / 60000) :
        ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000 := by
      have hTags : tagged (trial j) = row.map (update (t j) (v j)) :=
        (tagShift (before j) (t j) (v j)).trans (congrArg (fun xs => xs.map (update (t j) (v j))) he)
      have hMap : (List.range 31).map (trial j) = (List.range 31).map (fun q => (l q, u q)) := by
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
    let row24 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 1092), (5, 0, 1092),
      (6, 0, 2838), (7, 0, 2838), (8, 0, 2838), (9, 0, 3102), (10, 0, 3102), (11, 624, 3102),
      (12, 624, 5874), (13, 624, 5874), (14, 624, 8676), (15, 1332, 8676), (16, 2574, 8676), (17, 2574, 8994),
      (18, 3300, 8994), (19, 3300, 10200), (20, 3300, 10200), (21, 3300, 10200), (22, 3618, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 8394, 20000), (26, 8394, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq24 : tagged (before 24) = row24 := by rfl
    let row25 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 1092), (5, 0, 1092),
      (6, 0, 2838), (7, 0, 2838), (8, 0, 2838), (9, 0, 3102), (10, 0, 3102), (11, 624, 3102),
      (12, 624, 5874), (13, 624, 5874), (14, 624, 8676), (15, 1332, 8676), (16, 2574, 8676), (17, 2574, 8994),
      (18, 3300, 8994), (19, 3624, 10200), (20, 3624, 10200), (21, 3624, 10200), (22, 3624, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 8394, 20000), (26, 8394, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq25 : tagged (before 25) = row25 :=
      advance 24 row24 row25 rowEq24 (by rfl)
    let row26 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 1092), (5, 0, 1092),
      (6, 0, 2838), (7, 0, 2838), (8, 0, 2838), (9, 0, 3102), (10, 0, 3102), (11, 624, 3102),
      (12, 624, 5874), (13, 624, 5874), (14, 624, 6618), (15, 1332, 6618), (16, 2574, 6618), (17, 2574, 6618),
      (18, 3300, 6618), (19, 3624, 6618), (20, 3624, 6618), (21, 3624, 10200), (22, 3624, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 8394, 20000), (26, 8394, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq26 : tagged (before 26) = row26 :=
      advance 25 row25 row26 rowEq25 (by rfl)
    let row27 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 1092), (5, 0, 1092),
      (6, 0, 2838), (7, 0, 2838), (8, 0, 2838), (9, 0, 3102), (10, 0, 3102), (11, 624, 3102),
      (12, 624, 4482), (13, 624, 4482), (14, 624, 4482), (15, 1332, 4482), (16, 2574, 4482), (17, 2574, 6618),
      (18, 3300, 6618), (19, 3624, 6618), (20, 3624, 6618), (21, 3624, 10200), (22, 3624, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 8394, 20000), (26, 8394, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq27 : tagged (before 27) = row27 :=
      advance 26 row26 row27 rowEq26 (by rfl)
    let row28 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 1092), (5, 0, 1092),
      (6, 0, 2160), (7, 0, 2160), (8, 0, 2160), (9, 0, 2160), (10, 0, 2160), (11, 624, 2160),
      (12, 624, 2160), (13, 624, 4482), (14, 624, 4482), (15, 1332, 4482), (16, 2574, 4482), (17, 2574, 6618),
      (18, 3300, 6618), (19, 3624, 6618), (20, 3624, 6618), (21, 3624, 10200), (22, 3624, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 8394, 20000), (26, 8394, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq28 : tagged (before 28) = row28 :=
      advance 27 row27 row28 rowEq27 (by rfl)
    let row29 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 1092), (5, 0, 1092),
      (6, 0, 1524), (7, 0, 1524), (8, 0, 1524), (9, 0, 2160), (10, 0, 2160), (11, 624, 2160),
      (12, 624, 2160), (13, 624, 4482), (14, 624, 4482), (15, 1332, 4482), (16, 2574, 4482), (17, 2574, 6618),
      (18, 3300, 6618), (19, 3624, 6618), (20, 3624, 6618), (21, 3624, 10200), (22, 3624, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 8394, 20000), (26, 8394, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq29 : tagged (before 29) = row29 :=
      advance 28 row28 row29 rowEq28 (by rfl)
    let row30 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 1092), (5, 0, 1092),
      (6, 0, 1524), (7, 0, 1524), (8, 0, 1524), (9, 0, 2160), (10, 0, 2160), (11, 624, 2160),
      (12, 624, 2160), (13, 624, 4482), (14, 624, 4482), (15, 1332, 4482), (16, 2574, 4482), (17, 2574, 6618),
      (18, 3300, 6618), (19, 3624, 6618), (20, 3624, 6618), (21, 3624, 10200), (22, 3624, 20000), (23, 8406, 20000),
      (24, 8406, 20000), (25, 8406, 20000), (26, 8406, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq30 : tagged (before 30) = row30 :=
      advance 29 row29 row30 rowEq29 (by rfl)
    have hCases : j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 624,
          624, 624, 624, 1332, 2574, 2574, 3300, 3300, 3300, 3300, 3618, 5136,
          5136, 8394, 8394, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 1092, 1092, 2838, 2838, 2838, 3102, 3102, 3102,
          3624, 3624, 3624, 3624, 3624, 3624, 3624, 3624, 10200, 10200, 20000, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j24 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 24 l u row24 rowEq24 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 624,
          624, 624, 624, 1332, 2574, 2574, 3300, 3624, 6618, 6618, 6618, 6618,
          6618, 8394, 8394, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 1092, 1092, 2838, 2838, 2838, 3102, 3102, 3102,
          5874, 5874, 8676, 8676, 8676, 8994, 8994, 10200, 10200, 10200, 20000, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j25 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 25 l u row25 rowEq25 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 624,
          624, 624, 624, 1332, 4482, 4482, 4482, 4482, 4482, 4482, 4482, 5136,
          5136, 8394, 8394, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 1092, 1092, 2838, 2838, 2838, 3102, 3102, 3102,
          5874, 5874, 6618, 6618, 6618, 6618, 6618, 6618, 6618, 10200, 20000, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j26 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 26 l u row26 rowEq26 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 624,
          2160, 2160, 2160, 2160, 2574, 2574, 3300, 3624, 3624, 3624, 3624, 5136,
          5136, 8394, 8394, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 1092, 1092, 2838, 2838, 2838, 3102, 3102, 3102,
          4482, 4482, 4482, 4482, 4482, 6618, 6618, 6618, 6618, 10200, 20000, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j27 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 27 l u row27 rowEq27 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 1524, 1524, 1524, 1524,
          1524, 1524, 1524, 1524, 2574, 2574, 3300, 3624, 3624, 3624, 3624, 5136,
          5136, 8394, 8394, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 1092, 1092, 2160, 2160, 2160, 2160, 2160, 2160,
          2160, 4482, 4482, 4482, 4482, 6618, 6618, 6618, 6618, 10200, 20000, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j28 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 28 l u row28 rowEq28 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 624,
          624, 624, 624, 1332, 2574, 2574, 3300, 3624, 3624, 3624, 3624, 5136,
          5136, 8394, 8394, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 1092, 1092, 1524, 1524, 1524, 2160, 2160, 2160,
          2160, 4482, 4482, 4482, 4482, 6618, 6618, 6618, 6618, 8406, 8406, 8406,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j29 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 29 l u row29 rowEq29 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 624,
          624, 624, 624, 1332, 2574, 2574, 3300, 3624, 3624, 3624, 3624, 8406,
          8406, 8406, 8406, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 1092, 1092, 1524, 1524, 1524, 2160, 2160, 2160,
          2160, 4482, 4482, 4482, 4482, 6618, 6618, 6618, 6618, 10200, 20000, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j30 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 30 l u row30 rowEq30 (by rfl) hBox)
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_tail
#check Frankl.Literature.long_analytical_table_b_tail
