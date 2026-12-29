import GenB0_18x6d2a23cd44af
import GenB0_19x170088b3a9e3
import GenB0_17x51580fcc8a7c
import GenB0_20x826e2e7e8b51
import GenB0_21x7ba7fb984679
import GenB0_23xd5d98cf4ecc2
import GenB0_22xbd617954d440
import V3Entry2e49c5707f6b4a92dce9c027
import V3Entryd039aa70773e245ffdc148bf
import V3Entryd7ed0673ffa3c6d51db941e7
import V3Entry1592e54b202786052dfec06b
import V3Entryf2f46dbcb789e0f61921647b
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytical_table_b_tail_of_trials_from_twenty_four :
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
                ∀ j : ℕ, 24 ≤ j → j ≤ 30 →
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
    intro hSuffix
    apply long_analytical_table_b_tail_of_trials_from_thirteen
    intro h d S Y U hLow hHigh hBounds hY hLift hRaw j hFirst hLast hBox
    by_cases hLater : 24 ≤ j
    · exact hSuffix h d S Y U hLow hHigh hBounds hY hLift hRaw j hLater hLast hBox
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
    let row17 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 2838), (5, 0, 2838),
      (6, 0, 2838), (7, 0, 2838), (8, 0, 2838), (9, 0, 4050), (10, 0, 5874), (11, 0, 5874),
      (12, 0, 5874), (13, 0, 5874), (14, 0, 8676), (15, 1332, 8676), (16, 1332, 8676), (17, 1332, 8994),
      (18, 1332, 8994), (19, 2862, 10200), (20, 2862, 10200), (21, 2862, 10200), (22, 2862, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 6708, 20000), (26, 6708, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq17 : tagged (before 17) = row17 := by rfl
    let row18 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 2838), (5, 0, 2838),
      (6, 0, 2838), (7, 0, 2838), (8, 0, 2838), (9, 0, 3102), (10, 0, 3102), (11, 0, 3102),
      (12, 0, 5874), (13, 0, 5874), (14, 0, 8676), (15, 1332, 8676), (16, 1332, 8676), (17, 1332, 8994),
      (18, 1332, 8994), (19, 2862, 10200), (20, 2862, 10200), (21, 2862, 10200), (22, 2862, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 6708, 20000), (26, 6708, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq18 : tagged (before 18) = row18 :=
      advance 17 row17 row18 rowEq17 (by rfl)
    let row19 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 2838), (5, 0, 2838),
      (6, 0, 2838), (7, 0, 2838), (8, 0, 2838), (9, 0, 3102), (10, 0, 3102), (11, 624, 3102),
      (12, 624, 5874), (13, 624, 5874), (14, 624, 8676), (15, 1332, 8676), (16, 1332, 8676), (17, 1332, 8994),
      (18, 1332, 8994), (19, 2862, 10200), (20, 2862, 10200), (21, 2862, 10200), (22, 2862, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 6708, 20000), (26, 6708, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq19 : tagged (before 19) = row19 :=
      advance 18 row18 row19 rowEq18 (by rfl)
    let row20 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 2838), (5, 0, 2838),
      (6, 0, 2838), (7, 0, 2838), (8, 0, 2838), (9, 0, 3102), (10, 0, 3102), (11, 624, 3102),
      (12, 624, 5874), (13, 624, 5874), (14, 624, 8676), (15, 1332, 8676), (16, 2574, 8676), (17, 2574, 8994),
      (18, 2574, 8994), (19, 2862, 10200), (20, 2862, 10200), (21, 2862, 10200), (22, 2862, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 6708, 20000), (26, 6708, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq20 : tagged (before 20) = row20 :=
      advance 19 row19 row20 rowEq19 (by rfl)
    let row21 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 1092), (5, 0, 1092),
      (6, 0, 2838), (7, 0, 2838), (8, 0, 2838), (9, 0, 3102), (10, 0, 3102), (11, 624, 3102),
      (12, 624, 5874), (13, 624, 5874), (14, 624, 8676), (15, 1332, 8676), (16, 2574, 8676), (17, 2574, 8994),
      (18, 2574, 8994), (19, 2862, 10200), (20, 2862, 10200), (21, 2862, 10200), (22, 2862, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 6708, 20000), (26, 6708, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq21 : tagged (before 21) = row21 :=
      advance 20 row20 row21 rowEq20 (by rfl)
    let row22 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 1092), (5, 0, 1092),
      (6, 0, 2838), (7, 0, 2838), (8, 0, 2838), (9, 0, 3102), (10, 0, 3102), (11, 624, 3102),
      (12, 624, 5874), (13, 624, 5874), (14, 624, 8676), (15, 1332, 8676), (16, 2574, 8676), (17, 2574, 8994),
      (18, 3300, 8994), (19, 3300, 10200), (20, 3300, 10200), (21, 3300, 10200), (22, 3300, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 6708, 20000), (26, 6708, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq22 : tagged (before 22) = row22 :=
      advance 21 row21 row22 rowEq21 (by rfl)
    let row23 : List (ℕ × ℤ × ℤ) := [(0, 0, 1026), (1, 0, 1026), (2, 0, 1026), (3, 0, 1026), (4, 0, 1092), (5, 0, 1092),
      (6, 0, 2838), (7, 0, 2838), (8, 0, 2838), (9, 0, 3102), (10, 0, 3102), (11, 624, 3102),
      (12, 624, 5874), (13, 624, 5874), (14, 624, 8676), (15, 1332, 8676), (16, 2574, 8676), (17, 2574, 8994),
      (18, 3300, 8994), (19, 3300, 10200), (20, 3300, 10200), (21, 3300, 10200), (22, 3618, 20000), (23, 5136, 20000),
      (24, 5136, 20000), (25, 6708, 20000), (26, 6708, 20000), (27, 8934, 20000), (28, 8934, 20000), (29, 8934, 20000),
      (30, 8934, 20000)]
    have rowEq23 : tagged (before 23) = row23 :=
      advance 22 row22 row23 rowEq22 (by rfl)
    have hCases : j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨
        j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 := by omega
    clear hSuffix hLater hFirst hLast
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact long_analytical_table_b_fourteenth_trial_compressed_score
        d Y U S h hLow hHigh hBounds hY
        (hBox 15 (by omega)).1 (hBox 18 (by omega)).1 (hBox 3 (by omega)).2
        (hBox 5 (by omega)).2 (hBox 7 (by omega)).2 (hBox 9 (by omega)).2
        (hBox 13 (by omega)).2 (hBox 16 (by omega)).2
        hLift hRaw
    · exact long_analytical_table_b_fifteenth_trial_compressed_score
        d Y U S h hLow hHigh hBounds hY
        (hBox 7 (by omega)).1 (hBox 23 (by omega)).1 (hBox 25 (by omega)).1
        (hBox 27 (by omega)).1 (hBox 3 (by omega)).2 (hBox 5 (by omega)).2
        (hBox 7 (by omega)).2 (hBox 9 (by omega)).2 (hBox 13 (by omega)).2
        (hBox 16 (by omega)).2 (hBox 18 (by omega)).2
        hLift hRaw
    · exact long_analytical_table_b_sixteenth_trial_compressed_score
        d Y U S h hLow hHigh hBounds hY
        (hBox 15 (by omega)).1 (hBox 19 (by omega)).1 (hBox 21 (by omega)).1
        (hBox 3 (by omega)).2 (hBox 5 (by omega)).2 (hBox 7 (by omega)).2
        (hBox 9 (by omega)).2 (hBox 13 (by omega)).2 (hBox 16 (by omega)).2
        (hBox 18 (by omega)).2
        hLift hRaw
    · exact long_analytical_table_b_seventeenth_trial_compressed_score
        d Y U S h hLow hHigh hBounds hY
        (hBox 8 (by omega)).1 (hBox 19 (by omega)).1 (hBox 23 (by omega)).1
        (hBox 25 (by omega)).1 (hBox 27 (by omega)).1 (hBox 3 (by omega)).2
        (hBox 5 (by omega)).2 (hBox 7 (by omega)).2 (hBox 9 (by omega)).2
        (hBox 13 (by omega)).2 (hBox 16 (by omega)).2 (hBox 18 (by omega)).2
        (hBox 21 (by omega)).2
        hLift hRaw
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3102,
          3102, 3102, 3102, 3102, 3102, 3102, 3102, 3102, 3102, 3102, 3102, 5136,
          5136, 6708, 6708, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 2838, 2838, 2838, 2838, 2838, 4050, 5874, 5874,
          5874, 5874, 8676, 8676, 8676, 8994, 8994, 10200, 10200, 10200, 20000, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j17 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 17 l u row17 rowEq17 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 1332, 1332, 1332, 1332, 2862, 2862, 2862, 2862, 5136,
          5136, 6708, 6708, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([624, 624, 624, 624, 624, 624, 624, 624, 624, 624, 624, 624,
          5874, 5874, 8676, 8676, 8676, 8994, 8994, 10200, 10200, 10200, 20000, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j18 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 18 l u row18 rowEq18 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 624,
          624, 624, 624, 1332, 1332, 1332, 1332, 2862, 2862, 2862, 2862, 5136,
          5136, 6708, 6708, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 2574, 2574, 2574, 2574, 2574, 2574, 2574, 2574,
          2574, 2574, 2574, 2574, 2574, 8994, 8994, 10200, 10200, 10200, 20000, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j19 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 19 l u row19 rowEq19 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 1092, 1092, 1092, 1092, 1092, 1092, 1092,
          1092, 1092, 1092, 1332, 2574, 2574, 2574, 2862, 2862, 2862, 2862, 5136,
          5136, 6708, 6708, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 2838, 2838, 2838, 2838, 2838, 3102, 3102, 3102,
          5874, 5874, 8676, 8676, 8676, 8994, 8994, 10200, 10200, 10200, 20000, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j20 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 20 l u row20 rowEq20 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 624,
          624, 624, 624, 1332, 2574, 2574, 2574, 2862, 2862, 2862, 2862, 5136,
          5136, 6708, 6708, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 1092, 1092, 2838, 2838, 2838, 3102, 3102, 3102,
          3300, 3300, 3300, 3300, 3300, 3300, 3300, 10200, 10200, 10200, 20000, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j21 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 21 l u row21 rowEq21 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 624,
          624, 624, 624, 1332, 2574, 2574, 3300, 3300, 3300, 3300, 3300, 5136,
          5136, 6708, 6708, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 1092, 1092, 2838, 2838, 2838, 3102, 3102, 3102,
          3618, 3618, 3618, 3618, 3618, 3618, 3618, 3618, 3618, 3618, 3618, 20000,
          20000, 20000, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j22 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 22 l u row22 rowEq22 (by rfl) hBox)
    · let l (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 624,
          624, 624, 624, 1332, 2574, 2574, 3300, 3300, 3300, 3300, 3618, 5136,
          5136, 6708, 6708, 8934, 8934, 8934, 8934] : List ℤ)[q]?).getD 0
      let u (q : ℕ) : ℤ := (([1026, 1026, 1026, 1026, 1092, 1092, 2838, 2838, 2838, 3102, 3102, 3102,
          5874, 5874, 8394, 8394, 8394, 8394, 8394, 8394, 8394, 8394, 8394, 8394,
          8394, 8394, 20000, 20000, 20000, 20000, 20000] : List ℤ)[q]?).getD 0
      have hScore (hInput : ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (u q : ℝ) / 60000) :
          S ≤ (1 : ℝ) / 100 :=
        long_auto_b_r0_j23 h c hLow hHigh hc d S Y U hBounds hY hLift hRaw hInput
      exact hScore (transfer 23 l u row23 rowEq23 (by rfl) hBox)
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_tail_of_trials_from_twenty_four
#check Frankl.Literature.long_analytical_table_b_tail_of_trials_from_twenty_four
