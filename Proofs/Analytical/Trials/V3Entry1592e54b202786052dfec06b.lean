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
theorem long_analytical_table_b_sixteenth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower15 : 1332 / 60000 ≤ Y 15) (hLower19 : 2862 / 60000 ≤ Y 19) (hLower21 : 10200 / 60000 ≤ Y 21) (hUpper3 : Y 3 ≤ 1026 / 60000) (hUpper5 : Y 5 ≤ 2940 / 60000) (hUpper7 : Y 7 ≤ 3036 / 60000) (hUpper9 : Y 9 ≤ 4050 / 60000) (hUpper13 : Y 13 ≤ 5874 / 60000) (hUpper16 : Y 16 ≤ 8676 / 60000) (hUpper18 : Y 18 ≤ 8994 / 60000) :
        (fun (P K : ℕ → ℕ) (c : ℝ) =>
        (∀ q < 31, ∀ lo hi s b : ℝ,
          ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
            ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
              (if q + 1 = 31 then h ≤ hi else Y (q + 1) ≤ hi))) →
          (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
            lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
            s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
              (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
          s * Y q + b ≤ U q) →
        (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
            (∀ t < 24, S ≤ ((1 : ℝ) / 3 + 7) * h / 512 + ∑ q ∈ Finset.range 31,
              ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
                (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) →
            S ≤ (1 : ℝ) / 100)
            (fun l j => ((1 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
              (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
            (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
          (fun q => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 
            64, 96, 128, 256, 512] : List ℕ)[q]?.getD 0)
          (fun q => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[q]?.getD 0)
          (2 / 3 + (128 / 33) * (h - 1 / 4)) := by
    let P (i : ℕ) : ℕ := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64, 
      96, 128, 256, 512] : List ℕ)[i]?.getD 0
    let p (i : ℕ) : ℕ := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 2, 3, 1, 1] : List ℕ)[i]?.getD 0
    let D (i : ℕ) : ℕ := ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 32, 32, 128, 256] : List ℕ)[i]?.getD 0
    let j (i : ℕ) : ℕ := ([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 209664, 174720, 147840, 
      126720, 109824, 96096, 160160, 128128, 104832, 87360, 73920, 63360, 54912, 48048, 144144, 96096, 68640, 
      51480, 120120, 60060, 90090, 45045] : List ℕ)[i]?.getD 0
    let K (i : ℕ) : ℕ := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?.getD 0
    let g (i : ℕ) : ℕ := ([0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32, 35, 40, 45, 52, 57, 64, 71, 80, 100, 128, 156, 
      192, 304, 448, 1024, 2304] : List ℕ)[i]?.getD 0
    let N (q : ℕ) : ℕ := p q * P (q + 1)
    let c : ℝ := 2 / 3 + (128 / 33) * (h - 1 / 4)
    let A (l j : ℕ) : ℝ := ((1 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
      (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    intro hLift hCuts
    obtain ⟨hFirst, hLast, hMono, hBlock, hCut⟩ := long_table_b_g_shared_aligned_knots_scales_and_doubles
    change P 0 = 1 at hFirst
    change P 31 = 512 at hLast
    change StrictMonoOn P (Set.Icc 0 31) at hMono
    have hBlocks (q : ℕ) (hq : q < 31) :
        1 ≤ p q ∧ 1 ≤ D q ∧ P q = p q * D q ∧ P (q + 1) = (p q + 1) * D q := by
      obtain ⟨hp, _, hd, _, _, hStart, hEnd, _⟩ := hBlock q hq
      exact ⟨hp, hd, hStart, hEnd⟩
    have hNj (q : ℕ) (hq : q < 31) : N q * j q = 23063040 := by
      obtain ⟨_, _, _, _, _, _, _, hScale⟩ := hBlock q hq
      exact hScale
    have hG : ∀ i ≤ 31, g i = LongAudit.F (P i) (P i) :=
      long_table_b_g_shared_knot_popcount_prefixes
    let pairs : List (ℕ × ℕ) := [(1, 26205379200), (3, 15870254400), (7, 11829898080), (15, 14390616240), (17, 3775611840),
      (18, 22205589120)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [1, 3, 7, 15, 17, 18] at hIndex
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hIndex
      have ht : entry.1 < 24 := by omega
      exact ⟨(hCut entry.1 ht).1, hCuts entry.1 ht⟩
    let block (q : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
      (q, p q, P q, P (q + 1), g q, g (q + 1))
    let rowV (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (k ell : ℕ) : ℤ :=
      let (q, p, _, right, g, gNext) := row
      let N := p * right
      (ell : ℤ) * (N : ℤ) + 6 * (ell : ℤ) *
        (((p : ℤ) + 1) ^ 2 * (g : ℤ) - (p : ℤ) ^ 2 * (gNext : ℤ) -
          (N : ℤ) * (if k ≤ q then (1 : ℤ) else 0))
    let rowT (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (k ell : ℕ) : ℤ :=
      let (_, p, left, right, g, gNext) := row
      2 * ((p : ℤ) ^ 2 * (gNext : ℤ) * ((min ell (2 * ell - right) : ℕ) : ℤ) -
        ((p : ℤ) + 1) ^ 2 * (g : ℤ) * ((min ell (2 * ell - left) : ℕ) : ℤ))
    let rowQ (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (k ell : ℕ) : ℤ :=
      -(ell : ℤ) * (if k ≤ row.1 then (1 : ℤ) else 0)
    let cuts : List (ℕ × ℕ × ℤ) := [(1, 2, 26205379200), (3, 4, 15870254400), (7, 8, 11829898080), (15, 16, 14390616240),
      (19, 24, 3775611840), (21, 28, 22205589120)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153152000000
    let kappa : ℤ := 638846208000000000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-4612608000000, 2306304000000, 0), (11951036697600, -2725590067200, -52410758400),
      (-17611398604800, 7128785664000, -52410758400), (147534266880000, -46568890368000, -115891776000)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(48328600320000, -16403298912000, -115891776000), (150686984448000, -50905952697600, -115891776000),
      (-57390068736000, 6611712307200, -115891776000), (960725249003520, -310117813125120, -210530960640)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(578204481254400, -203069807740800, -210530960640), (783571165977600, -273349751875200, -210530960640),
      (179205079173120, -113355856373760, -210530960640), (1449644076840960, -494689062067200, -210530960640)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(581919198981120, -270153906422400, -210530960640), (924783853593600, -394605910258560, -210530960640),
      (-247813287321600, -109265672355840, -210530960640), (2220676283105280, -792545133219840, -440780820480)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1530441193881600, -661699086048000, -440780820480),
      (2024292836966400, -860870922912000, -440780820480), (906990764359680, -684143310090240, -440780820480),
      (3377979999313920, -1556329087272960, -531395504640)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(1722312217866240, -1349252212788480, -531395504640),
      (927134208000000, -2977933431432960, -1153152000000),
      (-1549836288000000, -3144049660477440, -1153152000000),
      (1845043200000000, -1139793887232000, -1153152000000)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(1383782400000000, -1638632945664000, -1153152000000),
      (2601510912000000, -2228375279370240, -1153152000000), (1402232832000000, 0, -1153152000000),
      (2435457024000000, 0, -1153152000000)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(3542482944000000, 0, -1153152000000), (3837689856000000, 0, -1153152000000),
      (9446621184000000, 0, -1153152000000)]
    let blocks := block0 ++ block4 ++ block8 ++ block12 ++ block16 ++ block20 ++ block24 ++ block28
    let results := result0 ++ result4 ++ result8 ++ result12 ++ result16 ++ result20 ++ result24 ++ result28
    have hBlockData : (List.range 31).map block = blocks := by rfl
    have hResult0 : block0.map rowTriple = result0 := by
      norm_num [block0, result0, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult4 : block4.map rowTriple = result4 := by
      norm_num [block4, result4, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult8 : block8.map rowTriple = result8 := by
      norm_num [block8, result8, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult12 : block12.map rowTriple = result12 := by
      norm_num [block12, result12, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult16 : block16.map rowTriple = result16 := by
      norm_num [block16, result16, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult20 : block20.map rowTriple = result20 := by
      norm_num [block20, result20, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult24 : block24.map rowTriple = result24 := by
      norm_num [block24, result24, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult28 : block28.map rowTriple = result28 := by
      norm_num [block28, result28, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResults : blocks.map rowTriple = results := by
      simp only [blocks, results, List.map_append, hResult0, hResult4, hResult8, hResult12, hResult16, hResult20, hResult24, hResult28]
    let V (q : ℕ) : ℤ := ((results[q]?).getD (0, 0, 0)).1
    let T (q : ℕ) : ℤ := ((results[q]?).getD (0, 0, 0)).2.1
    let Q (q : ℕ) : ℤ := ((results[q]?).getD (0, 0, 0)).2.2
    let l (q : ℕ) : ℤ := if q ≤ 14 then 0 else if q ≤ 18 then 1332 else if q ≤ 20 then 2862 else 10200
    let r (q : ℕ) : ℤ := if q ≤ 3 then 1026 else if q ≤ 5 then 2940 else if q ≤ 7 then 3036 else if q ≤ 9 then 4050 else if q ≤ 13 then 5874 else if q ≤ 16 then 8676 else if q ≤ 18 then 8994 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · by_cases hl0 : q ≤ 14
        · simpa [l, ite_eq_left hl0] using (hBounds q hq).1
        · by_cases hl1 : q ≤ 18
          · have hb := hLower15.trans (hOrder 15 q (by omega) hq)
            simpa [l, ite_eq_right hl0, ite_eq_left hl1] using hb
          · by_cases hl2 : q ≤ 20
            · have hb := hLower19.trans (hOrder 19 q (by omega) hq)
              simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_left hl2] using hb
            · have hb := hLower21.trans (hOrder 21 q (by omega) hq)
              simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_right hl2] using hb
      · by_cases hr0 : q ≤ 3
        · have hb := (hOrder q 3 (by omega) (by omega)).trans hUpper3
          simpa [r, ite_eq_left hr0] using hb
        · by_cases hr1 : q ≤ 5
          · have hb := (hOrder q 5 (by omega) (by omega)).trans hUpper5
            simpa [r, ite_eq_right hr0, ite_eq_left hr1] using hb
          · by_cases hr2 : q ≤ 7
            · have hb := (hOrder q 7 (by omega) (by omega)).trans hUpper7
              simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_left hr2] using hb
            · by_cases hr3 : q ≤ 9
              · have hb := (hOrder q 9 (by omega) (by omega)).trans hUpper9
                simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_left hr3] using hb
              · by_cases hr4 : q ≤ 13
                · have hb := (hOrder q 13 (by omega) (by omega)).trans hUpper13
                  simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_left hr4] using hb
                · by_cases hr5 : q ≤ 16
                  · have hb := (hOrder q 16 (by omega) (by omega)).trans hUpper16
                    simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4, ite_eq_left hr5] using hb
                  · by_cases hr6 : q ≤ 18
                    · have hb := (hOrder q 18 (by omega) (by omega)).trans hUpper18
                      simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4, ite_eq_right hr5, ite_eq_left hr6] using hb
                    · simp only [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4, ite_eq_right hr5, ite_eq_right hr6]
                      linarith only [(hBounds q hq).2.1, hHigh]
    have hSingleton (q : ℕ) (_ : q < 31) (hq : q < 15) : P (q + 1) = P q + 1 := by
      have hTable : (List.range 15).map (fun q => P (q + 1)) =
          (List.range 15).map (fun q => P q + 1) := by rfl
      simpa [List.getElem?_map, List.getElem?_range, hq] using
        congrArg (fun values : List ℕ => (values[q]?).getD 0) hTable
    let pieceResidual (X : ℕ → ℤ) (K I : ℕ → ℕ) (slope intercept : ℤ) (t : ℕ) : ℤ :=
      let D := (2 : ℤ) ^ K t
      let J := (2 : ℤ) ^ I t
      let w (u : ℤ) := if K t = 0 then u else |D * u - 61440000|
      let line (u : ℤ) := if K t = 0 then slope * u + intercept else
        D * (slope * u + intercept) - 100000 * (((K t : ℤ) - 2) * D * u + 2 * max 0 (61440000 - D * u))
      let tests (u : ℤ) := max 0 (J * w u - 61440000) +
        max 0 (J * line u - 100000 * min (J * (I t : ℤ) * w u) (61440000 + J * ((I t : ℤ) - 3) * w u))
      let DL := D * X t
      let DR := D * X (t + 1)
      let side := if K t = 0 then 0 else
        min (max 0 (2 * 61440000 - 3 * DL) + max 0 (DR - 61440000))
          (max 0 (61440000 - DL) + max 0 (3 * DR - 4 * 61440000))
      tests (X t) + tests (X (t + 1)) + side
    let Profile := ℤ × ℤ × List ℤ × List ℕ × List ℕ
    let pieces (ks : List ℕ) := (ks.length - 1) + 1
    let profilePiece (profile : Profile) (q : ℕ) : ℤ :=
      let (m, b, X, k, i) := profile
      pieceResidual (fun j => (X[j]?).getD 0) (fun j => (k[j]?).getD 0) (fun j => (i[j]?).getD 0) m b q
    let profileError (profile : Profile) : ℤ :=
      ((List.range (pieces profile.2.2.2.1)).map (profilePiece profile)).sum
    let profile0 : Profile := (0, 0, [0, 20480000], [0], [0])
    have hPiece0at0 : profilePiece profile0 0 = 0 := by
      norm_num [profilePiece, profile0, pieceResidual, abs, max_def, min_def]
    have hProf0 : profileError profile0 = 0 := by
      change profilePiece profile0 0 + (0) = 0
      simp only [hPiece0at0, add_zero]
    let profile2 : Profile := (263800, -73728000, [0, 2560000, 3010560], [0, 4], [3, 1])
    have hPiece2at0 : profilePiece profile2 0 = 0 := by
      norm_num [profilePiece, profile2, pieceResidual, abs, max_def, min_def]
    have hPiece2at1 : profilePiece profile2 1 = 0 := by
      norm_num [profilePiece, profile2, pieceResidual, abs, max_def, min_def]
    have hProf2 : profileError profile2 = 0 := by
      change profilePiece profile2 0 + (profilePiece profile2 1 + (0)) = 0
      simp only [hPiece2at0, hPiece2at1, add_zero]
    let profile4 : Profile := (200000, 0, [0, 4147200], [0], [2])
    have hPiece4at0 : profilePiece profile4 0 = 0 := by
      norm_num [profilePiece, profile4, pieceResidual, abs, max_def, min_def]
    have hProf4 : profileError profile4 = 0 := by
      change profilePiece profile4 0 + (0) = 0
      simp only [hPiece4at0, add_zero]
    let profile8 : Profile := (163800, 0, [0, 5822592, 6014976], [0, 3], [2, 1])
    have hPiece8at0 : profilePiece profile8 0 = 0 := by
      norm_num [profilePiece, profile8, pieceResidual, abs, max_def, min_def]
    have hPiece8at1 : profilePiece profile8 1 = 0 := by
      norm_num [profilePiece, profile8, pieceResidual, abs, max_def, min_def]
    have hProf8 : profileError profile8 = 0 := by
      change profilePiece profile8 0 + (profilePiece profile8 1 + (0)) = 0
      simp only [hPiece8at0, hPiece8at1, add_zero]
    let profile21 : Profile := (400000, 0, [0, 1118208], [0], [4])
    have hPiece21at0 : profilePiece profile21 0 = 0 := by
      norm_num [profilePiece, profile21, pieceResidual, abs, max_def, min_def]
    have hProf21 : profileError profile21 = 0 := by
      change profilePiece profile21 0 + (0) = 0
      simp only [hPiece21at0, add_zero]
    let profile22 : Profile := (100000, 0, [0, 9148416], [0], [1])
    have hPiece22at0 : profilePiece profile22 0 = 0 := by
      norm_num [profilePiece, profile22, pieceResidual, abs, max_def, min_def]
    have hProf22 : profileError profile22 = 0 := by
      change profilePiece profile22 0 + (0) = 0
      simp only [hPiece22at0, add_zero]
    let profile36 : Profile := (-62600, 961536000000, [2930688, 3840000, 15360000, 20480000], [4, 0, 0], [1, 2, 0])
    have hPiece36at0 : profilePiece profile36 0 = 0 := by
      norm_num [profilePiece, profile36, pieceResidual, abs, max_def, min_def]
    have hPiece36at1 : profilePiece profile36 1 = 0 := by
      norm_num [profilePiece, profile36, pieceResidual, abs, max_def, min_def]
    have hPiece36at2 : profilePiece profile36 2 = 0 := by
      norm_num [profilePiece, profile36, pieceResidual, abs, max_def, min_def]
    have hProf36 : profileError profile36 = 0 := by
      change profilePiece profile36 0 + (profilePiece profile36 1 + (profilePiece profile36 2 + (0))) = 0
      simp only [hPiece36at0, hPiece36at1, hPiece36at2, add_zero]
    let profile37 : Profile := (564900, -158310297600, [0, 960038, 1050624], [0, 6], [4, 2])
    have hPiece37at0 : profilePiece profile37 0 = 0 := by
      norm_num [profilePiece, profile37, pieceResidual, abs, max_def, min_def]
    have hPiece37at1 : profilePiece profile37 1 = 0 := by
      norm_num [profilePiece, profile37, pieceResidual, abs, max_def, min_def]
    have hProf37 : profileError profile37 = 0 := by
      change profilePiece profile37 0 + (profilePiece profile37 1 + (0)) = 0
      simp only [hPiece37at0, hPiece37at1, add_zero]
    let profile38 : Profile := (200000, -768000000000, [0, 7680000, 8884224], [0, 3], [1, 1])
    have hPiece38at0 : profilePiece profile38 0 = 0 := by
      norm_num [profilePiece, profile38, pieceResidual, abs, max_def, min_def]
    have hPiece38at1 : profilePiece profile38 1 = 0 := by
      norm_num [profilePiece, profile38, pieceResidual, abs, max_def, min_def]
    have hProf38 : profileError profile38 = 0 := by
      change profilePiece profile38 0 + (profilePiece profile38 1 + (0)) = 0
      simp only [hPiece38at0, hPiece38at1, add_zero]
    let profile39 : Profile := (-37200, 571136409600, [1363968, 3840000, 15360000, 20480000], [0, 0, 0], [4, 2, 0])
    have hPiece39at0 : profilePiece profile39 0 = 0 := by
      norm_num [profilePiece, profile39, pieceResidual, abs, max_def, min_def]
    have hPiece39at1 : profilePiece profile39 1 = 0 := by
      norm_num [profilePiece, profile39, pieceResidual, abs, max_def, min_def]
    have hPiece39at2 : profilePiece profile39 2 = 0 := by
      norm_num [profilePiece, profile39, pieceResidual, abs, max_def, min_def]
    have hProf39 : profileError profile39 = 0 := by
      change profilePiece profile39 0 + (profilePiece profile39 1 + (profilePiece profile39 2 + (0))) = 0
      simp only [hPiece39at0, hPiece39at1, hPiece39at2, add_zero]
    let profile44 : Profile := (151000, -391680000000, [1363968, 7680000, 9209856], [0, 3], [1, 1])
    have hPiece44at0 : profilePiece profile44 0 = 0 := by
      norm_num [profilePiece, profile44, pieceResidual, abs, max_def, min_def]
    have hPiece44at1 : profilePiece profile44 1 = 0 := by
      norm_num [profilePiece, profile44, pieceResidual, abs, max_def, min_def]
    have hProf44 : profileError profile44 = 0 := by
      change profilePiece profile44 0 + (profilePiece profile44 1 + (0)) = 0
      simp only [hPiece44at0, hPiece44at1, add_zero]
    let profile46 : Profile := (261800, -127795200, [0, 2934025, 3108864], [0, 4], [3, 1])
    have hPiece46at0 : profilePiece profile46 0 = 0 := by
      norm_num [profilePiece, profile46, pieceResidual, abs, max_def, min_def]
    have hPiece46at1 : profilePiece profile46 1 = 0 := by
      norm_num [profilePiece, profile46, pieceResidual, abs, max_def, min_def]
    have hProf46 : profileError profile46 = 0 := by
      change profilePiece profile46 0 + (profilePiece profile46 1 + (0)) = 0
      simp only [hPiece46at0, hPiece46at1, add_zero]
    let profile47 : Profile := (-200000, 3072000000000, [10444800, 20480000], [0], [1])
    have hPiece47at0 : profilePiece profile47 0 = 0 := by
      norm_num [profilePiece, profile47, pieceResidual, abs, max_def, min_def]
    have hProf47 : profileError profile47 = 0 := by
      change profilePiece profile47 0 + (0) = 0
      simp only [hPiece47at0, add_zero]
    let profile48 : Profile := (-97200, 1492992000000, [10444800, 15360000, 20480000], [0, 0], [1, 0])
    have hPiece48at0 : profilePiece profile48 0 = 0 := by
      norm_num [profilePiece, profile48, pieceResidual, abs, max_def, min_def]
    have hPiece48at1 : profilePiece profile48 1 = 0 := by
      norm_num [profilePiece, profile48, pieceResidual, abs, max_def, min_def]
    have hProf48 : profileError profile48 = 0 := by
      change profilePiece profile48 0 + (profilePiece profile48 1 + (0)) = 0
      simp only [hPiece48at0, hPiece48at1, add_zero]
    let profile49 : Profile := (-159600, 2451456000000, [10444800, 15360000, 20480000], [0, 0], [1, 0])
    have hPiece49at0 : profilePiece profile49 0 = 0 := by
      norm_num [profilePiece, profile49, pieceResidual, abs, max_def, min_def]
    have hPiece49at1 : profilePiece profile49 1 = 0 := by
      norm_num [profilePiece, profile49, pieceResidual, abs, max_def, min_def]
    have hProf49 : profileError profile49 = 0 := by
      change profilePiece profile49 0 + (profilePiece profile49 1 + (0)) = 0
      simp only [hPiece49at0, hPiece49at1, add_zero]
    let profiles : List Profile := [profile0, profile2, profile4, profile8, profile21, profile22, profile36, profile37, profile38, profile39, profile44, profile46, profile47, profile48, profile49]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (263800, -73728000, 0, 3010560), (200000, 0, 0, 4147200), (163800, 0, 0, 6014976),
      (400000, 0, 0, 1118208), (100000, 0, 0, 9148416), (-62600, 961536000000, 2930688, 20480000),
      (564900, -158310297600, 0, 1050624), (200000, -768000000000, 0, 8884224),
      (-37200, 571136409600, 1363968, 20480000), (151000, -391680000000, 1363968, 9209856),
      (261800, -127795200, 0, 3108864), (-200000, 3072000000000, 10444800, 20480000),
      (-97200, 1492992000000, 10444800, 20480000), (-159600, 2451456000000, 10444800, 20480000)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf2, hProf4, hProf8, hProf21, hProf22, hProf36, hProf37, hProf38, hProf39, hProf44, hProf46, hProf47, hProf48, hProf49]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([0, 4, 4, 7, 1, 1, 11, 11, 2, 2, 3, 3, 3, 3, 5, 8, 10, 10, 9, 9, 6, 6, 12, 13, 12, 14, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
    let assigned (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (descriptors[assignment q]?).getD (0, 0, 0, 0)
    have hAssignedMem (q : ℕ) (hq : q < 31) : assigned q ∈ descriptors := by
      let bad (q : ℕ) : ℕ := assignment q + 1 - descriptors.length
      have hTable : (List.range 31).map bad = List.replicate 31 0 := by rfl
      have hBad : bad q ∈ (List.range 31).map bad :=
        List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩
      rw [hTable] at hBad
      have hz : bad q = 0 := (List.mem_replicate.mp hBad).2
      change assignment q + 1 - descriptors.length = 0 at hz
      have hIndex : assignment q < descriptors.length := by omega
      simpa only [assigned, List.getElem?_eq_getElem hIndex, Option.getD_some] using
        (List.getElem_mem hIndex)
    let m (q : ℕ) : ℤ := (assigned q).1
    let b (q : ℕ) : ℤ := (assigned q).2.1
    let badInterval (q : ℕ) : ℤ :=
      max 0 ((assigned q).2.2.1 - 1024 * l (if q < 15 then q else q - 1)) +
        max 0 (1024 * (if q < 15 then r q else if q + 1 = 31 then 20000 else r (q + 1)) - (assigned q).2.2.2)
    have hInterval : (List.range 31).map badInterval = List.replicate 31 0 := by rfl
    have hU := long_averaged_defect_of_signed_profile_assignments
      d 31 15 (by omega) P hSingleton h 20000 hHigh (by linarith only [hHigh])
      Y U hLift l r m b assigned hBox
      (fun q hq a ha => hProfiles (assigned q) (hAssignedMem q hq) d a ha) rfl hInterval
    let Cfix (H : ℤ) : ℤ :=
      W * (23998004110080000000000000 * (1 + 21) * H - 1769324847027978240000000000 * 20) +
      3686093431308288000000 * kappa * H +
      24972948000 * ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum
    let drow (C : ℤ) (i : ℕ) : ℤ :=
      10000000 * (3696 * V i + C * T i) * (j i : ℤ) ^ 2 +
      25572298752000 * (j i : ℤ) * Q i * m i -
      (if i = 31 - 1 then 5897749490093260800 * kappa else 0)
    let endpointInput (i : ℕ) : ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ :=
      (i, V i, T i, Q i, m i, b i, j i)
    let variableTerm (C : ℤ) (row : ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) : ℤ :=
      let (i, V, T, Q, m, _, j) := row
      10000000 * (3696 * V + C * T) * (j : ℤ) ^ 2 + 25572298752000 * (j : ℤ) * Q * m -
        (if i = 31 - 1 then 5897749490093260800 * kappa else 0)
    let constantTerm (row : ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) : ℤ :=
      let (_, _, _, Q, _, b, j) := row
      Q * (j : ℤ) * b
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -4612608000000, 2306304000000, 0, 0, 0, 11531520),
      (1, 11951036697600, -2725590067200, -52410758400, 400000, 0, 3843840),
      (2, -17611398604800, 7128785664000, -52410758400, 400000, 0, 1921920),
      (3, 147534266880000, -46568890368000, -115891776000, 564900, -158310297600, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 48328600320000, -16403298912000, -115891776000, 263800, -73728000, 768768),
      (5, 150686984448000, -50905952697600, -115891776000, 263800, -73728000, 549120),
      (6, -57390068736000, 6611712307200, -115891776000, 261800, -127795200, 411840),
      (7, 960725249003520, -310117813125120, -210530960640, 261800, -127795200, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 578204481254400, -203069807740800, -210530960640, 200000, 0, 256256),
      (9, 783571165977600, -273349751875200, -210530960640, 200000, 0, 209664),
      (10, 179205079173120, -113355856373760, -210530960640, 163800, 0, 174720),
      (11, 1449644076840960, -494689062067200, -210530960640, 163800, 0, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 581919198981120, -270153906422400, -210530960640, 163800, 0, 126720),
      (13, 924783853593600, -394605910258560, -210530960640, 163800, 0, 109824),
      (14, -247813287321600, -109265672355840, -210530960640, 100000, 0, 96096),
      (15, 2220676283105280, -792545133219840, -440780820480, 200000, -768000000000, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1530441193881600, -661699086048000, -440780820480, 151000, -391680000000, 128128),
      (17, 2024292836966400, -860870922912000, -440780820480, 151000, -391680000000, 104832),
      (18, 906990764359680, -684143310090240, -440780820480, -37200, 571136409600, 87360),
      (19, 3377979999313920, -1556329087272960, -531395504640, -37200, 571136409600, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 1722312217866240, -1349252212788480, -531395504640, -62600, 961536000000, 63360),
      (21, 927134208000000, -2977933431432960, -1153152000000, -62600, 961536000000, 54912),
      (22, -1549836288000000, -3144049660477440, -1153152000000, -200000, 3072000000000, 48048),
      (23, 1845043200000000, -1139793887232000, -1153152000000, -97200, 1492992000000, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 1383782400000000, -1638632945664000, -1153152000000, -200000, 3072000000000, 96096),
      (25, 2601510912000000, -2228375279370240, -1153152000000, -159600, 2451456000000, 68640),
      (26, 1402232832000000, 0, -1153152000000, 0, 0, 51480),
      (27, 2435457024000000, 0, -1153152000000, 0, 0, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 3542482944000000, 0, -1153152000000, 0, 0, 60060),
      (29, 3837689856000000, 0, -1153152000000, 0, 0, 90090),
      (30, 9446621184000000, 0, -1153152000000, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -974899455165274850014003200000 := by
      rw [hConstantMap]
      norm_num [endInputs, endInput0, endInput4, endInput8, endInput12, endInput16, endInput20, endInput24, endInput28, constantTerm]
    let sumPrefix (p : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range p).map f).sum
    have hTakeSum (row : List ℤ) (i : ℕ) :
        sumPrefix i (fun q => (row[q]?).getD 0) = (row.take i).sum := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change ((List.range (i + 1)).map (fun q => (row[q]?).getD 0)).sum = (row.take (i + 1)).sum
        rw [List.range_succ, List.map_append, List.sum_append, List.take_add_one, List.sum_append]
        change sumPrefix i (fun q => (row[q]?).getD 0) + [(row[i]?).getD 0].sum =
          (row.take i).sum + (row[i]?).toList.sum
        rw [ih]
        cases he : row[i]? <;> simp
    have hPrefix (row : List ℤ) (i : ℕ) :
        sumPrefix i (fun q => (row[q]?).getD 0) =
          ((row.scanl (· + ·) 0)[min i row.length]?).getD 0 := by
      rw [List.getElem?_scanl, ite_eq_left (Nat.min_le_right i row.length), hTakeSum]
      change (row.take i).sum = (row.take (min i row.length)).foldl (· + ·) 0
      rw [← List.sum_eq_foldl]
      by_cases hi : i ≤ row.length
      · rw [min_eq_left hi]
      · rw [min_eq_right (by omega : row.length ≤ i), List.take_of_length_le (by omega : row.length ≤ i),
          List.take_of_length_le (le_refl row.length)]
    let groupSum (pre : ℕ → ℤ) (G : ℕ → ℕ) (q : ℕ) := pre (G (q + 1)) - pre (G q)
    let groupSupport (pre : ℕ → ℤ) (G : ℕ → ℕ) (q : ℕ) :=
      max 0 (groupSum pre G q) * r (G q) + min 0 (groupSum pre G q) * l (G (q + 1) - 1)
    let groupError (pre : ℕ → ℤ) (G : ℕ → ℕ) (q : ℕ) :=
      max 0 ((G q : ℤ) + 1 - (G (q + 1) : ℤ)) +
        sumPrefix (G (q + 1) - G q - 1) (fun u =>
          max 0 (max 0 (groupSum pre G q) - (pre (G q + 1 + u) - pre (G q))))
    let coeff0at0 : List ℤ := [0, 1488789632407783004857958400000000000, -1488222882272783002868121600000000000,
      742926114715157608383538790400000000]
    let coeff0at4 : List ℤ := [-261969796512372030876470476800000000, 115392203801640087677042688000000000,
      -596411350305105665404698624000000000, 839750070918459263143347486720000000]
    let coeff0at8 : List ℤ := [141687113935085682642911232000000000, 159095006532827831303405568000000000,
      -207679400807155971578218414080000000, 241438947503017417702102794240000000]
    let coeff0at12 : List ℤ := [-87052851095903685182572462080000000, -36413269915961518321708302336000000,
      -210901516153452407133359308800000000, 241521969413300230689914880000000000]
    let coeff0at16 : List ℤ := [-92452477371582373979624570880000000, -55537618110890558626694430720000000,
      -93486879694857136309461319680000000, 90950596684635450158843166720000000]
    let coeff0at20 : List ℤ := [-90944483533606646718576721920000000, -459067411437256056211557580800000000,
      -385406482573746908702126899200000000, 79458368927000278975119360000000000]
    let coeff0at24 : List ℤ := [-79505148303222501361582080000000000, -14907713301587353927680000000000,
      137350160267857625088000000000000000, 1298802392708337893376000000000000000]
    let coeff0at28 : List ℤ := [472291779166668324864000000000000000, 1151211211718754041856000000000000000,
      -3059317228730010741139046400000000000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 7, 8, 15, 19, 22, 23, 25, 26, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = 5975727261098116223648594814566400000000 := by
      norm_num [Cfix, W, kappa, hConstantSum]
    have hCoeff0at0 : endInput0.map (variableTerm 7392) = coeff0at0 := by
      norm_num [endInput0, coeff0at0, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at4 : endInput4.map (variableTerm 7392) = coeff0at4 := by
      norm_num [endInput4, coeff0at4, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at8 : endInput8.map (variableTerm 7392) = coeff0at8 := by
      norm_num [endInput8, coeff0at8, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at12 : endInput12.map (variableTerm 7392) = coeff0at12 := by
      norm_num [endInput12, coeff0at12, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at16 : endInput16.map (variableTerm 7392) = coeff0at16 := by
      norm_num [endInput16, coeff0at16, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at20 : endInput20.map (variableTerm 7392) = coeff0at20 := by
      norm_num [endInput20, coeff0at20, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at24 : endInput24.map (variableTerm 7392) = coeff0at24 := by
      norm_num [endInput24, coeff0at24, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at28 : endInput28.map (variableTerm 7392) = coeff0at28 := by
      norm_num [endInput28, coeff0at28, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoefficients0 : (List.range 31).map (drow 7392) = row0 := by
      rw [hEndpointMap]
      simp only [endInputs, row0, List.map_append, hCoeff0at0, hCoeff0at4, hCoeff0at8, hCoeff0at12, hCoeff0at16, hCoeff0at20, hCoeff0at24, hCoeff0at28]
    let D0 (i : ℕ) : ℤ := (row0[i]?).getD 0
    let prefixValues0 : List ℤ := [0, 0, 1488789632407783004857958400000000000, 566750135000001989836800000000000,
      743492864850157610373375590400000000, 481523068337785579496905113600000000,
      596915272139425667173947801600000000, 503921834320001769249177600000000,
      840253992752779264912596664320000000, 981941106687864947555507896320000000,
      1141036113220692778858913464320000000, 933356712413536807280695050240000000,
      1174795659916554224982797844480000000, 1087742808820650539800225382400000000,
      1051329538904689021478517080064000000, 840428022751236614345157771264000000,
      1081949992164536845035072651264000000, 989497514792954471055448080384000000,
      933959896682063912428753649664000000, 840473016987206776119292329984000000,
      931423613671842226278135496704000000, 840479130138235579559558774784000000,
      381411718700979523348001193984000000, -3994763872767385354125705216000000,
      75463605054232893620993654784000000, -4041543248989607740588425216000000,
      -4056450962291195094516105216000000, 133293709305566429993483894784000000,
      1432096102013904323369483894784000000, 1904387881180572648233483894784000000,
      3055599092899326690089483894784000000, -3718135830684051049562505216000000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 10).map (groupError prefix0 G0) = List.replicate 10 0 := by rfl
    have hSupport0 : (List.range 10).map (groupSupport prefix0 G0) =
        [0, 517023802012321815249656217600000000, 2549481215308442322903202969681920000000,
        704821493752265201872483123200000000, 390369991277123552391431454720000000,
        -4682425242519517978267169587200000000000, -3931146122252218468761694371840000000000,
        -477149637466668341919744000000000000, -152058675676191010062336000000000000,
        6766302632142880899072000000000000000] := by rfl
    have hZeroFast0 : sumPrefix 10 (groupError prefix0 G0) +
        max 0 (5975727261098116223648594814566400000000 + sumPrefix 10 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 10).map (groupError prefix0 G0)).sum +
        max 0 (5975727261098116223648594814566400000000 + ((List.range 10).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 10 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (5975727261098116223648594814566400000000 + sumPrefix 10 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [10991517769697008287744000000000000000, 45481221271346961029529600000000000,
      -544478953769075985717657600000000000, -1476481153342062305077729689600000000]
    let coeff1at4 : List ℤ := [-609417779611255405634440396800000000, -434745099508068433539366912000000000,
      -556219407521728900915789824000000000, -300664677945185593780894433280000000]
    let coeff1at8 : List ℤ := [-336239751781493324182978560000000000, -271564877528033385208872960000000000,
      -331700965235169429802796974080000000, -146072214552985377296886005760000000]
    let coeff1at12 : List ℤ := [-242531078738777255471826862080000000, -206992481057963617939919732736000000,
      -247064342383606877533922918400000000, -487096414319585230564884480000000000]
    let coeff1at16 : List ℤ := [-481781365994579625671267450880000000, -394611066421458240459736350720000000,
      -280615552011941133600612679680000000, -213834236555106141515053793280000000]
    let coeff1at20 : List ℤ := [-285073957234032270878095441920000000, -780890730831019802762831462400000000,
      -645547016831725465142663577600000000, -769306633249002701004472320000000000]
    let coeff1at24 : List ℤ := [-621830996773473563694858240000000000, -376294688733316376470487040000000000,
      137350160267857625088000000000000000, 1298802392708337893376000000000000000]
    let coeff1at28 : List ℤ := [472291779166668324864000000000000000, 1151211211718754041856000000000000000,
      -3059317228730010741139046400000000000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 29685010721154449465983826814566400000000 := by
      norm_num [Cfix, W, kappa, hConstantSum]
    have hCoeff1at0 : endInput0.map (variableTerm 10976) = coeff1at0 := by
      norm_num [endInput0, coeff1at0, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at4 : endInput4.map (variableTerm 10976) = coeff1at4 := by
      norm_num [endInput4, coeff1at4, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at8 : endInput8.map (variableTerm 10976) = coeff1at8 := by
      norm_num [endInput8, coeff1at8, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at12 : endInput12.map (variableTerm 10976) = coeff1at12 := by
      norm_num [endInput12, coeff1at12, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at16 : endInput16.map (variableTerm 10976) = coeff1at16 := by
      norm_num [endInput16, coeff1at16, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at20 : endInput20.map (variableTerm 10976) = coeff1at20 := by
      norm_num [endInput20, coeff1at20, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at24 : endInput24.map (variableTerm 10976) = coeff1at24 := by
      norm_num [endInput24, coeff1at24, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at28 : endInput28.map (variableTerm 10976) = coeff1at28 := by
      norm_num [endInput28, coeff1at28, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoefficients1 : (List.range 31).map (drow 10976) = row1 := by
      rw [hEndpointMap]
      simp only [endInputs, row1, List.map_append, hCoeff1at0, hCoeff1at4, hCoeff1at8, hCoeff1at12, hCoeff1at16, hCoeff1at20, hCoeff1at24, hCoeff1at28]
    let D1 (i : ℕ) : ℤ := (row1[i]?).getD 0
    let prefixValues1 : List ℤ := [0, 10991517769697008287744000000000000000, 11036998990968355248773529600000000000,
      10492520037199279263055872000000000000, 9016038883857216957978142310400000000,
      8406621104245961552343701913600000000, 7971876004737893118804335001600000000,
      7415656597216164217888545177600000000, 7114991919270978624107650744320000000,
      6778752167489485299924672184320000000, 6507187289961451914715799224320000000,
      6175486324726282484913002250240000000, 6029414110173297107616116244480000000,
      5786883031434519852144289382400000000, 5579890550376556234204369649664000000,
      5332826207992949356670446731264000000, 4845729793673364126105562251264000000,
      4363948427678784500434294800384000000, 3969337361257326259974558449664000000,
      3688721809245385126373945769984000000, 3474887572690278984858891976704000000,
      3189813615456246713980796534784000000, 2408922884625226911217965072384000000,
      1763375867793501446075301494784000000, 994069234544498745070829174784000000,
      372238237771025181375970934784000000, -4056450962291195094516105216000000,
      133293709305566429993483894784000000, 1432096102013904323369483894784000000,
      1904387881180572648233483894784000000, 3055599092899326690089483894784000000,
      -3718135830684051049562505216000000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 13).map (groupError prefix1 G1) = List.replicate 13 0 := by rfl
    have hSupport1 : (List.range 13).map (groupSupport prefix1 G1) =
        [5471479689400766039943878346276864000000, -648812423873687527112426127360000000000,
        -641732779504780061394128244572160000000, -525621940473382376292368819159040000000,
        -373779915279905589956016089333760000000, -611993585020713777016083956367360000000,
        -815881665603800359253109154775040000000, -7965085454476401988180880916480000000000,
        -6584579571683599744455168491520000000000, -7846927659139827550245617664000000000000,
        -6342676167089430349687554048000000000000, -3838205825079827039998967808000000000000,
        6766302632142880899072000000000000000] := by rfl
    have hZeroFast1 : sumPrefix 13 (groupError prefix1 G1) +
        max 0 (29685010721154449465983826814566400000000 + sumPrefix 13 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 13).map (groupError prefix1 G1)).sum +
        max 0 (29685010721154449465983826814566400000000 + ((List.range 13).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 13 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (29685010721154449465983826814566400000000 + sumPrefix 13 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
      simpa only [hPreEq1] using hZeroFast1
    let theta : ℝ := 12 * (h - 1 / 4)
    have hTheta0 : 0 ≤ theta := by
      dsimp [theta]
      linarith only [hLow]
    have hTheta1 : theta ≤ 1 := by
      dsimp [theta]
      linarith only [hHigh]
    have hh : h = (1 - theta) * (((24 : ℤ) : ℝ) / 96) + theta * (((32 : ℤ) : ℝ) / 96) := by
      norm_num [theta] <;> ring
    have hc : c = (1 - theta) * (((7392 : ℤ) : ℝ) / 11088) +
        theta * (((10976 : ℤ) : ℝ) / 11088) := by
      norm_num [c, theta] <;> ring
    have hScore := long_analytical_mixed_aligned_score_of_grouped_endpoints
      1 31 (by norm_num) P p D g K j hFirst hLast hMono hBlocks hG hNj
      pairs hPositive Y U S h c theta hY ((hBounds 30 (by omega)).2.1) m b l r hU hBox
      W 20 kappa 24 7392 32 10976 (by norm_num [kappa]) hTheta0 hTheta1 hh hc
      cuts blocks results hCutData hBlockData 10 13 G0 G1 row0 row1
      (5975727261098116223648594814566400000000) (29685010721154449465983826814566400000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_sixteenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_sixteenth_trial_compressed_score
