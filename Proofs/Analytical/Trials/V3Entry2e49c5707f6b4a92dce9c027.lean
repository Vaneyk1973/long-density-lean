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
theorem long_analytical_table_b_fourteenth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower15 : 1332 / 60000 ≤ Y 15) (hLower18 : 8994 / 60000 ≤ Y 18) (hUpper3 : Y 3 ≤ 1026 / 60000) (hUpper5 : Y 5 ≤ 2940 / 60000) (hUpper7 : Y 7 ≤ 3960 / 60000) (hUpper9 : Y 9 ≤ 4050 / 60000) (hUpper13 : Y 13 ≤ 5874 / 60000) (hUpper16 : Y 16 ≤ 8676 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(0, 11923591680), (1, 21327546240), (3, 15844308480), (7, 16699082400), (15, 19692953280),
      (17, 24437693280)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 7, 15, 17] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 11923591680), (1, 2, 21327546240), (3, 4, 15844308480), (7, 8, 16699082400),
      (15, 16, 19692953280), (19, 24, 24437693280)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153140468480
    let kappa : ℤ := 715754288785536000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-4755644974080, 2282433753600, -11923591680), (11872852992000, -2623674493440, -54578684160),
      (-17767350881280, 7423531315200, -54578684160), (147284955417600, -46477560729600, -117955918080)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(47956362854400, -16372682726400, -117955918080), (150165021726720, -50808292254720, -117955918080),
      (-58083435970560, 6591785840640, -117955918080), (942995121868800, -317638947225600, -251548577280)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(556048049356800, -213721299792000, -251548577280), (756490313779200, -287187748848000, -251548577280),
      (146715667338240, -135988447795200, -251548577280), (1411235120655360, -516401991705600, -251548577280)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(537119843420160, -306701156361600, -251548577280), (873089756098560, -439476403766400, -251548577280),
      (-306879208796160, -181696164249600, -251548577280), (2111911539978240, -811169552793600, -566635829760)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1394497719014400, -703567786521600, -566635829760),
      (1858138163481600, -913990812134400, -566635829760), (707620377784320, -790203496642560, -566635829760),
      (2214029699481600, -2311993375211520, -1153140468480)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(364392388039680, -2376188616721920, -1153140468480),
      (927124936657920, -3005853167116800, -1153140468480),
      (-1549820789637120, -3346107616051200, -1153140468480),
      (1845024749568000, -938407421952000, -1153140468480)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(1383768562176000, -1407611132928000, -1153140468480), (2601484896890880, 0, -1153140468480),
      (1402218809671680, 0, -1153140468480), (2435432669429760, 0, -1153140468480)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(3542447519170560, 0, -1153140468480), (3837651479101440, 0, -1153140468480),
      (9446526717788160, 0, -1153140468480)]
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
    let l (q : ℕ) : ℤ := if q ≤ 14 then 0 else if q ≤ 17 then 1332 else 8994
    let r (q : ℕ) : ℤ := if q ≤ 3 then 1026 else if q ≤ 5 then 2940 else if q ≤ 7 then 3960 else if q ≤ 9 then 4050 else if q ≤ 13 then 5874 else if q ≤ 16 then 8676 else 20000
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
        · by_cases hl1 : q ≤ 17
          · have hb := hLower15.trans (hOrder 15 q (by omega) hq)
            simpa [l, ite_eq_right hl0, ite_eq_left hl1] using hb
          · have hb := hLower18.trans (hOrder 18 q (by omega) hq)
            simpa [l, ite_eq_right hl0, ite_eq_right hl1] using hb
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
                  · simp only [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4, ite_eq_right hr5]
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
    let profile40 : Profile := (-162400, 2494464000000, [9209856, 10240000, 15360000, 20480000], [3, 0, 0], [1, 1, 0])
    have hPiece40at0 : profilePiece profile40 0 = 0 := by
      norm_num [profilePiece, profile40, pieceResidual, abs, max_def, min_def]
    have hPiece40at1 : profilePiece profile40 1 = 0 := by
      norm_num [profilePiece, profile40, pieceResidual, abs, max_def, min_def]
    have hPiece40at2 : profilePiece profile40 2 = 0 := by
      norm_num [profilePiece, profile40, pieceResidual, abs, max_def, min_def]
    have hProf40 : profileError profile40 = 0 := by
      change profilePiece profile40 0 + (profilePiece profile40 1 + (profilePiece profile40 2 + (0))) = 0
      simp only [hPiece40at0, hPiece40at1, hPiece40at2, add_zero]
    let profile41 : Profile := (-12400, 190464000000, [9209856, 15360000, 20480000], [0, 0], [1, 0])
    have hPiece41at0 : profilePiece profile41 0 = 0 := by
      norm_num [profilePiece, profile41, pieceResidual, abs, max_def, min_def]
    have hPiece41at1 : profilePiece profile41 1 = 0 := by
      norm_num [profilePiece, profile41, pieceResidual, abs, max_def, min_def]
    have hProf41 : profileError profile41 = 0 := by
      change profilePiece profile41 0 + (profilePiece profile41 1 + (0)) = 0
      simp only [hPiece41at0, hPiece41at1, add_zero]
    let profiles : List Profile := [profile0, profile2, profile4, profile8, profile21, profile22, profile37, profile38, profile39, profile40, profile41]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (263800, -73728000, 0, 3010560), (200000, 0, 0, 4147200), (163800, 0, 0, 6014976),
      (400000, 0, 0, 1118208), (100000, 0, 0, 9148416), (564900, -158310297600, 0, 1050624),
      (200000, -768000000000, 0, 8884224), (-37200, 571136409600, 1363968, 20480000),
      (-162400, 2494464000000, 9209856, 20480000), (-12400, 190464000000, 9209856, 20480000)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf2, hProf4, hProf8, hProf21, hProf22, hProf37, hProf38, hProf39, hProf40, hProf41]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([4, 4, 4, 6, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7, 8, 8, 8, 9, 9, 9, 9, 10, 9, 0, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -4755644974080, 2282433753600, -11923591680, 400000, 0, 11531520),
      (1, 11872852992000, -2623674493440, -54578684160, 400000, 0, 3843840),
      (2, -17767350881280, 7423531315200, -54578684160, 400000, 0, 1921920),
      (3, 147284955417600, -46477560729600, -117955918080, 564900, -158310297600, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 47956362854400, -16372682726400, -117955918080, 263800, -73728000, 768768),
      (5, 150165021726720, -50808292254720, -117955918080, 263800, -73728000, 549120),
      (6, -58083435970560, 6591785840640, -117955918080, 200000, 0, 411840),
      (7, 942995121868800, -317638947225600, -251548577280, 200000, 0, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 556048049356800, -213721299792000, -251548577280, 200000, 0, 256256),
      (9, 756490313779200, -287187748848000, -251548577280, 200000, 0, 209664),
      (10, 146715667338240, -135988447795200, -251548577280, 163800, 0, 174720),
      (11, 1411235120655360, -516401991705600, -251548577280, 163800, 0, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 537119843420160, -306701156361600, -251548577280, 163800, 0, 126720),
      (13, 873089756098560, -439476403766400, -251548577280, 163800, 0, 109824),
      (14, -306879208796160, -181696164249600, -251548577280, 100000, 0, 96096),
      (15, 2111911539978240, -811169552793600, -566635829760, 200000, -768000000000, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1394497719014400, -703567786521600, -566635829760, -37200, 571136409600, 128128),
      (17, 1858138163481600, -913990812134400, -566635829760, -37200, 571136409600, 104832),
      (18, 707620377784320, -790203496642560, -566635829760, -37200, 571136409600, 87360),
      (19, 2214029699481600, -2311993375211520, -1153140468480, -162400, 2494464000000, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 364392388039680, -2376188616721920, -1153140468480, -162400, 2494464000000, 63360),
      (21, 927124936657920, -3005853167116800, -1153140468480, -162400, 2494464000000, 54912),
      (22, -1549820789637120, -3346107616051200, -1153140468480, -162400, 2494464000000, 48048),
      (23, 1845024749568000, -938407421952000, -1153140468480, -12400, 190464000000, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 1383768562176000, -1407611132928000, -1153140468480, -162400, 2494464000000, 96096),
      (25, 2601484896890880, 0, -1153140468480, 0, 0, 68640),
      (26, 1402218809671680, 0, -1153140468480, 0, 0, 51480),
      (27, 2435432669429760, 0, -1153140468480, 0, 0, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 3542447519170560, 0, -1153140468480, 0, 0, 60060),
      (29, 3837651479101440, 0, -1153140468480, 0, 0, 90090),
      (30, 9446526717788160, 0, -1153140468480, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -1011539285063804696011997184000 := by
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
    let coeff0at0 : List ℤ := [-2344078558360008229965004800000000000, 1472164961781116279822745600000000000,
      -1471654886659616278031892480000000000, 705265420889372376158366072832000000]
    let coeff0at4 : List ℤ := [-279468063353796225645510918144000000, 104105593081194238526399447040000000,
      -529926412453073289121628160000000000, 754846108508206353937858560000000000]
    let coeff0at8 : List ℤ := [-17549522884003765319368704000000000, 26146291475986042211794944000000000,
      -325427452258761214187966300160000000, 149930232798423015550856724480000000]
    let coeff0at12 : List ℤ := [-178795153368611021656330076160000000, -118332165045522244030873731072000000,
      -290582428966796020223154585600000000, -874614405864200601600000000000]
    let coeff0at16 : List ℤ := [61397241675700146427429650432000000, 68757104167047659585229815808000000,
      -199097025656266739425644380160000000, -132706984899260527730302648320000000]
    let coeff0at20 : List ℤ := [-347643332958608746061821378560000000, -303689436031676990050850045952000000,
      -473163663796018094591818334208000000, 28294473412249549340751691776000000]
    let coeff0at24 : List ℤ := [-28365723350054632924240674816000000, 453010033544840876214190080000000000,
      137348786766254946511749120000000000, 1298789404684410809997066240000000000]
    let coeff0at28 : List ℤ := [472287056248876658180751360000000000, 1151199699606636854315581440000000000,
      -3512908907343644493681083075788800000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 7, 16, 17, 19, 20, 21, 22, 23, 25, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = 11864753552695499204269816380653568000000 := by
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
    let prefixValues0 : List ℤ := [0, -2344078558360008229965004800000000000, -871913596578891950142259200000000000,
      -2343568483238508228174151680000000000, -1638303062349135852015785607168000000,
      -1917771125702932077661296525312000000, -1813665532621737839134897078272000000,
      -2343591945074811128256525238272000000, -1588745836566604774318666678272000000,
      -1606295359450608539638035382272000000, -1580149067974622497426240438272000000,
      -1905576520233383711614206738432000000, -1755646287434960696063350013952000000,
      -1934441440803571717719680090112000000, -2052773605849093961750553821184000000,
      -2343356034815889981973708406784000000, -2343356909430295846174310006784000000,
      -2281959667754595699746880356352000000, -2213202563587548040161650540544000000,
      -2412299589243814779587294920704000000, -2545006574143075307317597569024000000,
      -2892649907101684053379418947584000000, -3196339343133361043430268993536000000,
      -3669503006929379138022087327744000000, -3641208533517129588681335635968000000,
      -3669574256867184221605576310784000000, -3216564223322343345391386230784000000,
      -3079215436556088398879637110784000000, -1780426031871677588882570870784000000,
      -1308138975622800930701819510784000000, -156939276016164076386238070784000000,
      -3669848183359808570067321146572800000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 11).map (groupError prefix0 G0) = List.replicate 11 0 := by rfl
    have hSupport0 : (List.range 11).map (groupSupport prefix0 G0) =
        [0, 499265230612226352900030332928000000, 930741152280517045572316692480000000,
        532682468778374470404379647148032000000, -1172277253874036404084688591781888000000,
        -1193566622183949186406342018990080000000, -3126704136629727062080021478768640000000,
        -2731382787668902848517345313292288000000, -4255633992181386742758814097866752000000,
        -640821940618921749899913461760000000, -2463694874663390064933053084467200000] := by rfl
    have hZeroFast0 : sumPrefix 11 (groupError prefix0 G0) +
        max 0 (11864753552695499204269816380653568000000 + sumPrefix 11 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 11).map (groupError prefix0 G0)).sum +
        max 0 (11864753552695499204269816380653568000000 + ((List.range 11).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 11 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (11864753552695499204269816380653568000000 + sumPrefix 11 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [8533677002420636022000844800000000000, 82824902893892546687139840000000000,
      -488891070073484881459937280000000000, -1509789206131047522020955783168000000]
    let coeff1at4 : List ℤ := [-626267546904267476914503942144000000, -444976300205934192404421672960000000,
      -489855600681852369213849600000000000, -413226555810002011988951040000000000]
    let coeff1at8 : List ℤ := [-520544783887255811898998784000000000, -426315222661574274135883776000000000,
      -474211119721768665353457500160000000, -254589598421713483298525675520000000]
    let coeff1at12 : List ℤ := [-355306953026110040418979676160000000, -308307875801796504101503107072000000,
      -350717022684808352565402009600000000, -745741430850787083288576000000000000]
    let coeff1at16 : List ℤ := [-352566250450880281916177645568000000, -291238811766875567781882888192000000,
      -415235558338162369860112220160000000, -585477880899125684023402168320000000]
    let coeff1at20 : List ℤ := [-689527705061161002185848258560000000, -628530023010917380192261373952000000,
      -750022593178217046430300766208000000, -670505008193449873812932788224000000]
    let coeff1at24 : List ℤ := [-494232044420520915026696994816000000, 453010033544840876214190080000000000,
      137348786766254946511749120000000000, 1298789404684410809997066240000000000]
    let coeff1at28 : List ℤ := [472287056248876658180751360000000000, 1151199699606636854315581440000000000,
      -3512908907343644493681083075788800000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 37841911278846837146519865359597568000000 := by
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
    let prefixValues1 : List ℤ := [0, 8533677002420636022000844800000000000, 8616501905314528568687984640000000000,
      8127610835241043687228047360000000000, 6617821629109996165207091576832000000,
      5991554082205728688292587634688000000, 5546577781999794495888165961728000000,
      5056722181317942126674316361728000000, 4643495625507940114685365321728000000,
      4122950841620684302786366537728000000, 3696635618959110028650482761728000000,
      3222424499237341363297025261568000000, 2967834900815627879998499586048000000,
      2612527947789517839579519909888000000, 2304220071987721335478016802816000000,
      1953503049302912982912614793216000000, 1207761618452125899624038793216000000,
      855195368001245617707861147648000000, 563956556234370049925978259456000000,
      148720997896207680065866039296000000, -436756883002918003957536129024000000,
      -1126284588064079006143384387584000000, -1754814611074996386335645761536000000,
      -2504837204253213432765946527744000000, -3175342212446663306578879315968000000,
      -3669574256867184221605576310784000000, -3216564223322343345391386230784000000,
      -3079215436556088398879637110784000000, -1780426031871677588882570870784000000,
      -1308138975622800930701819510784000000, -156939276016164076386238070784000000,
      -3669848183359808570067321146572800000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 12).map (groupError prefix1 G1) = List.replicate 12 0 := by rfl
    have hSupport1 : (List.range 12).map (groupSupport prefix1 G1) =
        [2004294128584788720468342777839616000000, -993327585893248394940383232000000000000,
        -469618245600572535512348623896576000000, -387930097273478256285468007071744000000,
        -3734628611693432354521849308119040000000, -5265788060806736402106479101870080000000,
        -6201612179320082053659519237488640000000, -5652999026960190917449198797324288000000,
        -6745703203044884115594125091274752000000, -6030522043691888165073517497286656000000,
        -4445123007518165109750112771375104000000, -2463694874663390064933053084467200000] := by rfl
    have hZeroFast1 : sumPrefix 12 (groupError prefix1 G1) +
        max 0 (37841911278846837146519865359597568000000 + sumPrefix 12 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 12).map (groupError prefix1 G1)).sum +
        max 0 (37841911278846837146519865359597568000000 + ((List.range 12).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 12 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (37841911278846837146519865359597568000000 + sumPrefix 12 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 11 12 G0 G1 row0 row1
      (11864753552695499204269816380653568000000) (37841911278846837146519865359597568000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_fourteenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_fourteenth_trial_compressed_score
