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
theorem long_analytical_table_b_eleventh_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower17 : 1302 / 60000 ≤ Y 17) (hLower23 : 2580 / 60000 ≤ Y 23) (hLower25 : 6708 / 60000 ≤ Y 25) (hLower27 : 8934 / 60000 ≤ Y 27) (hUpper3 : Y 3 ≤ 1026 / 60000) (hUpper5 : Y 5 ≤ 2940 / 60000) (hUpper7 : Y 7 ≤ 3960 / 60000) (hUpper9 : Y 9 ≤ 4050 / 60000) (hUpper23 : Y 23 ≤ 5136 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(0, 10216926720), (1, 22025203200), (3, 18634936320), (7, 15351336000), (15, 10602511920),
      (19, 1780538760), (20, 12384131760), (21, 1257296040)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 7, 15, 19, 20, 21] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 10216926720), (1, 2, 22025203200), (3, 4, 18634936320), (7, 8, 15351336000),
      (15, 16, 10602511920), (23, 32, 1780538760), (25, 48, 12384131760), (27, 64, 1257296040)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153140468480
    let kappa : ℤ := 377653503427200000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-4735164994560, 2285847083520, -10216926720), (11884061629440, -2638250334720, -54267333120),
      (-17744933606400, 7381372078080, -54267333120), (145982816179200, -46936515225600, -128807078400)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(46003153996800, -17324609702400, -128807078400), (147430529326080, -52416362718720, -128807078400),
      (-61729425838080, 3116554721280, -128807078400), (942965232168960, -312357972326400, -251617766400)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(556010687232000, -208830695673600, -251617766400), (756444648960000, -280729607558400, -251617766400),
      (146660869555200, -129084111636480, -251617766400), (1411170359639040, -505547556433920, -251617766400)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(537044288901120, -294597136753920, -251617766400), (873002577807360, -423926016433920, -251617766400),
      (-306978841128960, -162379299962880, -251617766400), (2237518021939200, -729670489067520, -421257957120)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1551505821465600, -595173747168000, -421257957120),
      (2050036955366400, -775041819552000, -421257957120), (937898928046080, -581897289093120, -421257957120),
      (3584113760747520, -1295476695152640, -421257957120)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(1962823792849920, -1025101354717440, -421257957120),
      (2771468865285120, -1339693420665600, -421257957120),
      (558000843079680, -1028467670630400, -421257957120), (2492933809766400, -631087801344000, -478235197440)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(2355632152473600, -665274145536000, -478235197440),
      (2763706261155840, -2195633419499520, -1072673521920),
      (1618513962024960, -2811947683184640, -1072673521920),
      (2435432669429760, -1549831859896320, -1153140468480)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(3542447519170560, -391391228067840, -1153140468480), (3837651479101440, 0, -1153140468480),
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
    let l (q : ℕ) : ℤ := if q ≤ 16 then 0 else if q ≤ 22 then 1302 else if q ≤ 24 then 2580 else if q ≤ 26 then 6708 else 8934
    let r (q : ℕ) : ℤ := if q ≤ 3 then 1026 else if q ≤ 5 then 2940 else if q ≤ 7 then 3960 else if q ≤ 9 then 4050 else if q ≤ 23 then 5136 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · by_cases hl0 : q ≤ 16
        · simpa [l, ite_eq_left hl0] using (hBounds q hq).1
        · by_cases hl1 : q ≤ 22
          · have hb := hLower17.trans (hOrder 17 q (by omega) hq)
            simpa [l, ite_eq_right hl0, ite_eq_left hl1] using hb
          · by_cases hl2 : q ≤ 24
            · have hb := hLower23.trans (hOrder 23 q (by omega) hq)
              simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_left hl2] using hb
            · by_cases hl3 : q ≤ 26
              · have hb := hLower25.trans (hOrder 25 q (by omega) hq)
                simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_right hl2, ite_eq_left hl3] using hb
              · have hb := hLower27.trans (hOrder 27 q (by omega) hq)
                simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_right hl2, ite_eq_right hl3] using hb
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
              · by_cases hr4 : q ≤ 23
                · have hb := (hOrder q 23 (by omega) (by omega)).trans hUpper23
                  simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_left hr4] using hb
                · simp only [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4]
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
    let profile7 : Profile := (-100000, 1536000000000, [5259264, 15360000, 20480000], [0, 0], [2, 0])
    have hPiece7at0 : profilePiece profile7 0 = 0 := by
      norm_num [profilePiece, profile7, pieceResidual, abs, max_def, min_def]
    have hPiece7at1 : profilePiece profile7 1 = 0 := by
      norm_num [profilePiece, profile7, pieceResidual, abs, max_def, min_def]
    have hProf7 : profileError profile7 = 0 := by
      change profilePiece profile7 0 + (profilePiece profile7 1 + (0)) = 0
      simp only [hPiece7at0, hPiece7at1, add_zero]
    let profile14 : Profile := (-60400, 927571968000, [2641920, 7680000, 15361232, 20480000], [0, 0, 0], [3, 1, 0])
    have hPiece14at0 : profilePiece profile14 0 = 0 := by
      norm_num [profilePiece, profile14, pieceResidual, abs, max_def, min_def]
    have hPiece14at1 : profilePiece profile14 1 = 0 := by
      norm_num [profilePiece, profile14, pieceResidual, abs, max_def, min_def]
    have hPiece14at2 : profilePiece profile14 2 = 0 := by
      norm_num [profilePiece, profile14, pieceResidual, abs, max_def, min_def]
    have hProf14 : profileError profile14 = 0 := by
      change profilePiece profile14 0 + (profilePiece profile14 1 + (profilePiece profile14 2 + (0))) = 0
      simp only [hPiece14at0, hPiece14at1, hPiece14at2, add_zero]
    let profile20 : Profile := (-36900, 566521651200, [1333248, 3840000, 15360000, 20480000], [0, 0, 0], [4, 2, 0])
    have hPiece20at0 : profilePiece profile20 0 = 0 := by
      norm_num [profilePiece, profile20, pieceResidual, abs, max_def, min_def]
    have hPiece20at1 : profilePiece profile20 1 = 0 := by
      norm_num [profilePiece, profile20, pieceResidual, abs, max_def, min_def]
    have hPiece20at2 : profilePiece profile20 2 = 0 := by
      norm_num [profilePiece, profile20, pieceResidual, abs, max_def, min_def]
    have hProf20 : profileError profile20 = 0 := by
      change profilePiece profile20 0 + (profilePiece profile20 1 + (profilePiece profile20 2 + (0))) = 0
      simp only [hPiece20at0, hPiece20at1, hPiece20at2, add_zero]
    let profile21 : Profile := (400000, 0, [0, 1118208], [0], [4])
    have hPiece21at0 : profilePiece profile21 0 = 0 := by
      norm_num [profilePiece, profile21, pieceResidual, abs, max_def, min_def]
    have hProf21 : profileError profile21 = 0 := by
      change profilePiece profile21 0 + (0) = 0
      simp only [hPiece21at0, add_zero]
    let profile29 : Profile := (400200, -192000000, [0, 960000, 1050624], [0, 6], [4, 1])
    have hPiece29at0 : profilePiece profile29 0 = 0 := by
      norm_num [profilePiece, profile29, pieceResidual, abs, max_def, min_def]
    have hPiece29at1 : profilePiece profile29 1 = 0 := by
      norm_num [profilePiece, profile29, pieceResidual, abs, max_def, min_def]
    have hProf29 : profileError profile29 = 0 := by
      change profilePiece profile29 0 + (profilePiece profile29 1 + (0)) = 0
      simp only [hPiece29at0, hPiece29at1, add_zero]
    let profile30 : Profile := (192100, -231014400, [0, 5259264], [0], [2])
    have hPiece30at0 : profilePiece profile30 0 = 0 := by
      norm_num [profilePiece, profile30, pieceResidual, abs, max_def, min_def]
    have hProf30 : profileError profile30 = 0 := by
      change profilePiece profile30 0 + (0) = 0
      simp only [hPiece30at0, add_zero]
    let profile31 : Profile := (100000, 384000000000, [1333248, 3840000, 5259264], [0, 0], [4, 2])
    have hPiece31at0 : profilePiece profile31 0 = 0 := by
      norm_num [profilePiece, profile31, pieceResidual, abs, max_def, min_def]
    have hPiece31at1 : profilePiece profile31 1 = 0 := by
      norm_num [profilePiece, profile31, pieceResidual, abs, max_def, min_def]
    have hProf31 : profileError profile31 = 0 := by
      change profilePiece profile31 0 + (profilePiece profile31 1 + (0)) = 0
      simp only [hPiece31at0, hPiece31at1, add_zero]
    let profiles : List Profile := [profile0, profile2, profile4, profile7, profile14, profile20, profile21, profile29, profile30, profile31]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (263800, -73728000, 0, 3010560), (200000, 0, 0, 4147200),
      (-100000, 1536000000000, 5259264, 20480000), (-60400, 927571968000, 2641920, 20480000),
      (-36900, 566521651200, 1333248, 20480000), (400000, 0, 0, 1118208), (400200, -192000000, 0, 1050624),
      (192100, -231014400, 0, 5259264), (100000, 384000000000, 1333248, 5259264)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf2, hProf4, hProf7, hProf14, hProf20, hProf21, hProf29, hProf30, hProf31]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([7, 6, 6, 6, 1, 1, 2, 2, 2, 2, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 5, 4, 4, 3, 3, 0, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -4735164994560, 2285847083520, -10216926720, 400200, -192000000, 11531520),
      (1, 11884061629440, -2638250334720, -54267333120, 400000, 0, 3843840),
      (2, -17744933606400, 7381372078080, -54267333120, 400000, 0, 1921920),
      (3, 145982816179200, -46936515225600, -128807078400, 400000, 0, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 46003153996800, -17324609702400, -128807078400, 263800, -73728000, 768768),
      (5, 147430529326080, -52416362718720, -128807078400, 263800, -73728000, 549120),
      (6, -61729425838080, 3116554721280, -128807078400, 200000, 0, 411840),
      (7, 942965232168960, -312357972326400, -251617766400, 200000, 0, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 556010687232000, -208830695673600, -251617766400, 200000, 0, 256256),
      (9, 756444648960000, -280729607558400, -251617766400, 200000, 0, 209664),
      (10, 146660869555200, -129084111636480, -251617766400, 192100, -231014400, 174720),
      (11, 1411170359639040, -505547556433920, -251617766400, 192100, -231014400, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 537044288901120, -294597136753920, -251617766400, 192100, -231014400, 126720),
      (13, 873002577807360, -423926016433920, -251617766400, 192100, -231014400, 109824),
      (14, -306978841128960, -162379299962880, -251617766400, 192100, -231014400, 96096),
      (15, 2237518021939200, -729670489067520, -421257957120, 192100, -231014400, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1551505821465600, -595173747168000, -421257957120, 192100, -231014400, 128128),
      (17, 2050036955366400, -775041819552000, -421257957120, 192100, -231014400, 104832),
      (18, 937898928046080, -581897289093120, -421257957120, 100000, 384000000000, 87360),
      (19, 3584113760747520, -1295476695152640, -421257957120, 100000, 384000000000, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 1962823792849920, -1025101354717440, -421257957120, 100000, 384000000000, 63360),
      (21, 2771468865285120, -1339693420665600, -421257957120, 100000, 384000000000, 54912),
      (22, 558000843079680, -1028467670630400, -421257957120, 100000, 384000000000, 48048),
      (23, 2492933809766400, -631087801344000, -478235197440, -36900, 566521651200, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 2355632152473600, -665274145536000, -478235197440, -60400, 927571968000, 96096),
      (25, 2763706261155840, -2195633419499520, -1072673521920, -60400, 927571968000, 68640),
      (26, 1618513962024960, -2811947683184640, -1072673521920, -100000, 1536000000000, 51480),
      (27, 2435432669429760, -1549831859896320, -1153140468480, -100000, 1536000000000, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 3542447519170560, -391391228067840, -1153140468480, 0, 0, 60060),
      (29, 3837651479101440, 0, -1153140468480, 0, 0, 90090),
      (30, 9446526717788160, 0, -1153140468480, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -500437838068406826295099392000 := by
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
    let coeff0at0 : List ℤ := [-2009165047183539054097213685760000000, 1474608284585338510623375360000000000,
      -1473984859436838508434554880000000000, 1041743423143503657519022080000000000]
    let coeff0at4 : List ℤ := [-419994948242885474585275269120000000, -2408618675774294170848460800000000,
      -619210378108287888308305920000000000, 794673249785163283892797440000000000]
    let coeff0at8 : List ℤ := [6008670937439527269040128000000000, 46983305158375371568054272000000000,
      -341775456807221154046122393600000000, 140451089149430479968849100800000000]
    let coeff0at12 : List ℤ := [-187584248540958105768925593600000000, -124536942644771421371152465920000000,
      -334395230772459118492574023680000000, 406330043959275841731805839360000000]
    let coeff0at16 : List ℤ := [-46010577944852851664734912512000000, -13868158752199999930213859328000000,
      -157827292128470480663347200000000000, 120943714944584415424020480000000000]
    let coeff0at20 : List ℤ := [-81219671071877926748160000000000000, -48891920000940965308347187200000000,
      -179658312947425908550847692800000000, 1010191740357886146742340026368000000]
    let coeff0at24 : List ℤ := [420849063366335877584038920192000000, -169691702359885095780703272960000000,
      -251117876334188381664706560000000000, -11807294479166708121600000000000]
    let coeff0at28 : List ℤ := [367924741806417958435553280000000000, 1151199699606636854315581440000000000,
      -1518875172896387332709296373760000000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 15, 23, 24, 28, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = -5282042605472530970556120868847616000000 := by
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
    let prefixValues0 : List ℤ := [0, -2009165047183539054097213685760000000, -534556762598200543473838325760000000,
      -2008541622035039051908393205760000000, -966798198891535394389371125760000000,
      -1386793147134420868974646394880000000, -1389201765810195163145494855680000000,
      -2008412143918483051453800775680000000, -1213738894133319767561003335680000000,
      -1207730223195880240291963207680000000, -1160746918037504868723908935680000000,
      -1502522374844726022770031329280000000, -1362071285695295542801182228480000000,
      -1549655534236253648570107822080000000, -1674192476881025069941260288000000000,
      -2008587707653484188433834311680000000, -1602257663694208346702028472320000000,
      -1648268241639061198366763384832000000, -1662136400391261198296977244160000000,
      -1819963692519731678960324444160000000, -1699019977575147263536303964160000000,
      -1780239648647025190284463964160000000, -1829131568647966155592811151360000000,
      -2008789881595392064143658844160000000, -998598141237505917401318817792000000,
      -577749077871170039817279897600000000, -747440780231055135597983170560000000,
      -998558656565243517262689730560000000, -998570463859722683970811330560000000,
      -630645722053304725535258050560000000, 520553977553332128780323389440000000,
      -998321195343055203928972984320000000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 6).map (groupError prefix0 G0) = List.replicate 6 0 := by rfl
    have hSupport0 : (List.range 6).map (groupSupport prefix0 G0) =
        [0, 592350357836292170627237806080000000, -263230472364054174191541288960000000,
        5188344778478103249668658375426048000000, 553547555664668610149744640000000000,
        4985370333349600836766924800000000000] := by rfl
    have hZeroFast0 : sumPrefix 6 (groupError prefix0 G0) +
        max 0 (-5282042605472530970556120868847616000000 + sumPrefix 6 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 6).map (groupError prefix0 G0)).sum +
        max 0 (-5282042605472530970556120868847616000000 + ((List.range 6).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 6 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (-5282042605472530970556120868847616000000 + sumPrefix 6 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [8884857959896256770134497034240000000, 77549737664283100556820480000000000,
      -496802291318208814959820800000000000, -1195184324238613287152910336000000000]
    let coeff1at4 : List ℤ := [-786957760501989793279896453120000000, -568868824355014378227813580800000000,
      -600265151332080029584588800000000000, -353979370251368994397224960000000000]
    let coeff1at8 : List ℤ := [-485476503343561225625665536000000000, -395303469986564222855675904000000000,
      -483005155740204147045669273600000000, -255565997320269234898678579200000000]
    let coeff1at12 : List ℤ := [-357129976373405638714825113600000000, -307790572623317442352612638720000000,
      -388136669243714795392078970880000000, -264485169102525241494224240640000000]
    let coeff1at16 : List ℤ := [-396197450510206868287244992512000000, -319135876996711965777438179328000000,
      -316989364645913007363194880000000000, -132756901285573349773148160000000000]
    let coeff1at20 : List ℤ := [-228710543864011132407644160000000000, -193671712274915884398752563200000000,
      -264754338200482099575442636800000000, 540242528415884496769665466368000000]
    let coeff1at24 : List ℤ := [200668353343486619689987080192000000, -540442746826232717818944552960000000,
      -518204608043358150564249600000000000, -801474354768684000812728320000000000]
    let coeff1at28 : List ℤ := [317324831773710710074245120000000000, 1151199699606636854315581440000000000,
      -1518875172896387332709296373760000000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 10724946448442521166834994599952384000000 := by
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
    let prefixValues1 : List ℤ := [0, 8884857959896256770134497034240000000, 8962407697560539870691317514240000000,
      8465605406242331055731496714240000000, 7270421082003717768578586378240000000,
      6483463321501727975298689925120000000, 5914594497146713597070876344320000000,
      5314329345814633567486287544320000000, 4960349975563264573089062584320000000,
      4474873472219703347463397048320000000, 4079570002233139124607721144320000000,
      3596564846492934977562051870720000000, 3340998849172665742663373291520000000,
      2983868872799260103948548177920000000, 2676078300175942661595935539200000000,
      2287941630932227866203856568320000000, 2023456461829702624709632327680000000,
      1627259011319495756422387335168000000, 1308123134322783790644949155840000000,
      991133769676870783281754275840000000, 858376868391297433508606115840000000,
      629666324527286301100961955840000000, 435994612252370416702209392640000000,
      171240274051888317126766755840000000, 711482802467772813896432222208000000,
      912151155811259433586419302400000000, 371708408985026715767474749440000000,
      -146496199058331434796774850560000000, -947970553827015435609503170560000000,
      -630645722053304725535258050560000000, 520553977553332128780323389440000000,
      -998321195343055203928972984320000000]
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
        [1669567745613802646089369405882368000000, -415514911849718979442224509485056000000,
        -412720152768978735586879733760000000000, -172849485473816501404638904320000000000,
        -297781128110942494394752696320000000000, -252160569381940481487175837286400000000,
        -344710148337027693647226313113600000000, 2774685625943982775409001835266048000000,
        -2279206631482260826249046727327744000000, -3476116510754846473984986316800000000000,
        -7160371885503422863260914810880000000000, -449832631304299290166143316131840000000] := by rfl
    have hZeroFast1 : sumPrefix 12 (groupError prefix1 G1) +
        max 0 (10724946448442521166834994599952384000000 + sumPrefix 12 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 12).map (groupError prefix1 G1)).sum +
        max 0 (10724946448442521166834994599952384000000 + ((List.range 12).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 12 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (10724946448442521166834994599952384000000 + sumPrefix 12 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 6 12 G0 G1 row0 row1
      (-5282042605472530970556120868847616000000) (10724946448442521166834994599952384000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_eleventh_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_eleventh_trial_compressed_score
