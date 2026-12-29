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
theorem long_analytical_table_b_seventeenth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower8 : 2838 / 60000 ≤ Y 8) (hLower19 : 2862 / 60000 ≤ Y 19) (hLower23 : 5136 / 60000 ≤ Y 23) (hLower25 : 6708 / 60000 ≤ Y 25) (hLower27 : 8934 / 60000 ≤ Y 27) (hUpper3 : Y 3 ≤ 1026 / 60000) (hUpper5 : Y 5 ≤ 2940 / 60000) (hUpper7 : Y 7 ≤ 3036 / 60000) (hUpper9 : Y 9 ≤ 4050 / 60000) (hUpper13 : Y 13 ≤ 5874 / 60000) (hUpper16 : Y 16 ≤ 8676 / 60000) (hUpper18 : Y 18 ≤ 8994 / 60000) (hUpper21 : Y 21 ≤ 10200 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(0, 32322850560), (1, 12984491520), (3, 17608631040), (7, 25328983680), (8, 14794940160),
      (15, 7939451520), (17, 1362641280), (19, 16527911400)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 7, 8, 15, 17, 19] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 32322850560), (1, 2, 12984491520), (3, 4, 17608631040), (7, 8, 25328983680), (8, 9, 14794940160),
      (15, 16, 7939451520), (19, 24, 1362641280), (23, 32, 16527911400)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153140468480
    let kappa : ℤ := 615661696121472000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-5000436080640, 2241635235840, -32322850560), (11739179612160, -2449387100160, -58291833600),
      (-18034697640960, 7927781621760, -58291833600), (145992502656000, -46611326361600, -128726357760)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(46017683712000, -16935420902400, -128726357760), (147450870927360, -51676385080320, -128726357760),
      (-61702303703040, 4300795699200, -128726357760), (908517353103360, -328983379845120, -331358227200)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(441047429222400, -267345606528000, -464512688640), (615934000281600, -356982417792000, -464512688640),
      (-21951908858880, -245654679029760, -464512688640), (1211900712422400, -626799644190720, -464512688640)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(304563033815040, -484961717560320, -464512688640), (604754975784960, -659179737216000, -464512688640),
      (-613547529154560, -529250641920000, -464512688640), (2090390956093440, -709325382205440, -591543912960)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1367596989158400, -452724707635200, -591543912960),
      (1825259493657600, -589581709516800, -591543912960), (668165973995520, -440832758446080, -591543912960),
      (3204117703987200, -1030536425318400, -624247303680)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(1519495059962880, -834279426140160, -624247303680),
      (2259935711953920, -1086882568611840, -624247303680), (-26608475013120, -870144144629760, -624247303680),
      (1845024749568000, -898554488832000, -1153140468480)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(1383768562176000, -1242053100288000, -1153140468480),
      (2601484896890880, -1832085922867200, -1153140468480),
      (1402218809671680, -2640234678681600, -1153140468480), (2435432669429760, 0, -1153140468480)]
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
    let l (q : ℕ) : ℤ := if q ≤ 7 then 0 else if q ≤ 18 then 2838 else if q ≤ 22 then 2862 else if q ≤ 24 then 5136 else if q ≤ 26 then 6708 else 8934
    let r (q : ℕ) : ℤ := if q ≤ 3 then 1026 else if q ≤ 5 then 2940 else if q ≤ 7 then 3036 else if q ≤ 9 then 4050 else if q ≤ 13 then 5874 else if q ≤ 16 then 8676 else if q ≤ 18 then 8994 else if q ≤ 21 then 10200 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · by_cases hl0 : q ≤ 7
        · simpa [l, ite_eq_left hl0] using (hBounds q hq).1
        · by_cases hl1 : q ≤ 18
          · have hb := hLower8.trans (hOrder 8 q (by omega) hq)
            simpa [l, ite_eq_right hl0, ite_eq_left hl1] using hb
          · by_cases hl2 : q ≤ 22
            · have hb := hLower19.trans (hOrder 19 q (by omega) hq)
              simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_left hl2] using hb
            · by_cases hl3 : q ≤ 24
              · have hb := hLower23.trans (hOrder 23 q (by omega) hq)
                simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_right hl2, ite_eq_left hl3] using hb
              · by_cases hl4 : q ≤ 26
                · have hb := hLower25.trans (hOrder 25 q (by omega) hq)
                  simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_right hl2, ite_eq_right hl3, ite_eq_left hl4] using hb
                · have hb := hLower27.trans (hOrder 27 q (by omega) hq)
                  simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_right hl2, ite_eq_right hl3, ite_eq_right hl4] using hb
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
                    · by_cases hr7 : q ≤ 21
                      · have hb := (hOrder q 21 (by omega) (by omega)).trans hUpper21
                        simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4, ite_eq_right hr5, ite_eq_right hr6, ite_eq_left hr7] using hb
                      · simp only [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4, ite_eq_right hr5, ite_eq_right hr6, ite_eq_right hr7]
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
    let profile7 : Profile := (-100000, 1536000000000, [5259264, 15360000, 20480000], [0, 0], [2, 0])
    have hPiece7at0 : profilePiece profile7 0 = 0 := by
      norm_num [profilePiece, profile7, pieceResidual, abs, max_def, min_def]
    have hPiece7at1 : profilePiece profile7 1 = 0 := by
      norm_num [profilePiece, profile7, pieceResidual, abs, max_def, min_def]
    have hProf7 : profileError profile7 = 0 := by
      change profilePiece profile7 0 + (profilePiece profile7 1 + (0)) = 0
      simp only [hPiece7at0, hPiece7at1, add_zero]
    let profile21 : Profile := (400000, 0, [0, 1118208], [0], [4])
    have hPiece21at0 : profilePiece profile21 0 = 0 := by
      norm_num [profilePiece, profile21, pieceResidual, abs, max_def, min_def]
    have hProf21 : profileError profile21 = 0 := by
      change profilePiece profile21 0 + (0) = 0
      simp only [hPiece21at0, add_zero]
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
    let profile38 : Profile := (200000, -768000000000, [0, 7680000, 8884224], [0, 3], [1, 1])
    have hPiece38at0 : profilePiece profile38 0 = 0 := by
      norm_num [profilePiece, profile38, pieceResidual, abs, max_def, min_def]
    have hPiece38at1 : profilePiece profile38 1 = 0 := by
      norm_num [profilePiece, profile38, pieceResidual, abs, max_def, min_def]
    have hProf38 : profileError profile38 = 0 := by
      change profilePiece profile38 0 + (profilePiece profile38 1 + (0)) = 0
      simp only [hPiece38at0, hPiece38at1, add_zero]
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
    let profile50 : Profile := (399900, 0, [0, 1050624], [0], [4])
    have hPiece50at0 : profilePiece profile50 0 = 0 := by
      norm_num [profilePiece, profile50, pieceResidual, abs, max_def, min_def]
    have hProf50 : profileError profile50 = 0 := by
      change profilePiece profile50 0 + (0) = 0
      simp only [hPiece50at0, add_zero]
    let profile51 : Profile := (-5600, 789496627200, [2906112, 3840000, 7907874, 8884224], [4, 0, 0], [1, 2, 1])
    have hPiece51at0 : profilePiece profile51 0 = 0 := by
      norm_num [profilePiece, profile51, pieceResidual, abs, max_def, min_def]
    have hPiece51at1 : profilePiece profile51 1 = 0 := by
      norm_num [profilePiece, profile51, pieceResidual, abs, max_def, min_def]
    have hPiece51at2 : profilePiece profile51 2 = 0 := by
      norm_num [profilePiece, profile51, pieceResidual, abs, max_def, min_def]
    have hProf51 : profileError profile51 = 0 := by
      change profilePiece profile51 0 + (profilePiece profile51 1 + (profilePiece profile51 2 + (0))) = 0
      simp only [hPiece51at0, hPiece51at1, hPiece51at2, add_zero]
    let profile52 : Profile := (77800, 170434560000, [2906112, 7680345, 10444800], [0, 0], [2, 1])
    have hPiece52at0 : profilePiece profile52 0 = 0 := by
      norm_num [profilePiece, profile52, pieceResidual, abs, max_def, min_def]
    have hPiece52at1 : profilePiece profile52 1 = 0 := by
      norm_num [profilePiece, profile52, pieceResidual, abs, max_def, min_def]
    have hProf52 : profileError profile52 = 0 := by
      change profilePiece profile52 0 + (profilePiece profile52 1 + (0)) = 0
      simp only [hPiece52at0, hPiece52at1, add_zero]
    let profiles : List Profile := [profile0, profile2, profile7, profile21, profile36, profile38, profile44, profile46, profile50, profile51, profile52]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (263800, -73728000, 0, 3010560), (-100000, 1536000000000, 5259264, 20480000),
      (400000, 0, 0, 1118208), (-62600, 961536000000, 2930688, 20480000), (200000, -768000000000, 0, 8884224),
      (151000, -391680000000, 1363968, 9209856), (261800, -127795200, 0, 3108864), (399900, 0, 0, 1050624),
      (-5600, 789496627200, 2906112, 8884224), (77800, 170434560000, 2906112, 10444800)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf2, hProf7, hProf21, hProf36, hProf38, hProf44, hProf46, hProf50, hProf51, hProf52]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([8, 3, 3, 3, 1, 1, 7, 7, 9, 9, 9, 9, 9, 9, 9, 5, 6, 6, 10, 10, 10, 4, 4, 4, 2, 2, 2, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -5000436080640, 2241635235840, -32322850560, 399900, 0, 11531520),
      (1, 11739179612160, -2449387100160, -58291833600, 400000, 0, 3843840),
      (2, -18034697640960, 7927781621760, -58291833600, 400000, 0, 1921920),
      (3, 145992502656000, -46611326361600, -128726357760, 400000, 0, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 46017683712000, -16935420902400, -128726357760, 263800, -73728000, 768768),
      (5, 147450870927360, -51676385080320, -128726357760, 263800, -73728000, 549120),
      (6, -61702303703040, 4300795699200, -128726357760, 261800, -127795200, 411840),
      (7, 908517353103360, -328983379845120, -331358227200, 261800, -127795200, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 441047429222400, -267345606528000, -464512688640, -5600, 789496627200, 256256),
      (9, 615934000281600, -356982417792000, -464512688640, -5600, 789496627200, 209664),
      (10, -21951908858880, -245654679029760, -464512688640, -5600, 789496627200, 174720),
      (11, 1211900712422400, -626799644190720, -464512688640, -5600, 789496627200, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 304563033815040, -484961717560320, -464512688640, -5600, 789496627200, 126720),
      (13, 604754975784960, -659179737216000, -464512688640, -5600, 789496627200, 109824),
      (14, -613547529154560, -529250641920000, -464512688640, -5600, 789496627200, 96096),
      (15, 2090390956093440, -709325382205440, -591543912960, 200000, -768000000000, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1367596989158400, -452724707635200, -591543912960, 151000, -391680000000, 128128),
      (17, 1825259493657600, -589581709516800, -591543912960, 151000, -391680000000, 104832),
      (18, 668165973995520, -440832758446080, -591543912960, 77800, 170434560000, 87360),
      (19, 3204117703987200, -1030536425318400, -624247303680, 77800, 170434560000, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 1519495059962880, -834279426140160, -624247303680, 77800, 170434560000, 63360),
      (21, 2259935711953920, -1086882568611840, -624247303680, -62600, 961536000000, 54912),
      (22, -26608475013120, -870144144629760, -624247303680, -62600, 961536000000, 48048),
      (23, 1845024749568000, -898554488832000, -1153140468480, -62600, 961536000000, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 1383768562176000, -1242053100288000, -1153140468480, -100000, 1536000000000, 96096),
      (25, 2601484896890880, -1832085922867200, -1153140468480, -100000, 1536000000000, 68640),
      (26, 1402218809671680, -2640234678681600, -1153140468480, -100000, 1536000000000, 51480),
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
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -912384719688164951552163840000 := by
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
    let coeff0at0 : List ℤ := [-6353449353242979306703694069760000000, 1443525188292449512602992640000000000,
      -1443468513278949512404008960000000000, 1075136341097703774760206336000000000]
    let coeff0at4 : List ℤ := [-402256439797569012306089607168000000, 14610684310880337011807354880000000,
      -687805311676697200570914570240000000, 239563809213841365790202265600000000]
    let coeff0at8 : List ℤ := [-210232566555466496142729019392000000, -145326137814072126763117314048000000,
      -567480383545480864760636375040000000, -23850654213643762897130618880000000]
    let coeff0at12 : List ℤ := [-386463348385369931666990039040000000, -310809388074952659493158125568000000,
      -564286179971976270074842447872000000, 152303778331261337201541120000000000]
    let coeff0at16 : List ℤ := [-12255021488284512162687221760000000, 22974988167688361655989698560000000,
      -163035084593164257441727119360000000, 139038945970618491447426416640000000]
    let coeff0at20 : List ℤ := [-100807721696472468330255482880000000, 64477589632543737489320312832000000,
      -102747744693145621854286774272000000, 302882780005492238409189556224000000]
    let coeff0at24 : List ℤ := [-92178445984703101412573184000000000, 17357558230379029195653120000000000,
      -228072109811518657894809600000000000, 1298789404684410809997066240000000000]
    let coeff0at28 : List ℤ := [472287056248876658180751360000000000, 1151199699606636854315581440000000000,
      -2922587869997048581087798335897600000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 7, 10, 11, 12, 13, 14, 15, 19, 23, 27, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = 5486119797585012320499251470663680000000 := by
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
    let prefixValues0 : List ℤ := [0, -6353449353242979306703694069760000000, -4909924164950529794100701429760000000,
      -6353392678229479306504710389760000000, -5278256337131775531744504053760000000,
      -5680512776929344544050593660928000000, -5665902092618464207038786306048000000,
      -6353707404295161407609700876288000000, -6114143595081320041819498610688000000,
      -6324376161636786537962227630080000000, -6469702299450858664725344944128000000,
      -7037182682996339529485981319168000000, -7061033337209983292383111938048000000,
      -7447496685595353224050101977088000000, -7758306073670305883543260102656000000,
      -8322592253642282153618102550528000000, -8170288475311020816416561430528000000,
      -8182543496799305328579248652288000000, -8159568508631616966923258953728000000,
      -8322603593224781224364986073088000000, -8183564647254162732917559656448000000,
      -8284372368950635201247815139328000000, -8219894779318091463758494826496000000,
      -8322642524011237085612781600768000000, -8019759744005744847203592044544000000,
      -8111938189990447948616165228544000000, -8094580631760068919420512108544000000,
      -8322652741571587577315321708544000000, -7023863336887176767318255468544000000,
      -6551576280638300109137504108544000000, -5400376581031663254821922668544000000,
      -8322964451028711835909721004441600000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 12).map (groupError prefix0 G0) = List.replicate 12 0 := by rfl
    have hSupport0 : (List.range 12).map (groupSupport prefix0 G0) =
        [0, 0, -329193512451868815694197864529920000000, -1610509328502074694190686032363520000000,
        -67688156658320999102056696381440000000, -1096782982717679866070917730795520000000,
        -882077043356715647641582760361984000000, -1601444178760468654472402867060736000000,
        -32181735132362779655437025280000000, -111419910836674891190800220160000000,
        -68539394831098340639042961408000000, -2784812289948126282363309549158400000] := by rfl
    have hZeroFast0 : sumPrefix 12 (groupError prefix0 G0) +
        max 0 (5486119797585012320499251470663680000000 + sumPrefix 12 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 12).map (groupError prefix0 G0)).sum +
        max 0 (5486119797585012320499251470663680000000 + ((List.range 12).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 12 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (5486119797585012320499251470663680000000 + sumPrefix 12 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [4329866258191724868651964170240000000, 146477240278114992390144000000000000,
      -393949545438191618831155200000000000, -1146293366229140388226007040000000000]
    let coeff1at4 : List ℤ := [-760975613729400574784902791168000000, -543852631399182229790911365120000000,
      -661661201553060745143637770240000000, -970226414461625657641559654400000000]
    let coeff1at8 : List ℤ := [-839433180928005929333415739392000000, -707748476240993209844968194048000000,
      -836248831660569433962750935040000000, -514849702144159462827365498880000000]
    let coeff1at12 : List ℤ := [-665567172273923794603647959040000000, -595757881374055151037283565568000000,
      -739448228429619982704807247872000000, -499807365703584199622000640000000000]
    let coeff1at16 : List ℤ := [-278628076842630078887897333760000000, -209245078727446137606179389440000000,
      -283612816751375104582468239360000000, -62776900759142143802851983360000000]
    let coeff1at20 : List ℤ := [-220843267594126142500377722880000000, -52981099111068950035660013568000000,
      -174743987472295504259812687872000000, -366239603622025262367586123776000000]
    let coeff1at24 : List ℤ := [-503251287673384679352827904000000000, -292005454475966453309767680000000000,
      -478849055446454603297587200000000000, 1298789404684410809997066240000000000]
    let coeff1at28 : List ℤ := [472287056248876658180751360000000000, 1151199699606636854315581440000000000,
      -2922587869997048581087798335897600000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 28511672337003370699782876750151680000000 := by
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
    let prefixValues1 : List ℤ := [0, 4329866258191724868651964170240000000, 4476343498469839861042108170240000000,
      4082393953031648242210952970240000000, 2936100586802507853984945930240000000,
      2175124973073107279200043139072000000, 1631272341673925049409131773952000000,
      969611140120864304265494003712000000, -615274340761353376065650688000000,
      -840048455268767282709481390080000000, -1547796931509760492554449584128000000,
      -2384045763170329926517200519168000000, -2898895465314489389344566018048000000,
      -3564462637588413183948213977088000000, -4160220518962468334985497542656000000,
      -4899668747392088317690304790528000000, -5399476113095672517312305430528000000,
      -5678104189938302596200202764288000000, -5887349268665748733806382153728000000,
      -6170962085417123838388850393088000000, -6233738986176265982191702376448000000,
      -6454582253770392124692080099328000000, -6507563352881461074727740112896000000,
      -6682307340353756578987552800768000000, -7048546943975781841355138924544000000,
      -7551798231649166520707966828544000000, -7843803686125132974017734508544000000,
      -8322652741571587577315321708544000000, -7023863336887176767318255468544000000,
      -6551576280638300109137504108544000000, -5400376581031663254821922668544000000,
      -8322964451028711835909721004441600000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 21).map (groupError prefix1 G1) = List.replicate 21 0 := by rfl
    have hSupport1 : (List.range 21).map (groupSupport prefix1 G1) =
        [0, -2382311367473680827448233868394496000000, -2008590175571938729540019734708224000000,
        -2373274184252696053586287153643520000000, -1461143454685124555504063285821440000000,
        -1888879634913395729085152907755520000000, -1690760867339568518643810759081984000000,
        -2098554072283261510916242969460736000000, -1418453303866771958527237816320000000000,
        -790746482079384163883852633210880000000, -593837533428492138526337107230720000000,
        -804893173940402546805044863303680000000, -179667489972664815563762376376320000000,
        -632053431854389019836081042882560000000, -151631905655879335002058958831616000000,
        -500117292145709733191583912689664000000, -1881006604202721747519922331713536000000,
        -2584698613490503713156124114944000000000, -1958772588624782968801921597440000000000,
        -3212119463934817478920214937600000000000, -2784812289948126282363309549158400000] := by rfl
    have hZeroFast1 : sumPrefix 21 (groupError prefix1 G1) +
        max 0 (28511672337003370699782876750151680000000 + sumPrefix 21 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 21).map (groupError prefix1 G1)).sum +
        max 0 (28511672337003370699782876750151680000000 + ((List.range 21).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 21 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (28511672337003370699782876750151680000000 + sumPrefix 21 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 12 21 G0 G1 row0 row1
      (5486119797585012320499251470663680000000) (28511672337003370699782876750151680000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_seventeenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_seventeenth_trial_compressed_score
