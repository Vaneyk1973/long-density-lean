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
theorem long_analytical_table_b_fifteenth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower7 : 3036 / 60000 ≤ Y 7) (hLower23 : 5136 / 60000 ≤ Y 23) (hLower25 : 6708 / 60000 ≤ Y 25) (hLower27 : 8934 / 60000 ≤ Y 27) (hUpper3 : Y 3 ≤ 1026 / 60000) (hUpper5 : Y 5 ≤ 2940 / 60000) (hUpper7 : Y 7 ≤ 3960 / 60000) (hUpper9 : Y 9 ≤ 4050 / 60000) (hUpper13 : Y 13 ≤ 5874 / 60000) (hUpper16 : Y 16 ≤ 8676 / 60000) (hUpper18 : Y 18 ≤ 8994 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(0, 37177620480), (1, 10995304320), (3, 17870973120), (7, 69042093120), (15, 9572603040),
      (17, 5177172000), (19, 6023417400)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 7, 15, 17, 19] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 37177620480), (1, 2, 10995304320), (3, 4, 17870973120), (7, 8, 69042093120),
      (15, 16, 9572603040), (19, 24, 5177172000), (23, 32, 6023417400)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153152000000
    let kappa : ℤ := 748972224000000000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-5058739445760, 2231948759040, -37177620480), (11707767751680, -2407873628160, -59168229120),
      (-18097936496640, 8048170690560, -59168229120), (145763025408000, -46618706534400, -130652121600)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(45671738112000, -17015968569600, -130652121600), (146967377356800, -51793579918080, -130652121600),
      (-62349544857600, 3952636047360, -130652121600), (756623433646080, -401186008903680, -682988866560)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(323077212057600, -329860109779200, -682988866560), (471748948070400, -438158725804800, -682988866560),
      (-194981582315520, -379824652247040, -682988866560), (1007423476899840, -753895260518400, -682988866560)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(65995165716480, -701254044691200, -682988866560), (329486892134400, -924465779677440, -682988866560),
      (-928152671846400, -959697006428160, -682988866560), (1879076866867200, -416765369180160, -836150515200)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1103441923584000, -358590257625600, -836150515200),
      (1502404839936000, -465980305190400, -836150515200), (280725167923200, -396108819025920, -836150515200),
      (2574878635929600, -940820092692480, -960402643200)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(785360627251200, -897361191767040, -960402643200),
      (1412862587136000, -1144908024099840, -960402643200),
      (-994718140416000, -1169373250805760, -960402643200),
      (1845043200000000, -507202375680000, -1153152000000)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(1383782400000000, -722253692160000, -1153152000000),
      (2601510912000000, -667683771955200, -1153152000000),
      (1402232832000000, -962204789145600, -1153152000000), (2435457024000000, 0, -1153152000000)]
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
    let l (q : ℕ) : ℤ := if q ≤ 6 then 0 else if q ≤ 22 then 3036 else if q ≤ 24 then 5136 else if q ≤ 26 then 6708 else 8934
    let r (q : ℕ) : ℤ := if q ≤ 3 then 1026 else if q ≤ 5 then 2940 else if q ≤ 7 then 3960 else if q ≤ 9 then 4050 else if q ≤ 13 then 5874 else if q ≤ 16 then 8676 else if q ≤ 18 then 8994 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · by_cases hl0 : q ≤ 6
        · simpa [l, ite_eq_left hl0] using (hBounds q hq).1
        · by_cases hl1 : q ≤ 22
          · have hb := hLower7.trans (hOrder 7 q (by omega) hq)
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
    let profile21 : Profile := (400000, 0, [0, 1118208], [0], [4])
    have hPiece21at0 : profilePiece profile21 0 = 0 := by
      norm_num [profilePiece, profile21, pieceResidual, abs, max_def, min_def]
    have hProf21 : profileError profile21 = 0 := by
      change profilePiece profile21 0 + (0) = 0
      simp only [hPiece21at0, add_zero]
    let profile38 : Profile := (200000, -768000000000, [0, 7680000, 8884224], [0, 3], [1, 1])
    have hPiece38at0 : profilePiece profile38 0 = 0 := by
      norm_num [profilePiece, profile38, pieceResidual, abs, max_def, min_def]
    have hPiece38at1 : profilePiece profile38 1 = 0 := by
      norm_num [profilePiece, profile38, pieceResidual, abs, max_def, min_def]
    have hProf38 : profileError profile38 = 0 := by
      change profilePiece profile38 0 + (profilePiece profile38 1 + (0)) = 0
      simp only [hPiece38at0, hPiece38at1, add_zero]
    let profile42 : Profile := (400100, -96000000, [0, 960000, 1050624], [0, 6], [4, 1])
    have hPiece42at0 : profilePiece profile42 0 = 0 := by
      norm_num [profilePiece, profile42, pieceResidual, abs, max_def, min_def]
    have hPiece42at1 : profilePiece profile42 1 = 0 := by
      norm_num [profilePiece, profile42, pieceResidual, abs, max_def, min_def]
    have hProf42 : profileError profile42 = 0 := by
      change profilePiece profile42 0 + (profilePiece profile42 1 + (0)) = 0
      simp only [hPiece42at0, hPiece42at1, add_zero]
    let profile43 : Profile := (-62600, 1008384000000, [3108864, 3840000, 8884224], [4, 0], [1, 2])
    have hPiece43at0 : profilePiece profile43 0 = 0 := by
      norm_num [profilePiece, profile43, pieceResidual, abs, max_def, min_def]
    have hPiece43at1 : profilePiece profile43 1 = 0 := by
      norm_num [profilePiece, profile43, pieceResidual, abs, max_def, min_def]
    have hProf43 : profileError profile43 = 0 := by
      change profilePiece profile43 0 + (profilePiece profile43 1 + (0)) = 0
      simp only [hPiece43at0, hPiece43at1, add_zero]
    let profile44 : Profile := (151000, -391680000000, [1363968, 7680000, 9209856], [0, 3], [1, 1])
    have hPiece44at0 : profilePiece profile44 0 = 0 := by
      norm_num [profilePiece, profile44, pieceResidual, abs, max_def, min_def]
    have hPiece44at1 : profilePiece profile44 1 = 0 := by
      norm_num [profilePiece, profile44, pieceResidual, abs, max_def, min_def]
    have hProf44 : profileError profile44 = 0 := by
      change profilePiece profile44 0 + (profilePiece profile44 1 + (0)) = 0
      simp only [hPiece44at0, hPiece44at1, add_zero]
    let profile45 : Profile := (-66400, 1019904000000, [3108864, 3840000, 15360000, 20480000], [4, 0, 0], [1, 2, 0])
    have hPiece45at0 : profilePiece profile45 0 = 0 := by
      norm_num [profilePiece, profile45, pieceResidual, abs, max_def, min_def]
    have hPiece45at1 : profilePiece profile45 1 = 0 := by
      norm_num [profilePiece, profile45, pieceResidual, abs, max_def, min_def]
    have hPiece45at2 : profilePiece profile45 2 = 0 := by
      norm_num [profilePiece, profile45, pieceResidual, abs, max_def, min_def]
    have hProf45 : profileError profile45 = 0 := by
      change profilePiece profile45 0 + (profilePiece profile45 1 + (profilePiece profile45 2 + (0))) = 0
      simp only [hPiece45at0, hPiece45at1, hPiece45at2, add_zero]
    let profiles : List Profile := [profile0, profile2, profile4, profile21, profile38, profile42, profile43, profile44, profile45]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (263800, -73728000, 0, 3010560), (200000, 0, 0, 4147200), (400000, 0, 0, 1118208),
      (200000, -768000000000, 0, 8884224), (400100, -96000000, 0, 1050624),
      (-62600, 1008384000000, 3108864, 8884224), (151000, -391680000000, 1363968, 9209856),
      (-66400, 1019904000000, 3108864, 20480000)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf2, hProf4, hProf21, hProf38, hProf42, hProf43, hProf44, hProf45]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([3, 5, 5, 3, 1, 1, 2, 6, 6, 6, 6, 6, 6, 6, 6, 4, 7, 7, 8, 8, 8, 8, 8, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -5058739445760, 2231948759040, -37177620480, 400000, 0, 11531520),
      (1, 11707767751680, -2407873628160, -59168229120, 400100, -96000000, 3843840),
      (2, -18097936496640, 8048170690560, -59168229120, 400100, -96000000, 1921920),
      (3, 145763025408000, -46618706534400, -130652121600, 400000, 0, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 45671738112000, -17015968569600, -130652121600, 263800, -73728000, 768768),
      (5, 146967377356800, -51793579918080, -130652121600, 263800, -73728000, 549120),
      (6, -62349544857600, 3952636047360, -130652121600, 200000, 0, 411840),
      (7, 756623433646080, -401186008903680, -682988866560, -62600, 1008384000000, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 323077212057600, -329860109779200, -682988866560, -62600, 1008384000000, 256256),
      (9, 471748948070400, -438158725804800, -682988866560, -62600, 1008384000000, 209664),
      (10, -194981582315520, -379824652247040, -682988866560, -62600, 1008384000000, 174720),
      (11, 1007423476899840, -753895260518400, -682988866560, -62600, 1008384000000, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 65995165716480, -701254044691200, -682988866560, -62600, 1008384000000, 126720),
      (13, 329486892134400, -924465779677440, -682988866560, -62600, 1008384000000, 109824),
      (14, -928152671846400, -959697006428160, -682988866560, -62600, 1008384000000, 96096),
      (15, 1879076866867200, -416765369180160, -836150515200, 200000, -768000000000, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1103441923584000, -358590257625600, -836150515200, 151000, -391680000000, 128128),
      (17, 1502404839936000, -465980305190400, -836150515200, 151000, -391680000000, 104832),
      (18, 280725167923200, -396108819025920, -836150515200, -66400, 1019904000000, 87360),
      (19, 2574878635929600, -940820092692480, -960402643200, -66400, 1019904000000, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 785360627251200, -897361191767040, -960402643200, -66400, 1019904000000, 63360),
      (21, 1412862587136000, -1144908024099840, -960402643200, -66400, 1019904000000, 54912),
      (22, -994718140416000, -1169373250805760, -960402643200, -66400, 1019904000000, 48048),
      (23, 1845043200000000, -507202375680000, -1153152000000, 0, 0, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 1383782400000000, -722253692160000, -1153152000000, 0, 0, 96096),
      (25, 2601510912000000, -667683771955200, -1153152000000, 0, 0, 68640),
      (26, 1402232832000000, -962204789145600, -1153152000000, 0, 0, 51480),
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
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -1123371390710480458324377600000 := by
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
    let coeff0at0 : List ℤ := [-7308809740960025660935372800000000000, 1436671554476579155206828195840000000,
      -1436750502770384655484012462080000000, 1040417227827603652862803968000000000]
    let coeff0at4 : List ℤ := [-423319177079161930700952698880000000, -523574312924128822375219200000000,
      -616501543789573593083412480000000000, 176729364342650966168662179840000000]
    let coeff0at8 : List ℤ := [-536875362309503830626693808128000000, -428076958050005390564190584832000000,
      -886062257542678067769885327360000000, -242567374446398040335890513920000000]
    let coeff0at12 : List ℤ := [-654674444509899522542256783360000000, -557271581406879721637346803712000000,
      -866815568283429421132176949248000000, 306332646116649223669678080000000000]
    let coeff0at16 : List ℤ := [-179320540362338777735312179200000000, -106770132874816986435865804800000000,
      -20244445970991641325364838400000000, 260549477450514583417729843200000000]
    let coeff0at20 : List ℤ := [-46439365167127641209595494400000000, -8184876420841108101849415680000000,
      -206077030440370001305896222720000000, 637877276942502239561318400000000000]
    let coeff0at24 : List ℤ := [-20725737575763961656115200000000000, 220480099783145615366553600000000000,
      -51147753892589465291980800000000000, 1298802392708337893376000000000000000]
    let coeff0at28 : List ℤ := [472291779166668324864000000000000000, 1151211211718754041856000000000000000,
      -3708812883440013021492019200000000000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 3, 7, 9, 10, 11, 12, 13, 14, 15, 19, 23, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = 12010380155918379123299839062835200000000 := by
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
    let prefixValues0 : List ℤ := [0, -7308809740960025660935372800000000000, -5872138186483446505728544604160000000,
      -7308888689253831161212557066240000000, -6268471461426227508349753098240000000,
      -6691790638505389439050705797120000000, -6692314212818313567873081016320000000,
      -7308815756607887160956493496320000000, -7132086392265236194787831316480000000,
      -7668961754574740025414525124608000000, -8097038712624745415978715709440000000,
      -8983100970167423483748601036800000000, -9225668344613821524084491550720000000,
      -9880342789123721046626748334080000000, -10437614370530600768264095137792000000,
      -11304429938814030189396272087040000000, -10998097292697380965726594007040000000,
      -11177417833059719743461906186240000000, -11284187965934536729897771991040000000,
      -11304432411905528371223136829440000000, -11043882934455013787805406986240000000,
      -11090322299622141429015002480640000000, -11098507176042982537116851896320000000,
      -11304584206483352538422748119040000000, -10666706929540850298861429719040000000,
      -10687432667116614260517544919040000000, -10466952567333468645150991319040000000,
      -10518100321226058110442972119040000000, -9219297928517720217066972119040000000,
      -8747006149351051892202972119040000000, -7595794937632297850346972119040000000,
      -11304607821072310871838991319040000000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 13).map (groupError prefix0 G0) = List.replicate 13 0 := by rfl
    have hSupport0 : (List.range 13).map (groupSupport prefix0 G0) =
        [0, 0, 74828894738544262721222737920000000, -1093403249827365296494584023482368000000,
        -1299641644639816365752882615549952000000, -2690085013899570613749371853864960000000,
        -736434548819264450459763600261120000000, -1987591613532054950438291594280960000000,
        -1691876521151286834890984896069632000000, -2631652065308491722557289217916928000000,
        -7508305788480026361357926400000000, -460848338274171618019875225600000000,
        -210972737753750740716748800000000000] := by rfl
    have hZeroFast0 : sumPrefix 13 (groupError prefix0 G0) +
        max 0 (12010380155918379123299839062835200000000 + sumPrefix 13 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 13).map (groupError prefix0 G0)).sum +
        max 0 (12010380155918379123299839062835200000000 + ((List.range 13).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 13 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (12010380155918379123299839062835200000000 + sumPrefix 13 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [3328341495841951079611760640000000000, 161606642001638651569467555840000000,
      -371293834163566099893929902080000000, -1181364208067870814388617216000000000]
    let coeff1at4 : List ℤ := [-783744478824800906577319034880000000, -560253406974159379244462899200000000,
      -592473861628326755476439040000000000, -1298575897812374041477156700160000000]
    let coeff1at8 : List ℤ := [-1313204498312450364741808816128000000, -1118391782778659755128187256832000000,
      -1301624797379026912495911567360000000, -833125870426065804197804113920000000]
    let coeff1at12 : List ℤ := [-1058258229174891333729763983360000000, -956897231518978710084425613312000000,
      -1184439167066016933602182299648000000, -76816397338086128285122560000000000]
    let coeff1at16 : List ℤ := [-390306998430805511766225715200000000, -290306996207661707961355468800000000,
      -128589168932079257715631718400000000, 76303293655079354025325363200000000]
    let coeff1at20 : List ℤ := [-175551071804166816477374054400000000, -131914338210410527599970222080000000,
      -302831666995762394879565496320000000, 260181247581288792273715200000000000]
    let coeff1at24 : List ℤ := [-259764533572094767241625600000000000, 107736117282620929002700800000000000,
      -142540681970381993961062400000000000, 1298802392708337893376000000000000000]
    let coeff1at28 : List ℤ := [472291779166668324864000000000000000, 1151211211718754041856000000000000000,
      -3708812883440013021492019200000000000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 27, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 38967141889524723767399935062835200000000 := by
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
    let prefixValues1 : List ℤ := [0, 3328341495841951079611760640000000000, 3489948137843589731181228195840000000,
      3118654303680023631287298293760000000, 1937290095612152816898681077760000000,
      1153545616787351910321362042880000000, 593292209813192531076899143680000000,
      818348184865775600460103680000000, -1297757549627508265876696596480000000,
      -2610962047939958630618505412608000000, -3729353830718618385746692669440000000,
      -5030978628097645298242604236800000000, -5864104498523711102440408350720000000,
      -6922362727698602436170172334080000000, -7879259959217581146254597947392000000,
      -9063699126283598079856780247040000000, -9140515523621684208141902807040000000,
      -9530822522052489719908128522240000000, -9821129518260151427869483991040000000,
      -9949718687192230685585115709440000000, -9873415393537151331559790346240000000,
      -10048966465341318148037164400640000000, -10180880803551728675637134622720000000,
      -10483712470547491070516700119040000000, -10223531222966202278242984919040000000,
      -10483295756538297045484610519040000000, -10375559639255676116481909719040000000,
      -10518100321226058110442972119040000000, -9219297928517720217066972119040000000,
      -8747006149351051892202972119040000000, -7595794937632297850346972119040000000,
      -11304607821072310871838991319040000000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 18).map (groupError prefix1 G1) = List.replicate 18 0 := by rfl
    have hSupport1 : (List.range 18).map (groupSupport prefix1 G1) =
        [839625237672285766072066375680000000, -3942476425758367589924647741685760000000,
        -3986888856876599307356131565764608000000, -3395437452516011016569176511741952000000,
        -3951732884842725706337587518504960000000, -2529370142613535781544533289861120000000,
        -3212871983774970089203563453480960000000, -2905139994891619363816316162015232000000,
        -3595957311212427410416225461731328000000, -233214582318429485473632092160000000000,
        -1184972047235925533722261271347200000000, -881372040486460945370675203276800000000,
        -390396716877792626424657897062400000000, -301316254460629536004419826483200000000,
        -400491930806806361793509594234880000000, -919396940999134630854360846827520000000,
        -230673702351827703825432576000000000000, -7026658003626422170312035532800000000000] := by rfl
    have hZeroFast1 : sumPrefix 18 (groupError prefix1 G1) +
        max 0 (38967141889524723767399935062835200000000 + sumPrefix 18 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 18).map (groupError prefix1 G1)).sum +
        max 0 (38967141889524723767399935062835200000000 + ((List.range 18).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 18 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (38967141889524723767399935062835200000000 + sumPrefix 18 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 13 18 G0 G1 row0 row1
      (12010380155918379123299839062835200000000) (38967141889524723767399935062835200000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_fifteenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_fifteenth_trial_compressed_score
