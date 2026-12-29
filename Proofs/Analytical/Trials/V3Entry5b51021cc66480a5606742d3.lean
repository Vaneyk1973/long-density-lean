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
theorem long_analytical_table_b_twelfth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower17 : 1302 / 60000 ≤ Y 17) (hLower23 : 5136 / 60000 ≤ Y 23) (hLower25 : 6708 / 60000 ≤ Y 25) (hLower27 : 8934 / 60000 ≤ Y 27) (hUpper3 : Y 3 ≤ 1026 / 60000) (hUpper19 : Y 19 ≤ 2862 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(1, 26205379200), (3, 18473495040), (7, 12523230720), (18, 10861868160), (20, 11680468800),
      (21, 966485520)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [1, 3, 7, 18, 20, 21] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(1, 2, 26205379200), (3, 4, 18473495040), (7, 8, 12523230720), (21, 28, 10861868160),
      (25, 48, 11680468800), (27, 64, 966485520)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153140468480
    let kappa : ℤ := 381804809113728000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-4612561873920, 2306280936960, 0), (11950898319360, -2725567004160, -52410758400),
      (-17611260226560, 7128693411840, -52410758400), (146283096960000, -46984947609600, -126304738560)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(46453575168000, -17288285414400, -126304738560), (148061118965760, -52394568145920, -126304738560),
      (-60888639651840, 3362591232000, -126304738560), (953820174827520, -308352660295680, -226490584320)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(569579365555200, -202864575513600, -226490584320), (773028589132800, -272990516198400, -226490584320),
      (166561597762560, -116011334799360, -226490584320), (1434689402065920, -493486140026880, -226490584320)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(564483171732480, -273595505863680, -226490584320), (904662827228160, -398219779077120, -226490584320),
      (-270795698933760, -120227443015680, -226490584320), (2405797032038400, -652361518448640, -226490584320)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1761854584089600, -481857939763200, -226490584320),
      (2307129887462400, -630121921228800, -226490584320), (1246410446561280, -348420356444160, -226490584320),
      (3948718282629120, -1074913865625600, -226490584320)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(2388195735045120, -659774717521920, -226490584320),
      (2495869227371520, -1501612117125120, -530622892800),
      (243029828321280, -1100588511559680, -530622892800), (2442641622220800, -984625754112000, -530622892800)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(2280193871155200, -1193173622784000, -530622892800),
      (2726184724623360, -2956313457377280, -1091285395200),
      (1568485246648320, -2367730654248960, -1091285395200),
      (2435432669429760, -1430321769676800, -1153140468480)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(3542447519170560, -300863076433920, -1153140468480), (3837651479101440, 0, -1153140468480),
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
    let l (q : ℕ) : ℤ := if q ≤ 16 then 0 else if q ≤ 22 then 1302 else if q ≤ 24 then 5136 else if q ≤ 26 then 6708 else 8934
    let r (q : ℕ) : ℤ := if q ≤ 3 then 1026 else if q ≤ 19 then 2862 else 20000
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
        · by_cases hr1 : q ≤ 19
          · have hb := (hOrder q 19 (by omega) (by omega)).trans hUpper19
            simpa [r, ite_eq_right hr0, ite_eq_left hr1] using hb
          · simp only [r, ite_eq_right hr0, ite_eq_right hr1]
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
    let profile7 : Profile := (-100000, 1536000000000, [5259264, 15360000, 20480000], [0, 0], [2, 0])
    have hPiece7at0 : profilePiece profile7 0 = 0 := by
      norm_num [profilePiece, profile7, pieceResidual, abs, max_def, min_def]
    have hPiece7at1 : profilePiece profile7 1 = 0 := by
      norm_num [profilePiece, profile7, pieceResidual, abs, max_def, min_def]
    have hProf7 : profileError profile7 = 0 := by
      change profilePiece profile7 0 + (profilePiece profile7 1 + (0)) = 0
      simp only [hPiece7at0, hPiece7at1, add_zero]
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
    let profile32 : Profile := (265500, 0, [0, 2892655, 2930688], [0, 4], [3, 1])
    have hPiece32at0 : profilePiece profile32 0 = 0 := by
      norm_num [profilePiece, profile32, pieceResidual, abs, max_def, min_def]
    have hPiece32at1 : profilePiece profile32 1 = 0 := by
      norm_num [profilePiece, profile32, pieceResidual, abs, max_def, min_def]
    have hProf32 : profileError profile32 = 0 := by
      change profilePiece profile32 0 + (profilePiece profile32 1 + (0)) = 0
      simp only [hPiece32at0, hPiece32at1, add_zero]
    let profile33 : Profile := (200000, 192000000000, [1118208, 1920000, 2880000, 3176448], [0, 0, 4], [4, 3, 1])
    have hPiece33at0 : profilePiece profile33 0 = 0 := by
      norm_num [profilePiece, profile33, pieceResidual, abs, max_def, min_def]
    have hPiece33at1 : profilePiece profile33 1 = 0 := by
      norm_num [profilePiece, profile33, pieceResidual, abs, max_def, min_def]
    have hPiece33at2 : profilePiece profile33 2 = 0 := by
      norm_num [profilePiece, profile33, pieceResidual, abs, max_def, min_def]
    have hProf33 : profileError profile33 = 0 := by
      change profilePiece profile33 0 + (profilePiece profile33 1 + (profilePiece profile33 2 + (0))) = 0
      simp only [hPiece33at0, hPiece33at1, hPiece33at2, add_zero]
    let profile34 : Profile := (-64000, 983040000000, [6868992, 15360000, 20480000], [0, 0], [1, 0])
    have hPiece34at0 : profilePiece profile34 0 = 0 := by
      norm_num [profilePiece, profile34, pieceResidual, abs, max_def, min_def]
    have hPiece34at1 : profilePiece profile34 1 = 0 := by
      norm_num [profilePiece, profile34, pieceResidual, abs, max_def, min_def]
    have hProf34 : profileError profile34 = 0 := by
      change profilePiece profile34 0 + (profilePiece profile34 1 + (0)) = 0
      simp only [hPiece34at0, hPiece34at1, add_zero]
    let profiles : List Profile := [profile0, profile7, profile20, profile21, profile32, profile33, profile34]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (-100000, 1536000000000, 5259264, 20480000),
      (-36900, 566521651200, 1333248, 20480000), (400000, 0, 0, 1118208), (265500, 0, 0, 2930688),
      (200000, 192000000000, 1118208, 3176448), (-64000, 983040000000, 6868992, 20480000)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf7, hProf20, hProf21, hProf32, hProf33, hProf34]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([0, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 5, 2, 2, 2, 2, 2, 1, 1, 1, 6, 0, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -4612561873920, 2306280936960, 0, 0, 0, 11531520),
      (1, 11950898319360, -2725567004160, -52410758400, 400000, 0, 3843840),
      (2, -17611260226560, 7128693411840, -52410758400, 400000, 0, 1921920),
      (3, 146283096960000, -46984947609600, -126304738560, 400000, 0, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 46453575168000, -17288285414400, -126304738560, 265500, 0, 768768),
      (5, 148061118965760, -52394568145920, -126304738560, 265500, 0, 549120),
      (6, -60888639651840, 3362591232000, -126304738560, 265500, 0, 411840),
      (7, 953820174827520, -308352660295680, -226490584320, 265500, 0, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 569579365555200, -202864575513600, -226490584320, 265500, 0, 256256),
      (9, 773028589132800, -272990516198400, -226490584320, 265500, 0, 209664),
      (10, 166561597762560, -116011334799360, -226490584320, 265500, 0, 174720),
      (11, 1434689402065920, -493486140026880, -226490584320, 265500, 0, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 564483171732480, -273595505863680, -226490584320, 265500, 0, 126720),
      (13, 904662827228160, -398219779077120, -226490584320, 265500, 0, 109824),
      (14, -270795698933760, -120227443015680, -226490584320, 265500, 0, 96096),
      (15, 2405797032038400, -652361518448640, -226490584320, 265500, 0, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1761854584089600, -481857939763200, -226490584320, 265500, 0, 128128),
      (17, 2307129887462400, -630121921228800, -226490584320, 265500, 0, 104832),
      (18, 1246410446561280, -348420356444160, -226490584320, 200000, 192000000000, 87360),
      (19, 3948718282629120, -1074913865625600, -226490584320, -36900, 566521651200, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 2388195735045120, -659774717521920, -226490584320, -36900, 566521651200, 63360),
      (21, 2495869227371520, -1501612117125120, -530622892800, -36900, 566521651200, 54912),
      (22, 243029828321280, -1100588511559680, -530622892800, -36900, 566521651200, 48048),
      (23, 2442641622220800, -984625754112000, -530622892800, -36900, 566521651200, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 2280193871155200, -1193173622784000, -530622892800, -100000, 1536000000000, 96096),
      (25, 2726184724623360, -2956313457377280, -1091285395200, -100000, 1536000000000, 68640),
      (26, 1568485246648320, -2367730654248960, -1091285395200, -100000, 1536000000000, 51480),
      (27, 2435432669429760, -1430321769676800, -1153140468480, -64000, 983040000000, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 3542447519170560, -300863076433920, -1153140468480, 0, 0, 60060),
      (29, 3837651479101440, 0, -1153140468480, 0, 0, 90090),
      (30, 9446526717788160, 0, -1153140468480, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -511530032320789158517800960000 := by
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
    let coeff0at0 : List ℤ := [0, 1488739254618005226903306240000000000, -1488229179496505225112453120000000000,
      1081257242555703796250443776000000000]
    let coeff0at4 : List ℤ := [-399813089285562403727584788480000000, 11359280425170754167688396800000000,
      -692712385286124396370880102400000000, 785862354523597527649458585600000000]
    let coeff0at8 : List ℤ := [3617381393142494181961236480000000, 46479840872747592940907397120000000,
      -342533354484423799039485542400000000, 134335616904344342455595827200000000]
    let coeff0at12 : List ℤ := [-184600167820398209408591462400000000, -120636930884381899741860986880000000,
      -322263539536159923120919019520000000, 797609140554323332780838092800000000]
    let coeff0at16 : List ℤ := [287253865541524101129295626240000000, 264020389732481253411190210560000000,
      53821434376750877670113280000000000, 379094226135556576053527838720000000]
    let coeff0at20 : List ℤ := [172102301341800704413280501760000000, -29048221571956919447448453120000000,
      -143023446919058550760648212480000000, 435707025994880717249744732160000000]
    let coeff0at24 : List ℤ := [94164365445844775051722752000000000, -363320250375160005761433600000000000,
      -166545021176161299018547200000000000, -62484202383750219379507200000000]
    let coeff0at28 : List ℤ := [392063574639626376519352320000000000, 1151199699606636854315581440000000000,
      -1543358533892329098669386524262400000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 3, 7, 15, 16, 17, 18, 19, 20, 28, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = -5191796980804047339871019288494080000000 := by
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
    let prefixValues0 : List ℤ := [0, 0, 1488739254618005226903306240000000000, 510075121500001790853120000000000,
      1081767317677203798041296896000000000, 681954228391641394313712107520000000,
      693313508816812148481400504320000000, 601123530687752110520401920000000,
      786463478054285279759978987520000000, 790080859447427773941940224000000000,
      836560700320175366882847621120000000, 494027345835751567843362078720000000,
      628362962740095910298957905920000000, 443762794919697700890366443520000000,
      323125864035315801148505456640000000, 862324499155878027586437120000000,
      798471465053479210808424529920000000, 1085725330595003311937720156160000000,
      1349745720327484565348910366720000000, 1403567154704235443019023646720000000,
      1782661380839792019072551485440000000, 1954763682181592723485831987200000000,
      1925715460609635804038383534080000000, 1782692013690577253277735321600000000,
      2218399039685457970527480053760000000, 2312563405131302745579202805760000000,
      1949243154756142739817769205760000000, 1782698133579981440799222005760000000,
      1782635649377597690579842498560000000, 2174699224017224067099194818560000000,
      3325898923623860921414776258560000000, 1782540389731531822745389734297600000]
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
        [0, 523337074659001837415301120000000000, 93415667826631827978631249920000000,
        747557171755776374642992742400000000, 2282757360266473378418758621593600000000,
        822120563179841977432044082298880000000, 755626355414361347262826382622720000000,
        154036945186261011891864207360000000000, 1084967675199962920665196674416640000000,
        -229884883244130753862088785920000000, -851049677952463233000995920281600000] := by rfl
    have hZeroFast0 : sumPrefix 11 (groupError prefix0 G0) +
        max 0 (-5191796980804047339871019288494080000000 + sumPrefix 11 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 11).map (groupError prefix0 G0)).sum +
        max 0 (-5191796980804047339871019288494080000000 + ((List.range 11).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 11 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (-5191796980804047339871019288494080000000 + sumPrefix 11 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [10991407854519311317661122560000000000, 45443056279091068639641600000000000,
      -544497463790320093526753280000000000, -1157978723558049520161914880000000000]
    let coeff1at4 : List ℤ := [-766006495300787931842063892480000000, -554865392730432965425967923200000000,
      -672271526984825623305152102400000000, -348061292457165151602632294400000000]
    let coeff1at8 : List ℤ := [-473826468181445938557506027520000000, -383614070861964059851232378880000000,
      -469460252603904000914777702400000000, -252233244718009773124799692800000000]
    let coeff1at12 : List ℤ := [-342059095237237923079677542400000000, -292778335790376847557714247680000000,
      -362054299398165719390323998720000000, 197867150782074313530723532800000000]
    let coeff1at16 : List ℤ := [3739470376460928392877834240000000, 15832645204641463927371202560000000,
      -41479415237697407507496960000000000, 168587691263909193019262238720000000]
    let coeff1at20 : List ℤ := [77174372034445572078053621760000000, -191326461533340153942449848320000000,
      -234086793339563651625155297280000000, -297509645627182463104938147840000000]
    let coeff1at24 : List ℤ := [-300731208368244153498206208000000000, -862518473702615341879787520000000000,
      -391438765036560357009653760000000000, -739722933116931801682752307200000000]
    let coeff1at28 : List ℤ := [353167341132111088441098240000000000, 1151199699606636854315581440000000000,
      -1543358533892329098669386524262400000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 15, 23, 24, 25, 26, 27, 28, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 10937608878090713627320546932817920000000 := by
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
    let prefixValues1 : List ℤ := [0, 10991407854519311317661122560000000000, 11036850910798402386300764160000000000,
      10492353447008082292774010880000000000, 9334374723450032772612096000000000000,
      8568368228149244840770032107520000000, 8013502835418811875344064184320000000,
      7341231308433986252038912081920000000, 6993170015976821100436279787520000000,
      6519343547795375161878773760000000000, 6135729476933411102027541381120000000,
      5666269224329507101112763678720000000, 5414035979611497327987963985920000000,
      5071976884374259404908286443520000000, 4779198548583882557350572195840000000,
      4417144249185716837960248197120000000, 4615011399967791151490971729920000000,
      4618750870344252079883849564160000000, 4634583515548893543811220766720000000,
      4593104100311196136303723806720000000, 4761691791575105329322986045440000000,
      4838866163609550901401039667200000000, 4647539702076210747458589818880000000,
      4413452908736647095833434521600000000, 4115943263109464632728496373760000000,
      3815212054741220479230290165760000000, 2952693581038605137350502645760000000,
      2561254816002044780340848885760000000, 1821531882885112978658096578560000000,
      2174699224017224067099194818560000000, 3325898923623860921414776258560000000,
      1782540389731531822745389734297600000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 8).map (groupError prefix1 G1) = List.replicate 8 0 := by rfl
    have hSupport1 : (List.range 8).map (groupSupport prefix1 G1) =
        [4531989999664545475747214650245120000000, -4806125264688804249111405527040000000,
        -1528009539941209130506962327306240000000, -1544555486179301972366787084288000000000,
        -5785773921597143713329614684160000000000, -2625771235865246874820757422080000000000,
        -6608684684466668716233709112524800000000, -348349999834094046924122946640281600000] := by rfl
    have hZeroFast1 : sumPrefix 8 (groupError prefix1 G1) +
        max 0 (10937608878090713627320546932817920000000 + sumPrefix 8 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 8).map (groupError prefix1 G1)).sum +
        max 0 (10937608878090713627320546932817920000000 + ((List.range 8).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 8 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (10937608878090713627320546932817920000000 + sumPrefix 8 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 11 8 G0 G1 row0 row1
      (-5191796980804047339871019288494080000000) (10937608878090713627320546932817920000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_twelfth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_twelfth_trial_compressed_score
