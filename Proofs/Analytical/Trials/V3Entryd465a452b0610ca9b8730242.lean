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
theorem long_analytical_table_b_thirteenth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower17 : 1302 / 60000 ≤ Y 17) (hLower19 : 2862 / 60000 ≤ Y 19) (hLower23 : 5136 / 60000 ≤ Y 23) (hLower25 : 6708 / 60000 ≤ Y 25) (hLower27 : 8934 / 60000 ≤ Y 27) (hUpper3 : Y 3 ≤ 1026 / 60000) (hUpper15 : Y 15 ≤ 1332 / 60000) (hUpper16 : Y 16 ≤ 8676 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(1, 26205379200), (3, 15685750080), (16, 7033074048), (17, 15936560640), (20, 10190980800),
      (21, 401260860)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [1, 3, 16, 17, 20, 21] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(1, 2, 26205379200), (3, 4, 15685750080), (17, 20, 7033074048), (19, 24, 15936560640),
      (25, 48, 10190980800), (27, 64, 401260860)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153140468480
    let kappa : ℤ := 395757808782336000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-4612561873920, 2306280936960, 0), (11950898319360, -2725567004160, -52410758400),
      (-17611260226560, 7128693411840, -52410758400), (147621214540800, -46538908416000, -115153758720)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(48460751539200, -16340452128000, -115153758720), (150871165885440, -50799978028800, -115153758720),
      (-57141910425600, 6841696942080, -115153758720), (1001917683486720, -290636278732800, -115153758720)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(629701251379200, -176457740659200, -115153758720), (846510894028800, -238736943244800, -115153758720),
      (254740363637760, -58127255746560, -115153758720), (1538900670827520, -440106364938240, -115153758720)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(686062985287680, -180609687498240, -115153758720), (1044947227484160, -284408358474240, -115153758720),
      (-110470670069760, 66431149424640, -115153758720), (2501992049356800, -730742643671040, -115153758720)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1882098355737600, -539753089075200, -115153758720),
      (2268421342387200, -832426295500800, -255815239680), (1199960192471040, -562002538825728, -255815239680),
      (3177824731361280, -1925570165815296, -638292695040)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(1488819925232640, -1680065857806336, -638292695040),
      (2224541325726720, -2167182392094720, -638292695040),
      (-67059202129920, -1960770582650880, -638292695040),
      (2339278612070400, -1248900516864000, -638292695040)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(2125149355929600, -1329824111616000, -638292695040),
      (2653257178091520, -1591201049518080, -1127459773440),
      (1471248517939200, -2033212513812480, -1127459773440),
      (2435432669429760, -1184565705523200, -1153140468480)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(3542447519170560, -124910900674560, -1153140468480), (3837651479101440, 0, -1153140468480),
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
    let l (q : ℕ) : ℤ := if q ≤ 16 then 0 else if q ≤ 18 then 1302 else if q ≤ 22 then 2862 else if q ≤ 24 then 5136 else if q ≤ 26 then 6708 else 8934
    let r (q : ℕ) : ℤ := if q ≤ 3 then 1026 else if q ≤ 15 then 1332 else if q ≤ 16 then 8676 else 20000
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
        · by_cases hl1 : q ≤ 18
          · have hb := hLower17.trans (hOrder 17 q (by omega) hq)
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
        · by_cases hr1 : q ≤ 15
          · have hb := (hOrder q 15 (by omega) (by omega)).trans hUpper15
            simpa [r, ite_eq_right hr0, ite_eq_left hr1] using hb
          · by_cases hr2 : q ≤ 16
            · have hb := (hOrder q 16 (by omega) (by omega)).trans hUpper16
              simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_left hr2] using hb
            · simp only [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2]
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
    let profile22 : Profile := (100000, 0, [0, 9148416], [0], [1])
    have hPiece22at0 : profilePiece profile22 0 = 0 := by
      norm_num [profilePiece, profile22, pieceResidual, abs, max_def, min_def]
    have hProf22 : profileError profile22 = 0 := by
      change profilePiece profile22 0 + (0) = 0
      simp only [hPiece22at0, add_zero]
    let profile35 : Profile := (381600, -93388800, [0, 1363968], [0], [4])
    have hPiece35at0 : profilePiece profile35 0 = 0 := by
      norm_num [profilePiece, profile35, pieceResidual, abs, max_def, min_def]
    have hProf35 : profileError profile35 = 0 := by
      change profilePiece profile35 0 + (0) = 0
      simp only [hPiece35at0, add_zero]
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
    let profiles : List Profile := [profile0, profile7, profile20, profile21, profile22, profile35, profile36]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (-100000, 1536000000000, 5259264, 20480000),
      (-36900, 566521651200, 1333248, 20480000), (400000, 0, 0, 1118208), (100000, 0, 0, 9148416),
      (381600, -93388800, 0, 1363968), (-62600, 961536000000, 2930688, 20480000)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf7, hProf20, hProf21, hProf22, hProf35, hProf36]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([0, 3, 3, 3, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 0, 0, 2, 2, 6, 6, 6, 6, 1, 1, 1, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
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
      (3, 147621214540800, -46538908416000, -115153758720, 400000, 0, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 48460751539200, -16340452128000, -115153758720, 381600, -93388800, 768768),
      (5, 150871165885440, -50799978028800, -115153758720, 381600, -93388800, 549120),
      (6, -57141910425600, 6841696942080, -115153758720, 381600, -93388800, 411840),
      (7, 1001917683486720, -290636278732800, -115153758720, 381600, -93388800, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 629701251379200, -176457740659200, -115153758720, 381600, -93388800, 256256),
      (9, 846510894028800, -238736943244800, -115153758720, 381600, -93388800, 209664),
      (10, 254740363637760, -58127255746560, -115153758720, 381600, -93388800, 174720),
      (11, 1538900670827520, -440106364938240, -115153758720, 381600, -93388800, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 686062985287680, -180609687498240, -115153758720, 381600, -93388800, 126720),
      (13, 1044947227484160, -284408358474240, -115153758720, 381600, -93388800, 109824),
      (14, -110470670069760, 66431149424640, -115153758720, 381600, -93388800, 96096),
      (15, 2501992049356800, -730742643671040, -115153758720, 100000, 0, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1882098355737600, -539753089075200, -115153758720, 0, 0, 128128),
      (17, 2268421342387200, -832426295500800, -255815239680, 0, 0, 104832),
      (18, 1199960192471040, -562002538825728, -255815239680, -36900, 566521651200, 87360),
      (19, 3177824731361280, -1925570165815296, -638292695040, -36900, 566521651200, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 1488819925232640, -1680065857806336, -638292695040, -62600, 961536000000, 63360),
      (21, 2224541325726720, -2167182392094720, -638292695040, -62600, 961536000000, 54912),
      (22, -67059202129920, -1960770582650880, -638292695040, -62600, 961536000000, 48048),
      (23, 2339278612070400, -1248900516864000, -638292695040, -62600, 961536000000, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 2125149355929600, -1329824111616000, -638292695040, -100000, 1536000000000, 96096),
      (25, 2653257178091520, -1591201049518080, -1127459773440, -100000, 1536000000000, 68640),
      (26, 1471248517939200, -2033212513812480, -1127459773440, -100000, 1536000000000, 51480),
      (27, 2435432669429760, -1184565705523200, -1153140468480, 0, 0, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 3542447519170560, -124910900674560, -1153140468480, 0, 0, 60060),
      (29, 3837651479101440, 0, -1153140468480, 0, 0, 90090),
      (30, 9446526717788160, 0, -1153140468480, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -532136514112179328329449472000 := by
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
      1322398089995504642886205440000000000]
    let coeff0at4 : List ℤ := [-519188927146467778406878543872000000, -67944033632809254421769748480000000,
      -735226499527026009921929871360000000, 1235254466092195991249454366720000000]
    let coeff0at8 : List ℤ := [383816191130776893242134757376000000, 363980799498981086186327506944000000,
      -40084588529057371222054010880000000, 365972792785184524889374064640000000]
    let coeff0at12 : List ℤ := [50398189053428302051666821120000000, 88841443654204857950461231104000000,
      -100342161780413041186160246784000000, 939309458543094347260231680000000000]
    let coeff0at16 : List ℤ := [486984321617052327066206208000000000, 245158215958722348343885824000000000,
      42512664141309792970069770240000000, -91457510823396969361346396160000000]
    let coeff0at20 : List ℤ := [-212915927640203090734476165120000000, -179023635019975650766963605504000000,
      -291237030410500000299211554816000000, 25550592306156489707096113152000000]
    let coeff0at24 : List ℤ := [-25573340397130645342519296000000000, 105758306129859498297262080000000000,
      -105774442765647692798361600000000000, 35357730470829985250672640000000000]
    let coeff0at28 : List ℤ := [438980252829077930130800640000000000, 1151199699606636854315581440000000000,
      -1625649830573133367590800641228800000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 3, 7, 8, 9, 11, 12, 15, 16, 25, 27, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = -4472032128831316864467275618451456000000 := by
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
      1322908165117004644677058560000000000, 803719237970536866270180016128000000,
      735775204337727611848410267648000000, 548704810701601926480396288000000,
      1235803170902897593175934763008000000, 1619619362033674486418069520384000000,
      1983600161532655572604397027328000000, 1943515573003598201382343016448000000,
      2309488365788782726271717081088000000, 2359886554842211028323383902208000000,
      2448727998496415886273845133312000000, 2348385836716002845087684886528000000,
      3287695295259097192347916566528000000, 3774679616876149519414122774528000000,
      4019837832834871867758008598528000000, 4062350496976181660728078368768000000,
      3970892986152784691366731972608000000, 3757977058512581600632255807488000000,
      3578953423492605949865292201984000000, 3287716393082105949566080647168000000,
      3313266985388262439273176760320000000, 3287693644991131793930657464320000000,
      3393451951120991292227919544320000000, 3287677508355343599429557944320000000,
      3323035238826173584680230584320000000, 3762015491655251514811031224320000000,
      4913215191261888369126612664320000000, 3287565360688755001535812023091200000]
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
        [0, 523337074659001837415301120000000000, 39634061120841739153585471488000000,
        1645358948834805060344273216471040000000, 511243166586194821798523496824832000000,
        431429753011938388332412296757248000000, 487475759989865787152646254100480000000,
        51811431275057198262869116846080000000, 1251160198779401670550628597760000000000,
        -8475776270286271042748940288000000, -108244552867208713375580160000000000,
        -1001927253302533582726060258099200000] := by rfl
    have hZeroFast0 : sumPrefix 12 (groupError prefix0 G0) +
        max 0 (-4472032128831316864467275618451456000000 + sumPrefix 12 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 12).map (groupError prefix0 G0)).sum +
        max 0 (-4472032128831316864467275618451456000000 + ((List.range 12).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 12 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (-4472032128831316864467275618451456000000 + sumPrefix 12 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [10991407854519311317661122560000000000, 45443056279091068639641600000000000,
      -544497463790320093526753280000000000, -895580280751654659497656320000000000]
    let coeff1at4 : List ℤ := [-865305715315465626605555023872000000, -616936075623883812983254548480000000,
      -693636502978350539225809551360000000, 166480326736307465164129566720000000]
    let coeff1at8 : List ℤ := [-31478903018939791179591450624000000, -12146940122274228873310765056000000,
      -103681066242796192608949370880000000, 21218598720766045130997104640000000]
    let coeff1at12 : List ℤ := [-53545797836228867625194618880000000, -34101857927211869994794090496000000,
      -78355950913663334363833565184000000, 267508570947964416578027520000000000]
    let coeff1at16 : List ℤ := [169405720208445450743709696000000000, -82711673670132496758472704000000000,
      -111207744109729308663884021760000000, -468552937927307794653024092160000000]
    let coeff1at20 : List ℤ := [-454642639419276641084500869120000000, -413229619543958849197078216704000000,
      -453472351735122522762815471616000000, -904462335283725563409463246848000000]
    let coeff1at24 : List ℤ := [-465695084291462156922126336000000000, -162929283440192431104983040000000000,
      -298894708989570448757882880000000000, -577215202481209202505154560000000000]
    let coeff1at28 : List ℤ := [422831499655842183197491200000000000, 1151199699606636854315581440000000000,
      -1625649830573133367590800641228800000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 12068830213467465447331361187692544000000 := by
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
      10492353447008082292774010880000000000, 9596773166256427633276354560000000000,
      8731467450940962006670799536128000000, 8114531375317078193687544987648000000,
      7420894872338727654461735436288000000, 7587375199075035119625865003008000000,
      7555896296056095328446273552384000000, 7543749355933821099572962787328000000,
      7440068289691024906964013416448000000, 7461286888411790952095010521088000000,
      7407741090575562084469815902208000000, 7373639232648350214475021811712000000,
      7295283281734686880111188246528000000, 7562791852682651296689215766528000000,
      7732197572891096747432925462528000000, 7649485899220964250674452758528000000,
      7538278155111234942010568736768000000, 7069725217183927147357544644608000000,
      6615082577764650506273043775488000000, 6201852958220691657075965558784000000,
      5748380606485569134313150087168000000, 4843918271201843570903686840320000000,
      4378223186910381413981560504320000000, 4215293903470188982876577464320000000,
      3916399194480618534118694584320000000, 3339183991999409331613540024320000000,
      3762015491655251514811031224320000000, 4913215191261888369126612664320000000,
      3287565360688755001535812023091200000]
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
        [7484960647059788738994079140937728000000, 323669171337562018449974812999680000000,
        -1340998508347954908296954951761920000000, -1301187234017969746783841487421440000000,
        -1182663171134810226402037856206848000000, -1297837870665920660147177879764992000000,
        -4645318554017214493671003235811328000000, -2391809952920949637952040861696000000000,
        -1092929633316810827852226232320000000000, -2004985707902038570267878359040000000000,
        -5156840618967123015181050839040000000000, -461160852129385784914421962978099200000] := by rfl
    have hZeroFast1 : sumPrefix 12 (groupError prefix1 G1) +
        max 0 (12068830213467465447331361187692544000000 + sumPrefix 12 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 12).map (groupError prefix1 G1)).sum +
        max 0 (12068830213467465447331361187692544000000 + ((List.range 12).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 12 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (12068830213467465447331361187692544000000 + sumPrefix 12 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 12 12 G0 G1 row0 row1
      (-4472032128831316864467275618451456000000) (12068830213467465447331361187692544000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_thirteenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_thirteenth_trial_compressed_score
