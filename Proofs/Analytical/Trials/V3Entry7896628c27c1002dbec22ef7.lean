import V3BatchCore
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
theorem long_analytical_table_b_tenth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower17 : 1302 / 60000 ≤ Y 17) (hLower23 : 2580 / 60000 ≤ Y 23) (hLower27 : 8934 / 60000 ≤ Y 27) (hUpper3 : Y 3 ≤ 1026 / 60000) (hUpper5 : Y 5 ≤ 2940 / 60000) (hUpper7 : Y 7 ≤ 3960 / 60000) (hUpper9 : Y 9 ≤ 4050 / 60000) (hUpper13 : Y 13 ≤ 5874 / 60000) (hUpper25 : Y 25 ≤ 6708 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(1, 26205379200), (3, 18926107200), (7, 16085028960), (15, 12079987920), (19, 893332440),
      (20, 1861860000), (21, 9142693560)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [1, 3, 7, 15, 19, 20, 21] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(1, 2, 26205379200), (3, 4, 18926107200), (7, 8, 16085028960), (15, 16, 12079987920),
      (23, 32, 893332440), (25, 48, 1861860000), (27, 64, 9142693560)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153163531520
    let kappa : ℤ := 315274909517568000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-4612654126080, 2306327063040, 0), (11951175075840, -2725613130240, -52410758400),
      (-17611536983040, 7128877916160, -52410758400), (146069071948800, -47058288076800, -128115187200)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(46129078195200, -17442404179200, -128115187200), (147608483742720, -52654338696960, -128115187200),
      (-61497319403520, 2798284769280, -128115187200), (940749519790080, -313779024599040, -256795418880)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(553228592716800, -210610383984000, -256795418880), (753045848755200, -283051104336000, -256795418880),
      (142567087703040, -132551962583040, -256795418880), (1406357010938880, -509255032366080, -256795418880)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(531406528773120, -300282931428480, -256795418880), (866502536739840, -430968736598400, -256795418880),
      (-314433553674240, -173227415961600, -256795418880), (2212671932190720, -739279843061760, -450075225600)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1520423301196800, -610104874579200, -450075225600),
      (2012050283443200, -794112532012800, -450075225600), (892284478525440, -613811093575680, -450075225600),
      (3530255289200640, -1324294886154240, -450075225600)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(1899944536089600, -1074833179580160, -450075225600),
      (2698926010260480, -1399783640935680, -450075225600),
      (475042534686720, -1125750525419520, -450075225600), (2492583251558400, -585339955200000, -478661863680)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(2355078639513600, -602491938048000, -478661863680),
      (3781163820994560, -1151269594675200, -568031143680),
      (2975082712842240, -1182833578967040, -568031143680),
      (2435481378570240, -1516603369881600, -1153163531520)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(3542518368829440, -2846083934453760, -1153163531520), (3837728232898560, 0, -1153163531520),
      (9446715650211840, 0, -1153163531520)]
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
    let l (q : ℕ) : ℤ := if q ≤ 16 then 0 else if q ≤ 22 then 1302 else if q ≤ 26 then 2580 else 8934
    let r (q : ℕ) : ℤ := if q ≤ 3 then 1026 else if q ≤ 5 then 2940 else if q ≤ 7 then 3960 else if q ≤ 9 then 4050 else if q ≤ 13 then 5874 else if q ≤ 25 then 6708 else 20000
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
          · by_cases hl2 : q ≤ 26
            · have hb := hLower23.trans (hOrder 23 q (by omega) hq)
              simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_left hl2] using hb
            · have hb := hLower27.trans (hOrder 27 q (by omega) hq)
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
                · by_cases hr5 : q ≤ 25
                  · have hb := (hOrder q 25 (by omega) (by omega)).trans hUpper25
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
    let profile21 : Profile := (400000, 0, [0, 1118208], [0], [4])
    have hPiece21at0 : profilePiece profile21 0 = 0 := by
      norm_num [profilePiece, profile21, pieceResidual, abs, max_def, min_def]
    have hProf21 : profileError profile21 = 0 := by
      change profilePiece profile21 0 + (0) = 0
      simp only [hPiece21at0, add_zero]
    let profile25 : Profile := (139800, -285081600, [0, 6406526, 6868992], [0, 3], [2, 2])
    have hPiece25at0 : profilePiece profile25 0 = 0 := by
      norm_num [profilePiece, profile25, pieceResidual, abs, max_def, min_def]
    have hPiece25at1 : profilePiece profile25 1 = 0 := by
      norm_num [profilePiece, profile25, pieceResidual, abs, max_def, min_def]
    have hProf25 : profileError profile25 = 0 := by
      change profilePiece profile25 0 + (profilePiece profile25 1 + (0)) = 0
      simp only [hPiece25at0, hPiece25at1, add_zero]
    let profile26 : Profile := (80000, 410480640000, [1333248, 3840000, 6252885, 6868992], [0, 0, 3], [4, 2, 2])
    have hPiece26at0 : profilePiece profile26 0 = 0 := by
      norm_num [profilePiece, profile26, pieceResidual, abs, max_def, min_def]
    have hPiece26at1 : profilePiece profile26 1 = 0 := by
      norm_num [profilePiece, profile26, pieceResidual, abs, max_def, min_def]
    have hPiece26at2 : profilePiece profile26 2 = 0 := by
      norm_num [profilePiece, profile26, pieceResidual, abs, max_def, min_def]
    have hProf26 : profileError profile26 = 0 := by
      change profilePiece profile26 0 + (profilePiece profile26 1 + (profilePiece profile26 2 + (0))) = 0
      simp only [hPiece26at0, hPiece26at1, hPiece26at2, add_zero]
    let profile27 : Profile := (63400, 524505907200, [2641920, 3840600, 6190294, 6868992], [0, 0, 3], [3, 2, 2])
    have hPiece27at0 : profilePiece profile27 0 = 0 := by
      norm_num [profilePiece, profile27, pieceResidual, abs, max_def, min_def]
    have hPiece27at1 : profilePiece profile27 1 = 0 := by
      norm_num [profilePiece, profile27, pieceResidual, abs, max_def, min_def]
    have hPiece27at2 : profilePiece profile27 2 = 0 := by
      norm_num [profilePiece, profile27, pieceResidual, abs, max_def, min_def]
    have hProf27 : profileError profile27 = 0 := by
      change profilePiece profile27 0 + (profilePiece profile27 1 + (profilePiece profile27 2 + (0))) = 0
      simp only [hPiece27at0, hPiece27at1, hPiece27at2, add_zero]
    let profile28 : Profile := (-161800, 2485248000000, [9148416, 10240000, 15360000, 20480000], [3, 0, 0], [1, 1, 0])
    have hPiece28at0 : profilePiece profile28 0 = 0 := by
      norm_num [profilePiece, profile28, pieceResidual, abs, max_def, min_def]
    have hPiece28at1 : profilePiece profile28 1 = 0 := by
      norm_num [profilePiece, profile28, pieceResidual, abs, max_def, min_def]
    have hPiece28at2 : profilePiece profile28 2 = 0 := by
      norm_num [profilePiece, profile28, pieceResidual, abs, max_def, min_def]
    have hProf28 : profileError profile28 = 0 := by
      change profilePiece profile28 0 + (profilePiece profile28 1 + (profilePiece profile28 2 + (0))) = 0
      simp only [hPiece28at0, hPiece28at1, hPiece28at2, add_zero]
    let profiles : List Profile := [profile0, profile2, profile4, profile8, profile14, profile21, profile25, profile26, profile27, profile28]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (263800, -73728000, 0, 3010560), (200000, 0, 0, 4147200), (163800, 0, 0, 6014976),
      (-60400, 927571968000, 2641920, 20480000), (400000, 0, 0, 1118208), (139800, -285081600, 0, 6868992),
      (80000, 410480640000, 1333248, 6868992), (63400, 524505907200, 2641920, 6868992),
      (-161800, 2485248000000, 9148416, 20480000)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf2, hProf4, hProf8, hProf14, hProf21, hProf25, hProf26, hProf27, hProf28]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([0, 5, 5, 5, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 4, 4, 4, 9, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -4612654126080, 2306327063040, 0, 0, 0, 11531520),
      (1, 11951175075840, -2725613130240, -52410758400, 400000, 0, 3843840),
      (2, -17611536983040, 7128877916160, -52410758400, 400000, 0, 1921920),
      (3, 146069071948800, -47058288076800, -128115187200, 400000, 0, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 46129078195200, -17442404179200, -128115187200, 263800, -73728000, 768768),
      (5, 147608483742720, -52654338696960, -128115187200, 263800, -73728000, 549120),
      (6, -61497319403520, 2798284769280, -128115187200, 200000, 0, 411840),
      (7, 940749519790080, -313779024599040, -256795418880, 200000, 0, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 553228592716800, -210610383984000, -256795418880, 200000, 0, 256256),
      (9, 753045848755200, -283051104336000, -256795418880, 200000, 0, 209664),
      (10, 142567087703040, -132551962583040, -256795418880, 163800, 0, 174720),
      (11, 1406357010938880, -509255032366080, -256795418880, 163800, 0, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 531406528773120, -300282931428480, -256795418880, 163800, 0, 126720),
      (13, 866502536739840, -430968736598400, -256795418880, 163800, 0, 109824),
      (14, -314433553674240, -173227415961600, -256795418880, 139800, -285081600, 96096),
      (15, 2212671932190720, -739279843061760, -450075225600, 139800, -285081600, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1520423301196800, -610104874579200, -450075225600, 139800, -285081600, 128128),
      (17, 2012050283443200, -794112532012800, -450075225600, 139800, -285081600, 104832),
      (18, 892284478525440, -613811093575680, -450075225600, 80000, 410480640000, 87360),
      (19, 3530255289200640, -1324294886154240, -450075225600, 80000, 410480640000, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 1899944536089600, -1074833179580160, -450075225600, 80000, 410480640000, 63360),
      (21, 2698926010260480, -1399783640935680, -450075225600, 80000, 410480640000, 54912),
      (22, 475042534686720, -1125750525419520, -450075225600, 80000, 410480640000, 48048),
      (23, 2492583251558400, -585339955200000, -478661863680, 80000, 410480640000, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 2355078639513600, -602491938048000, -478661863680, 63400, 524505907200, 96096),
      (25, 3781163820994560, -1151269594675200, -568031143680, -60400, 927571968000, 68640),
      (26, 2975082712842240, -1182833578967040, -568031143680, -60400, 927571968000, 51480),
      (27, 2435481378570240, -1516603369881600, -1153163531520, -60400, 927571968000, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 3542518368829440, -2846083934453760, -1153163531520, -161800, 2485248000000, 60060),
      (29, 3837728232898560, 0, -1153163531520, 0, 0, 90090),
      (30, 9446715650211840, 0, -1153163531520, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -476802033579572556409602048000 := by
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
    let coeff0at0 : List ℤ := [0, 1488840010197560782812610560000000000, -1488216585049060780623790080000000000,
      1042174153246103659031298048000000000]
    let coeff0at4 : List ℤ := [-418802203692106803730930728960000000, -3166691318932392070506086400000000,
      -620288359997716463521628160000000000, 767010245664965655904911360000000000]
    let coeff0at8 : List ℤ := [-16168331814263019729321984000000000, 28365516384771173970345984000000000,
      -326193512647159825693000335360000000, 154287355297335880947156910080000000]
    let coeff0at12 : List ℤ := [-177352567518345057166279311360000000, -116097132297490712374240346112000000,
      -313784977352814618353030135808000000, 438288278901903915355629158400000000]
    let coeff0at16 : List ℤ := [-24001921393805960812985057280000000, 3472771288371879961354567680000000,
      -175026076998870219651809280000000000, 109994948176493811565854720000000000]
    let coeff0at20 : List ℤ := [-95391750622045347596206080000000000, -61776708013410851816158003200000000,
      -195819035616357909734935756800000000, 873985949933638068529319116800000000]
    let coeff0at24 : List ℤ := [317958049276841233004516868096000000, 317702694837223234488930140160000000,
      104859485106760707443125125120000000, -104810032880355326317119406080000000]
    let coeff0at28 : List ℤ := [-30194794171573022679367680000000, 1151222723830871229396418560000000000,
      -1150967683719745621000983045734400000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 7, 23, 24, 25, 26, 29, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = -10210710585039747469805496255381504000000 := by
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
    let prefixValues0 : List ℤ := [0, 0, 1488840010197560782812610560000000000, 623425148500002188820480000000000,
      1042797578394603661220118528000000000, 623995374702496857489187799040000000,
      620828683383564465418681712640000000, 540323385848001897053552640000000,
      767550569050813657801964912640000000, 751382237236550638072642928640000000,
      779747753621321812042988912640000000, 453554240974161986349988577280000000,
      607841596271497867297145487360000000, 430489028753152810130866176000000000,
      314391896455662097756625829888000000, 606919102847479403595694080000000,
      438895198004751394759224852480000000, 414893276610945433946239795200000000,
      418366047899317313907594362880000000, 243339970900447094255785082880000000,
      353334919076940905821639802880000000, 257943168454895558225433722880000000,
      196166460441484706409275719680000000, 347424825126796674339962880000000,
      874333374758764865203659079680000000, 1192291424035606098208175947776000000,
      1509994118872829332697106087936000000, 1614853603979590040140231213056000000,
      1510043571099234713823111806976000000, 1510013376305063140800432439296000000,
      2661236100135934370196850999296000000, 1510268416416188749195867953561600000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 8).map (groupError prefix0 G0) = List.replicate 8 0 := by rfl
    have hSupport0 : (List.range 8).map (groupSupport prefix0 G0) =
        [0, 554371793880049946376945008640000000, -251153926059009199973093867520000000,
        5862697752154844163694672635494400000000, 2132862594549050990994299151187968000000,
        2131149676968093456951743380193280000000, 385148644676162066527027200000000000,
        5100802222512167908710285312000000000] := by rfl
    have hZeroFast0 : sumPrefix 8 (groupError prefix0 G0) +
        max 0 (-10210710585039747469805496255381504000000 + sumPrefix 8 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 8).map (groupError prefix0 G0)).sum +
        max 0 (-10210710585039747469805496255381504000000 + ((List.range 8).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 8 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (-10210710585039747469805496255381504000000 + sumPrefix 8 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [10991627684874705257826877440000000000, 45519386263602853419417600000000000,
      -544460443747831877908561920000000000, -1200557115518413306016563200000000000]
    let coeff1at4 : List ℤ := [-788260090484932343306869800960000000, -572198687839592398576838246400000000,
      -603277864665664455746519040000000000, -386868094733431212374753280000000000]
    let coeff1at8 : List ℤ := [-511842020703144670232838144000000000, -417578754427277474116141056000000000,
      -471217354321012242370642575360000000, -244633956102590449420515409920000000]
    let coeff1at12 : List ℤ := [-350170568146876722608194191360000000, -302395170934700024467776602112000000,
      -371116734039554213581902839808000000, -241361196945103334315497881600000000]
    let coeff1at16 : List ℤ := [-382973934158778115275651809280000000, -309306377605870340157021880320000000,
      -342917297011185916103884800000000000, -149349299346377300005355520000000000]
    let coeff1at20 : List ℤ := [-250038003924401278754488320000000000, -213050411113697982258610176000000000,
      -288964301992132243498205184000000000, 438103573379091083618471116800000000]
    let coeff1at24 : List ℤ := [118555887637790027861087748096000000, 123301206456948381678997340160000000,
      -7489388469854405623944314880000000, -889089174241267170798553006080000000]
    let coeff1at28 : List ℤ := [-367978121833384986085089607680000000, 1151222723830871229396418560000000000,
      -1150967683719745621000983045734400000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 3956909276938424234634785373290496000000 := by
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
    let prefixValues1 : List ℤ := [0, 10991627684874705257826877440000000000, 11037147071138308111246295040000000000,
      10492686627390476233337733120000000000, 9292129511872062927321169920000000000,
      8503869421387130584014300119040000000, 7931670733547538185437461872640000000,
      7328392868881873729690942832640000000, 6941524774148442517316189552640000000,
      6429682753445297847083351408640000000, 6012103999018020372967210352640000000,
      5540886644697008130596567777280000000, 5296252688594417681176052367360000000,
      4946082120447540958567858176000000000, 4643686949512840934100081573888000000,
      4272570215473286720518178734080000000, 4031209018528183386202680852480000000,
      3648235084369405270927029043200000000, 3338928706763534930770007162880000000,
      2996011409752349014666122362880000000, 2846662110405971714660766842880000000,
      2596624106481570435906278522880000000, 2383573695367872453647668346880000000,
      2094609393375740210149463162880000000, 2532712966754831293767934279680000000,
      2651268854392621321629022027776000000, 2774570060849569703308019367936000000,
      2767080672379715297684075053056000000, 1877991498138448126885522046976000000,
      1510013376305063140800432439296000000, 2661236100135934370196850999296000000,
      1510268416416188749195867953561600000]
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
        [3743089196563009807971131798323200000000, -402716903642843182884442488176640000000,
        -446478320708564062767258009600000000000, -194452787748983244606972887040000000000,
        -325549481109570464938343792640000000000, -277391635270034772900710449152000000000,
        -376231521193756181034663149568000000000, 2938798770226942988912704251494400000000,
        795272894274295506892176614227968000000, 776865675057426391377295693578240000000,
        -7943122682671480903914272556318720000000, -3287516540459461465684190555013120000000,
        5100802222512167908710285312000000000] := by rfl
    have hZeroFast1 : sumPrefix 13 (groupError prefix1 G1) +
        max 0 (3956909276938424234634785373290496000000 + sumPrefix 13 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 13).map (groupError prefix1 G1)).sum +
        max 0 (3956909276938424234634785373290496000000 + ((List.range 13).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 13 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (3956909276938424234634785373290496000000 + sumPrefix 13 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 8 13 G0 G1 row0 row1
      (-10210710585039747469805496255381504000000) (3956909276938424234634785373290496000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_tenth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_tenth_trial_compressed_score
