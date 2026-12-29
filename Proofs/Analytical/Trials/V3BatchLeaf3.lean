import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytical_table_b_second_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hY5 : Y 5 ≤ 49 / 1000) (hY7 : 66 / 1000 ≤ Y 7) :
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
    let pairs : List (ℕ × ℕ) := [(0, 45641756160), (1, 14460526080), (3, 19995655680), (7, 46433106720), (10, 14158609920),
      (13, 19046776320), (15, 8010082080), (19, 2393150760)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 7, 10, 13, 15, 19] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 45641756160), (1, 2, 14460526080), (3, 4, 19995655680), (7, 8, 46433106720),
      (10, 11, 14158609920), (13, 14, 19046776320), (15, 16, 8010082080), (23, 32, 2393150760)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153152000000
    let kappa : ℤ := 917563046400000000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-5160309073920, 2215020487680, -45641756160), (11153562900480, -2446388904960, -74562808320),
      (-19206346199040, 7703239864320, -74562808320), (142895828275200, -46342872576000, -154545431040)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(41370942412800, -17584414848000, -154545431040), (140946263377920, -52423904332800, -154545431040),
      (-70377696829440, 931562311680, -154545431040), (824438180966400, -356874528890880, -526010284800)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(407845646208000, -274701937910400, -526010284800), (575354812032000, -366192844617600, -526010284800),
      (-194004355184640, -341385114470400, -681754993920), (1008578381690880, -722564502266880, -681754993920)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(67342554639360, -640433549508480, -681754993920), (-4943562624000, -1059755893822080, -948409862400),
      (-1310358905856000, -1108529107845120, -948409862400),
      (1671353416212480, -734142195671040, -1076571175680)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(843787610265600, -760781041113600, -1076571175680),
      (1185049568102400, -982185832742400, -1076571175680),
      (-100101158277120, -782848838154240, -1076571175680),
      (2357411143127040, -1139875135027200, -1076571175680)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(531648552314880, -1286455148858880, -1076571175680),
      (1120117885286400, -551018484656640, -1076571175680),
      (-1329283513958400, -609321457704960, -1076571175680),
      (1845043200000000, -122529318912000, -1153152000000)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(1383782400000000, -168477813504000, -1153152000000),
      (2601510912000000, -265275975444480, -1153152000000),
      (1402232832000000, -382291475005440, -1153152000000), (2435457024000000, 0, -1153152000000)]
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
    let m (q : ℕ) : ℤ := if q ≤ 5 then 263800 else if 7 ≤ q ∧ q < 23 then -76000 else 0
    let b (q : ℕ) : ℤ := if q ≤ 5 then -73728000 else if 7 ≤ q ∧ q < 23 then 1167191040000 else 0
    let l (q : ℕ) : ℤ := if 7 ≤ q then 3960 else 0
    let r (q : ℕ) : ℤ := if q ≤ 5 then 2940 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · by_cases hq7 : 7 ≤ q
        · have hb := hY7.trans (hOrder 7 q hq7 hq)
          simp only [l, ite_eq_left hq7]
          linarith only [hb]
        · simpa [l, hq7] using (hBounds q hq).1
      · by_cases hq5 : q ≤ 5
        · have hb := (hOrder q 5 hq5 (by omega)).trans hY5
          simp only [r, ite_eq_left hq5]
          linarith only [hb]
        · simp only [r, ite_eq_right hq5]
          linarith only [(hBounds q hq).2.1, hHigh]
    have hSingleton (q : ℕ) (hq : q ≤ 7) : P (q + 1) = P q + 1 := by
      have hTable : (List.range 8).map (fun q => P (q + 1)) =
          (List.range 8).map (fun q => P q + 1) := by rfl
      have hRange : q < 8 := by omega
      simpa [List.getElem?_map, List.getElem?_range, hRange] using
        congrArg (fun values : List ℕ => (values[q]?).getD 0) hTable
    have hThird (k : ℕ) (hk : (k : ℝ) / (2 : ℝ) ^ d ≤ 1 / 3) : 3 * k ≤ 2 ^ d := by
      have hPower : 0 < (2 : ℝ) ^ d := by positivity
      have hScaled := (div_le_iff₀ hPower).mp hk
      have hScaledThird : (3 : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ d := by linarith
      exact_mod_cast hScaledThird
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
    have hShortLine (k : ℕ) (hlo : 0 ≤ (k : ℝ) / (2 : ℝ) ^ d)
        (hhi : (k : ℝ) / (2 : ℝ) ^ d ≤ 49 / 1000) :
        (263800 / 100000 : ℝ) * ((k : ℝ) / (2 : ℝ) ^ d) + (-73728000 : ℝ) / 6144000000000 ≤
          (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d) := by
      let X (i : ℕ) : ℤ := ([0, 2560000, 3010560] : List ℤ)[i]?.getD 0
      let kPart (i : ℕ) : ℕ := ([0, 4] : List ℕ)[i]?.getD 0
      let iPart (i : ℕ) : ℕ := ([3, 1] : List ℕ)[i]?.getD 0
      have hLeft : (X 0 : ℝ) / ((61440000 : ℤ) : ℝ) = 0 := by norm_num [X]
      have hRight : (X 2 : ℝ) / ((61440000 : ℤ) : ℝ) = 49 / 1000 := by norm_num [X]
      have hPiece0 : pieceResidual X kPart iPart (263800) (-73728000) 0 = 0 := by
        norm_num [pieceResidual, X, kPart, iPart, abs, max_def, min_def]
      have hPiece1 : pieceResidual X kPart iPart (263800) (-73728000) 1 = 0 := by
        norm_num [pieceResidual, X, kPart, iPart, abs, max_def, min_def]
      have hZero : ((List.range 2).map (pieceResidual X kPart iPart (263800) (-73728000))).sum = 0 := by
        change pieceResidual X kPart iPart (263800) (-73728000) 0 + (pieceResidual X kPart iPart (263800) (-73728000) 1 + (0)) = 0
        simp only [hPiece0, hPiece1, add_zero]
      have hnThird : 3 * k ≤ 2 ^ d := hThird k (by linarith only [hhi])
      have hProfile := long_dyadic_defect_of_signed_profile_interval_cover
        2 (by norm_num) X kPart iPart (263800) (-73728000) hZero d k hnThird
        (hLeft.symm ▸ hlo) (hRight.symm ▸ hhi)
      simpa only [Int.cast_ofNat, Int.cast_neg] using hProfile
    have hLongLine (k : ℕ) (hlo : 66 / 1000 ≤ (k : ℝ) / (2 : ℝ) ^ d)
        (hhi : (k : ℝ) / (2 : ℝ) ^ d ≤ 1 / 3) :
        (-76000 / 100000 : ℝ) * ((k : ℝ) / (2 : ℝ) ^ d) + (1167191040000 : ℝ) / 6144000000000 ≤
          (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d) := by
      let X (i : ℕ) : ℤ := ([4055040, 4320000, 15360000, 20480000] : List ℤ)[i]?.getD 0
      let kPart (i : ℕ) : ℕ := ([4, 0, 0] : List ℕ)[i]?.getD 0
      let iPart (i : ℕ) : ℕ := ([3, 2, 0] : List ℕ)[i]?.getD 0
      have hLeft : (X 0 : ℝ) / ((61440000 : ℤ) : ℝ) = 66 / 1000 := by norm_num [X]
      have hRight : (X 3 : ℝ) / ((61440000 : ℤ) : ℝ) = 1 / 3 := by norm_num [X]
      have hPiece0 : pieceResidual X kPart iPart (-76000) (1167191040000) 0 = 0 := by
        norm_num [pieceResidual, X, kPart, iPart, abs, max_def, min_def]
      have hPiece1 : pieceResidual X kPart iPart (-76000) (1167191040000) 1 = 0 := by
        norm_num [pieceResidual, X, kPart, iPart, abs, max_def, min_def]
      have hPiece2 : pieceResidual X kPart iPart (-76000) (1167191040000) 2 = 0 := by
        norm_num [pieceResidual, X, kPart, iPart, abs, max_def, min_def]
      have hZero : ((List.range 3).map (pieceResidual X kPart iPart (-76000) (1167191040000))).sum = 0 := by
        change pieceResidual X kPart iPart (-76000) (1167191040000) 0 + (pieceResidual X kPart iPart (-76000) (1167191040000) 1 + (pieceResidual X kPart iPart (-76000) (1167191040000) 2 + (0))) = 0
        simp only [hPiece0, hPiece1, hPiece2, add_zero]
      have hnThird : 3 * k ≤ 2 ^ d := hThird k (by linarith only [hhi])
      have hProfile := long_dyadic_defect_of_signed_profile_interval_cover
        3 (by norm_num) X kPart iPart (-76000) (1167191040000) hZero d k hnThird
        (hLeft.symm ▸ hlo) (hRight.symm ▸ hhi)
      simpa only [Int.cast_ofNat, Int.cast_neg] using hProfile
    have hU (q : ℕ) (hq : q < 31) :
        ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q := by
      by_cases hq5 : q ≤ 5
      · have hUpper := (hOrder q 5 hq5 (by omega)).trans hY5
        have hLifted := hLift q hq 0 (49 / 1000) (263800 / 100000) (-73728000 / 6144000000000)
          (Or.inl ⟨hSingleton q (by omega), (hBounds q hq).1, hUpper⟩)
          (fun k _ _ hlo hhi => hShortLine k hlo hhi)
        simpa only [m, b, ite_eq_left hq5, Int.cast_ofNat, Int.cast_neg, neg_div] using hLifted
      · by_cases hqMid : 7 ≤ q ∧ q < 23
        · have hLifted : (-76000 / 100000 : ℝ) * Y q + 1167191040000 / 6144000000000 ≤ U q := by
            apply hLift q hq (66 / 1000) (1 / 3) (-76000 / 100000) (1167191040000 / 6144000000000)
            · by_cases he : q = 7
              · subst q
                exact Or.inl ⟨hSingleton 7 (by omega), hY7, (hBounds 7 (by omega)).2.1.trans hHigh⟩
              · refine Or.inr ⟨?_, ?_⟩
                · rw [ite_eq_right (show q ≠ 0 by omega)]
                  exact hY7.trans (hOrder 7 (q - 1) (by omega) (by omega))
                · rw [ite_eq_right (show q + 1 ≠ 31 by omega)]
                  exact (hBounds (q + 1) (by omega)).2.1.trans hHigh
            · intro k _ _ hlo hhi
              exact hLongLine k hlo hhi
          simpa only [m, b, ite_eq_right hq5, ite_eq_left hqMid, Int.cast_ofNat, Int.cast_neg] using hLifted
        · simpa [m, b, hq5, hqMid] using (hBounds q hq).2.2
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -5160309073920, 2215020487680, -45641756160, 263800, -73728000, 11531520),
      (1, 11153562900480, -2446388904960, -74562808320, 263800, -73728000, 3843840),
      (2, -19206346199040, 7703239864320, -74562808320, 263800, -73728000, 1921920),
      (3, 142895828275200, -46342872576000, -154545431040, 263800, -73728000, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 41370942412800, -17584414848000, -154545431040, 263800, -73728000, 768768),
      (5, 140946263377920, -52423904332800, -154545431040, 263800, -73728000, 549120),
      (6, -70377696829440, 931562311680, -154545431040, 0, 0, 411840),
      (7, 824438180966400, -356874528890880, -526010284800, -76000, 1167191040000, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 407845646208000, -274701937910400, -526010284800, -76000, 1167191040000, 256256),
      (9, 575354812032000, -366192844617600, -526010284800, -76000, 1167191040000, 209664),
      (10, -194004355184640, -341385114470400, -681754993920, -76000, 1167191040000, 174720),
      (11, 1008578381690880, -722564502266880, -681754993920, -76000, 1167191040000, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 67342554639360, -640433549508480, -681754993920, -76000, 1167191040000, 126720),
      (13, -4943562624000, -1059755893822080, -948409862400, -76000, 1167191040000, 109824),
      (14, -1310358905856000, -1108529107845120, -948409862400, -76000, 1167191040000, 96096),
      (15, 1671353416212480, -734142195671040, -1076571175680, -76000, 1167191040000, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 843787610265600, -760781041113600, -1076571175680, -76000, 1167191040000, 128128),
      (17, 1185049568102400, -982185832742400, -1076571175680, -76000, 1167191040000, 104832),
      (18, -100101158277120, -782848838154240, -1076571175680, -76000, 1167191040000, 87360),
      (19, 2357411143127040, -1139875135027200, -1076571175680, -76000, 1167191040000, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 531648552314880, -1286455148858880, -1076571175680, -76000, 1167191040000, 63360),
      (21, 1120117885286400, -551018484656640, -1076571175680, -76000, 1167191040000, 54912),
      (22, -1329283513958400, -609321457704960, -1076571175680, -76000, 1167191040000, 48048),
      (23, 1845043200000000, -122529318912000, -1153152000000, 0, 0, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 1383782400000000, -168477813504000, -1153152000000, 0, 0, 96096),
      (25, 2601510912000000, -265275975444480, -1153152000000, 0, 0, 68640),
      (26, 1402232832000000, -382291475005440, -1153152000000, 0, 0, 51480),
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
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -1973705600728968747024384000000 := by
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
    let coeff0at0 : List ℤ := [-7139647520865549067013660344320000000, 1485492758711355882171657093120000000,
      -1485488451410329882156534333440000000, 1265491525060348843089557716992000000]
    let coeff0at4 : List ℤ := [-666010209563772738334906908672000000, -170185423848408026085568020480000000,
      -429508698227430079416238080000000000, 747226397835164969160671232000000000]
    let coeff0at8 : List ℤ := [-81599900782792632172963430400000000, -40792763692051548180421017600000000,
      -757746177449386002932249395200000000, -156769243918822317190702694400000000]
    let coeff0at12 : List ℤ := [-552327036389009840527323955200000000, -744621725152808299762443878400000000,
      -1026797928485720322217712025600000000, 527627938295444327227824537600000000]
    let coeff0at16 : List ℤ := [-143165843166491977396959313920000000, -97204820653146258637565460480000000,
      -287087983020978666356500070400000000, 170347630716458448182260531200000000]
    let coeff0at20 : List ℤ := [-170304519151767495649945190400000000, 116908002612136791411649413120000000,
      -116873644830993577005306347520000000, 1228685955173254313866690560000000000]
    let coeff0at24 : List ℤ := [357287156633654032198533120000000000, 360626805700134202654064640000000000,
      62458467301089505003438080000000000, 1298802392708337893376000000000000000]
    let coeff0at28 : List ℤ := [472291779166668324864000000000000000, 1151211211718754041856000000000000000,
      -4703119320284016512461701120000000000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 7, 11, 12, 13, 14, 15, 19, 21, 23, 31] : List ℕ)[i]?.getD 0
  
    have hFixed0 : Cfix 24 = 5689624699165644415530820435968000000000 := by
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
    let prefixValues0 : List ℤ := [0, -7139647520865549067013660344320000000, -5654154762154193184842003251200000000,
      -7139643213564523066998537584640000000, -5874151688504174223908979867648000000, -6540161898067946962243886776320000000,
      -6710347321916354988329454796800000000, -7139856020143785067745692876800000000, -6392629622308620098585021644800000000,
      -6474229523091412730757985075200000000, -6515022286783464278938406092800000000, -7272768464232850281870655488000000000,
      -7429537708151672599061358182400000000, -7981864744540682439588682137600000000, -8726486469693490739351126016000000000,
      -9753284398179211061568838041600000000, -9225656459883766734341013504000000000, -9368822303050258711737972817920000000,
      -9466027123703404970375538278400000000, -9753115106724383636732038348800000000, -9582767476007925188549777817600000000,
      -9753071995159692684199723008000000000, -9636163992547555892788073594880000000, -9753037637378549469793379942400000000,
      -8524351682205295155926689382400000000, -8167064525571641123728156262400000000, -7806437719871506921074091622400000000,
      -7743979252570417416070653542400000000, -6445176859862079522694653542400000000, -5972885080695411197830653542400000000,
      -4821673868976657155974653542400000000, -9524793189260673668436354662400000000]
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
        [0, 0, -526333278592698247934851940352000000000, -620806205918536376075182669824000000000,
        -2187215064100478968488202862592000000000, -2948702031605120867059277758464000000000,
        -4066119796803452475982139621376000000000, 3385829096548496735993856000000000000,
        862231293819050646306816000000000000, 687155622864288126861312000000000000,
        4564888962357516027140505600000000000000] := by rfl
    have hZeroFast0 : sumPrefix 11 (groupError prefix0 G0) +
        max 0 (5689624699165644415530820435968000000000 + sumPrefix 11 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 11).map (groupError prefix0 G0)).sum +
        max 0 (5689624699165644415530820435968000000000 + ((List.range 11).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 11 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (5689624699165644415530820435968000000000 + sumPrefix 11 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
  
    let coeff1at0 : List ℤ := [3416825975506851632701432135680000000, 190032474374866485378149253120000000,
      -465695432737841453219646013440000000, -943144055582568002249721643008000000]
    let coeff1at4 : List ℤ := [-1038476108386238692512258588672000000, -736727131258049264829836820480000000,
      -423845823409144345248399360000000000, -565129613384101890619342848000000000]
    let coeff1at8 : List ℤ := [-728113716166732649905677926400000000, -617726040291233739059075481600000000,
      -1131252384569852572944511795200000000, -722785013023940867244058214400000000]
    let coeff1at12 : List ℤ := [-920907578196628840901718835200000000, -1202730232075092376132622745600000000,
      -1393679352758845675214890598400000000, -147298293182112577662379622400000000]
    let coeff1at16 : List ℤ := [-590792329990320831925762129920000000, -484060885048058310587559444480000000,
      -501214850225821892477347430400000000, -52880641365858993264446668800000000]
    let coeff1at20 : List ℤ := [-355398794795789150144849510400000000, 57359795151303335587054878720000000,
      -167289263749095572194323333120000000, 1137442618287557023818055680000000000]
    let coeff1at24 : List ℤ := [301527339647950132724367360000000000, 315832741219967619217489920000000000,
      26147343438414052841226240000000000, 1298802392708337893376000000000000000]
    let coeff1at28 : List ℤ := [472291779166668324864000000000000000, 1151211211718754041856000000000000000,
      -4703119320284016512461701120000000000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 31] : List ℕ)[i]?.getD 0
  
    have hFixed1 : Cfix 32 = 37617918616992006514479326035968000000000 := by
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
    let prefixValues1 : List ℤ := [0, 3416825975506851632701432135680000000, 3606858449881718118079581388800000000,
      3141163017143876664859935375360000000, 2198018961561308662610213732352000000, 1159542853175069970097955143680000000,
      422815721917020705268118323200000000, -1030101492123639980281036800000000, -566159714876225530599623884800000000,
      -1294273431042958180505301811200000000, -1911999471334191919564377292800000000, -3043251855904044492508889088000000000,
      -3766036868927985359752947302400000000, -4686944447124614200654666137600000000, -5889674679199706576787288883200000000,
      -7283354031958552252002179481600000000, -7430652325140664829664559104000000000, -8021444655130985661590321233920000000,
      -8505505540179043972177880678400000000, -9006720390404865864655228108800000000, -9059601031770724857919674777600000000,
      -9414999826566514008064524288000000000, -9357640031415210672477469409280000000, -9524929295164306244671792742400000000,
      -8387486676876749220853737062400000000, -8085959337228799088129369702400000000, -7770126596008831468911879782400000000,
      -7743979252570417416070653542400000000, -6445176859862079522694653542400000000, -5972885080695411197830653542400000000,
      -4821673868976657155974653542400000000, -9524793189260673668436354662400000000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 17).map (groupError prefix1 G1) = List.replicate 17 0 := by rfl
    have hSupport1 : (List.range 17).map (groupSupport prefix1 G1) =
        [0, -2237913269001043486852597678080000000000, -2883330316020261293626484588544000000000,
        -2446195119553285606673938907136000000000, -4479759442896616188860266708992000000000,
        -2862228651574805834286470529024000000000, -3646794009658650209970806587392000000000,
        -4762811719017365809485186072576000000000, -5518970236925028873850966769664000000000,
        -583301241001165807543023304704000000000, -2339537626761670494426018034483200000000,
        -1916881104790310909926735400140800000000, -1984810806894254694210295824384000000000,
        -209407339808801613327208808448000000000, -1407379227391325034573604061184000000000,
        -435320695647257256964783079424000000000, 2722118072651524708761600000000000000] := by rfl
    have hZeroFast1 : sumPrefix 17 (groupError prefix1 G1) +
        max 0 (37617918616992006514479326035968000000000 + sumPrefix 17 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 17).map (groupError prefix1 G1)).sum +
        max 0 (37617918616992006514479326035968000000000 + ((List.range 17).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 17 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (37617918616992006514479326035968000000000 + sumPrefix 17 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 11 17 G0 G1 row0 row1
      5689624699165644415530820435968000000000 37617918616992006514479326035968000000000 (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
theorem long_analytical_table_b_fourth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower13 : 5874 / 60000 ≤ Y 13) (hUpper5 : Y 5 ≤ 2940 / 60000) (hUpper7 : Y 7 ≤ 3960 / 60000) (hUpper9 : Y 9 ≤ 4050 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(0, 27929341440), (1, 21339077760), (3, 18894395520), (7, 20005745760), (11, 4180176000),
      (13, 31378913280), (18, 8458369920), (19, 3769005240)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 7, 11, 13, 18, 19] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 27929341440), (1, 2, 21339077760), (3, 4, 18894395520), (7, 8, 20005745760),
      (11, 12, 4180176000), (13, 14, 31378913280), (21, 28, 8458369920), (23, 32, 3769005240)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153140468480
    let kappa : ℤ := 698918437945728000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-4947713971200, 2250422254080, -27929341440), (11295815731200, -2591847498240, -70607496960),
      (-18921425402880, 7294562795520, -70607496960), (143897456102400, -46324422144000, -146185079040)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(42875113881600, -17249424192000, -146185079040), (143051273164800, -51943847155200, -146185079040),
      (-67568434053120, 2400585707520, -146185079040), (919372295761920, -315237069987840, -306231045120)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(526519516723200, -216395401622400, -306231045120), (720399885004800, -290416632105600, -306231045120),
      (103407152808960, -149856345999360, -306231045120), (1313100593925120, -546261340584960, -356393157120)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(422629562234880, -361448927199360, -356393157120), (187461555240960, -850605223628160, -795697943040),
      (-1090454295490560, -747461897994240, -795697943040),
      (1914001874104320, -858880788480000, -795697943040)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1147110636672000, -822928408473600, -795697943040),
      (1555776173952000, -1065195891302400, -795697943040),
      (344785990348800, -1103283869276160, -795697943040),
      (2883162107105280, -1590463967938560, -795697943040)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(1145046863600640, -1656759954769920, -795697943040),
      (1231057519211520, -816831067852800, -1032532300800),
      (-1202469266718720, -728867710771200, -1032532300800),
      (1845024749568000, -571908040704000, -1153140468480)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(1383768562176000, -806673643776000, -1153140468480),
      (2601484896890880, -1266601031055360, -1153140468480),
      (1402218809671680, -602075973058560, -1153140468480), (2435432669429760, 0, -1153140468480)]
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
    let l (q : ℕ) : ℤ := if q ≤ 12 then 0 else 5874
    let r (q : ℕ) : ℤ := if q ≤ 5 then 2940 else if q ≤ 7 then 3960 else if q ≤ 9 then 4050 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · by_cases hl0 : q ≤ 12
        · simpa [l, ite_eq_left hl0] using (hBounds q hq).1
        · have hb := hLower13.trans (hOrder 13 q (by omega) hq)
          simpa [l, ite_eq_right hl0] using hb
      · by_cases hr0 : q ≤ 5
        · have hb := (hOrder q 5 (by omega) (by omega)).trans hUpper5
          simpa [r, ite_eq_left hr0] using hb
        · by_cases hr1 : q ≤ 7
          · have hb := (hOrder q 7 (by omega) (by omega)).trans hUpper7
            simpa [r, ite_eq_right hr0, ite_eq_left hr1] using hb
          · by_cases hr2 : q ≤ 9
            · have hb := (hOrder q 9 (by omega) (by omega)).trans hUpper9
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
    let profile6 : Profile := (-130600, 1771008000000, [6014976, 7680000, 18746282, 20480000], [3, 0, 0], [1, 1, 0])
    have hPiece6at0 : profilePiece profile6 0 = 0 := by
      norm_num [profilePiece, profile6, pieceResidual, abs, max_def, min_def]
    have hPiece6at1 : profilePiece profile6 1 = 0 := by
      norm_num [profilePiece, profile6, pieceResidual, abs, max_def, min_def]
    have hPiece6at2 : profilePiece profile6 2 = 0 := by
      norm_num [profilePiece, profile6, pieceResidual, abs, max_def, min_def]
    have hProf6 : profileError profile6 = 0 := by
      change profilePiece profile6 0 + (profilePiece profile6 1 + (profilePiece profile6 2 + (0))) = 0
      simp only [hPiece6at0, hPiece6at1, hPiece6at2, add_zero]
    let profile7 : Profile := (-100000, 1536000000000, [5259264, 15360000, 20480000], [0, 0], [2, 0])
    have hPiece7at0 : profilePiece profile7 0 = 0 := by
      norm_num [profilePiece, profile7, pieceResidual, abs, max_def, min_def]
    have hPiece7at1 : profilePiece profile7 1 = 0 := by
      norm_num [profilePiece, profile7, pieceResidual, abs, max_def, min_def]
    have hProf7 : profileError profile7 = 0 := by
      change profilePiece profile7 0 + (profilePiece profile7 1 + (0)) = 0
      simp only [hPiece7at0, hPiece7at1, add_zero]
    let profiles : List Profile := [profile0, profile2, profile4, profile6, profile7]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (263800, -73728000, 0, 3010560), (200000, 0, 0, 4147200),
      (-130600, 1771008000000, 6014976, 20480000), (-100000, 1536000000000, 5259264, 20480000)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf2, hProf4, hProf6, hProf7]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -4947713971200, 2250422254080, -27929341440, 263800, -73728000, 11531520),
      (1, 11295815731200, -2591847498240, -70607496960, 263800, -73728000, 3843840),
      (2, -18921425402880, 7294562795520, -70607496960, 263800, -73728000, 1921920),
      (3, 143897456102400, -46324422144000, -146185079040, 263800, -73728000, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 42875113881600, -17249424192000, -146185079040, 263800, -73728000, 768768),
      (5, 143051273164800, -51943847155200, -146185079040, 263800, -73728000, 549120),
      (6, -67568434053120, 2400585707520, -146185079040, 200000, 0, 411840),
      (7, 919372295761920, -315237069987840, -306231045120, 200000, 0, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 526519516723200, -216395401622400, -306231045120, 200000, 0, 256256),
      (9, 720399885004800, -290416632105600, -306231045120, 200000, 0, 209664),
      (10, 103407152808960, -149856345999360, -306231045120, 0, 0, 174720),
      (11, 1313100593925120, -546261340584960, -356393157120, 0, 0, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 422629562234880, -361448927199360, -356393157120, 0, 0, 126720),
      (13, 187461555240960, -850605223628160, -795697943040, -130600, 1771008000000, 109824),
      (14, -1090454295490560, -747461897994240, -795697943040, -130600, 1771008000000, 96096),
      (15, 1914001874104320, -858880788480000, -795697943040, -100000, 1536000000000, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1147110636672000, -822928408473600, -795697943040, -100000, 1536000000000, 128128),
      (17, 1555776173952000, -1065195891302400, -795697943040, -100000, 1536000000000, 104832),
      (18, 344785990348800, -1103283869276160, -795697943040, -100000, 1536000000000, 87360),
      (19, 2883162107105280, -1590463967938560, -795697943040, -100000, 1536000000000, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 1145046863600640, -1656759954769920, -795697943040, -100000, 1536000000000, 63360),
      (21, 1231057519211520, -816831067852800, -1032532300800, -100000, 1536000000000, 54912),
      (22, -1202469266718720, -728867710771200, -1032532300800, -100000, 1536000000000, 48048),
      (23, 1845024749568000, -571908040704000, -1153140468480, 0, 0, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 1383768562176000, -806673643776000, -1153140468480, 0, 0, 96096),
      (25, 2601484896890880, -1266601031055360, -1153140468480, 0, 0, 68640),
      (26, 1402218809671680, -602075973058560, -1153140468480, 0, 0, 51480),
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
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -1208412267270398080450560000000 := by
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
    let coeff0at0 : List ℤ := [-4368930342480131339137717370880000000, 1506871908814985068344099471360000000,
      -1506895825670682068428070584320000000, 1381569320460104250634002235392000000]
    let coeff0at4 : List ℤ := [-575161548312491308257820803072000000, -105056027659968908530003476480000000,
      -701394930847931033997803520000000000, 593894667700403319708057600000000000]
    let coeff0at8 : List ℤ := [-173864807649201845000208384000000000, -101619798048832588187959296000000000,
      -221487774268994808855920640000000000, 178187770172832644018995200000000000]
    let coeff0at12 : List ℤ := [-178209874713245342509301760000000000, -382958990441955579474160386048000000,
      -627034323291216323714368929792000000, 511940174248049636907417600000000000]
    let coeff0at16 : List ℤ := [-41908783536472986646216704000000000, -20087672311452136642707456000000000,
      -347394554587971375794749440000000000, 90275652538243249235558400000000000]
    let coeff0at20 : List ℤ := [-192824527192164244201144320000000000, 100121996599647653111581900800000000,
      -100118237542629795955526860800000000, 538483472016876890593689600000000000]
    let coeff0at24 : List ℤ := [-78356354775611386217103360000000000, 11890443535254010000834560000000000,
      19400854716950960972759040000000000, 1298789404684410809997066240000000000]
    let coeff0at28 : List ℤ := [472287056248876658180751360000000000, 1151199699606636854315581440000000000,
      -3413615276637880665065161909862400000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 3, 7, 13, 14, 15, 21, 23, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = 5458850344858859928302760493056000000000 := by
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
    let prefixValues0 : List ℤ := [0, -4368930342480131339137717370880000000, -2862058433665146270793617899520000000,
      -4368954259335828339221688483840000000, -2987384938875724088587686248448000000,
      -3562546487188215396845507051520000000, -3667602514848184305375510528000000000,
      -4368997445696115339373314048000000000, -3775102777995712019665256448000000000,
      -3948967585644913864665464832000000000, -4050587383693746452853424128000000000,
      -4272075157962741261709344768000000000, -4093887387789908617690349568000000000,
      -4272097262503153960199651328000000000, -4655056252945109539673811714048000000,
      -5282090576236325863388180643840000000, -4770150401988276226480763043840000000,
      -4812059185524749213126979747840000000, -4832146857836201349769687203840000000,
      -5179541412424172725564436643840000000, -5089265759885929476328878243840000000,
      -5282090287078093720530022563840000000, -5181968290478446067418440663040000000,
      -5282086528021075863373967523840000000, -4743603056004198972780277923840000000,
      -4821959410779810358997381283840000000, -4810068967244556348996546723840000000,
      -4790668112527605388023787683840000000, -3491878707843194578026721443840000000,
      -3019591651594317919845970083840000000, -1868391951987681065530388643840000000,
      -5282007228625561730595550553702400000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 9).map (groupError prefix0 G0) = List.replicate 9 0 := by rfl
    have hSupport0 : (List.range 9).map (groupSupport prefix0 G0) =
        [0, 0, 0, 383724725444127061527704371200000000000, -2249501109856047073831218107645952000000,
        -3683199615012604685498203093598208000000, 5783164642857163161600000000000000,
        75181140357143121100800000000000000, 1585987910282655568339402752000000000] := by rfl
    have hZeroFast0 : sumPrefix 9 (groupError prefix0 G0) +
        max 0 (5458850344858859928302760493056000000000 + sumPrefix 9 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 9).map (groupError prefix0 G0)).sum +
        max 0 (5458850344858859928302760493056000000000 + ((List.range 9).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 9 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (5458850344858859928302760493056000000000 + sumPrefix 9 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [6356262951657118437794245509120000000, 134385510507963414583034511360000000,
      -541205500020146691396411064320000000, -826186938761236834042257604608000000]
    let coeff1at4 : List ℤ := [-940531811774741749307195523072000000, -666409788530466309915782676480000000,
      -686802008633489424321085440000000000, -565345430054476919435427840000000000]
    let coeff1at8 : List ℤ := [-683153594610982009448693760000000000, -559168386455986310825902080000000000,
      -385444177271464817118412800000000000, -249722169844382095261040640000000000]
    let coeff1at12 : List ℤ := [-386229959740284880205905920000000000, -750656392502370684778680680448000000,
      -874416086914093421217963835392000000, -277663225849970344486502400000000000]
    let coeff1at16 : List ℤ := [-526101386250869598710661120000000000, -439639122334203021140951040000000000,
      -649167651834615616430407680000000000, -221194009762653507063644160000000000]
    let coeff1at20 : List ℤ := [-431198001787196306305843200000000000, 11847597022539887676280012800000000,
      -160425184365669738330508492800000000, 112603376632754183224688640000000000]
    let coeff1at24 : List ℤ := [-345334978302635892591820800000000000, -201985721317879016042004480000000000,
      -37786021428166122924933120000000000, 1298789404684410809997066240000000000]
    let coeff1at28 : List ℤ := [472287056248876658180751360000000000, 1151199699606636854315581440000000000,
      -3413615276637880665065161909862400000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 30939539917481378727473203642368000000000 := by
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
    let prefixValues1 : List ℤ := [0, 6356262951657118437794245509120000000, 6490648462165081852377280020480000000,
      5949442962144935160980868956160000000, 5123256023383698326938611351552000000,
      4182724211608956577631415828480000000, 3516314423078490267715633152000000000,
      2829512414445000843394547712000000000, 2264166984390523923959119872000000000,
      1581013389779541914510426112000000000, 1021845003323555603684524032000000000,
      636400826052090786566111232000000000, 386678656207708691305070592000000000,
      448696467423811099164672000000000, -750207696034946873679516008448000000,
      -1624623782949040294897479843840000000, -1902287008799010639383982243840000000,
      -2428388395049880238094643363840000000, -2868027517384083259235594403840000000,
      -3517195169218698875666002083840000000, -3738389178981352382729646243840000000,
      -4169587180768548689035489443840000000, -4157739583746008801359209431040000000,
      -4318164768111678539689717923840000000, -4205561391478924356465029283840000000,
      -4550896369781560249056850083840000000, -4752882091099439265098854563840000000,
      -4790668112527605388023787683840000000, -3491878707843194578026721443840000000,
      -3019591651594317919845970083840000000, -1868391951987681065530388643840000000,
      -5282007228625561730595550553702400000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 14).map (groupError prefix1 G1) = List.replicate 14 0 := by rfl
    have hSupport1 : (List.range 14).map (groupSupport prefix1 G1) =
        [1319167614226004631544135680000000000, -4409355649558925402389970316951552000000,
        -5136320094533384756234319569092608000000, -1630993788642725803513715097600000000000,
        -3090319542837608022826423418880000000000, -2582440204591108546181946408960000000000,
        -3813210786876532130912214712320000000000, -1299293613345826700491845795840000000000,
        -2532857062497991103240522956800000000000, -872744748053544742742938091520000000000,
        -1367065428208885160822534307840000000000, -1186464127021221340230734315520000000000,
        -221955089869047806061057146880000000000, -2886125967959395556266535097571737600000] := by rfl
    have hZeroFast1 : sumPrefix 14 (groupError prefix1 G1) +
        max 0 (30939539917481378727473203642368000000000 + sumPrefix 14 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 14).map (groupError prefix1 G1)).sum +
        max 0 (30939539917481378727473203642368000000000 + ((List.range 14).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 14 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (30939539917481378727473203642368000000000 + sumPrefix 14 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 9 14 G0 G1 row0 row1
      5458850344858859928302760493056000000000 30939539917481378727473203642368000000000 (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
theorem longcert_scan_getd_some_extracts_cell (prior : List (Option Int)) (vals : List Int) (lo hi k : Nat) (best : Option Int) (r : Nat) (x : Int) :
      r < (LongCert.scan prior vals lo hi k best).length →
      (LongCert.scan prior vals lo hi k best).getD r none = some x →
      best = some x ∨
      ∃ (q : Nat) (y : Int),
        q ≤ r ∧
        q < prior.length ∧
        q < vals.length ∧
        LongCert.cell (prior.getD q none) (vals.getD q 0) lo hi (k + q) = some x ∧
        prior.getD q none = some y ∧
        lo ≤ k + q ∧
        k + q ≤ hi ∧
        x = y + vals.getD q 0 := by
    intro hlen hget
    revert hlen hget
    induction prior generalizing vals k best r x with
    | nil =>
        intro hlen hget
        have hfalse : False := by
          simpa [LongCert.scan] using hlen
        exact hfalse.elim
    | cons a xs ih =>
        intro hlen hget
        cases vals with
        | nil =>
            have hfalse : False := by
              simpa [LongCert.scan] using hlen
            exact hfalse.elim
        | cons v vs =>
            have hstep :
                LongCert.stepMax best (LongCert.cell a v lo hi k) = some x ->
                  best = some x ∨ LongCert.cell a v lo hi k = some x := by
              intro hs
              cases best with
              | none =>
                  exact Or.inr (by
                    simpa [LongCert.stepMax] using hs)
              | some b =>
                  cases hcell : LongCert.cell a v lo hi k with
                  | none =>
                      exact Or.inl (by
                        simpa [LongCert.stepMax, hcell] using hs)
                  | some d =>
                      have hmax : max b d = x := by
                        simpa [LongCert.stepMax, hcell] using hs
                      rcases le_total b d with hle | hle
                      · have hd : d = x := by
                          rw [max_eq_right hle] at hmax
                          exact hmax
                        exact Or.inr (by
                          simpa [hcell] using
                            congrArg (fun z : Int => some z) hd)
                      · have hb : b = x := by
                          rw [max_eq_left hle] at hmax
                          exact hmax
                        exact Or.inl (congrArg (fun z : Int => some z) hb)
            have hcell_wit :
                LongCert.cell a v lo hi k = some x ->
                  ∃ y : Int,
                    a = some y ∧ lo ≤ k ∧ k ≤ hi ∧ x = y + v := by
              intro hc
              by_cases hint : lo ≤ k ∧ k ≤ hi
              · have hc' : Option.map (fun z : Int => z + v) a = some x := by
                  simpa [LongCert.cell, hint] using hc
                cases a with
                | none =>
                    have hfalse : False := by
                      simpa using hc'
                    exact hfalse.elim
                | some y =>
                    have hxy : y + v = x := by
                      simpa using hc'
                    exact ⟨y, rfl, hint.1, hint.2, hxy.symm⟩
              · have hfalse : False := by
                  simpa [LongCert.cell, hint] using hc
                exact hfalse.elim
            cases r with
            | zero =>
                have hz : LongCert.stepMax best (LongCert.cell a v lo hi k) = some x := by
                  simpa [LongCert.scan] using hget
                rcases hstep hz with hb | hc
                · exact Or.inl hb
                · rcases hcell_wit hc with ⟨y, ha, hlo, hhi, hsum⟩
                  exact Or.inr ⟨0, y, Nat.zero_le 0, by simp, by simp,
                    by simpa using hc, by simpa using ha,
                    by simpa using hlo, by simpa using hhi,
                    by simpa using hsum⟩
            | succ r' =>
                have hlen' : r' < (LongCert.scan xs vs lo hi (k + 1)
                    (LongCert.stepMax best (LongCert.cell a v lo hi k))).length := by
                  simpa [LongCert.scan] using hlen
                have hget' : (LongCert.scan xs vs lo hi (k + 1)
                    (LongCert.stepMax best (LongCert.cell a v lo hi k))).getD r' none = some x := by
                  simpa [LongCert.scan] using hget
                rcases ih vs (k + 1)
                    (LongCert.stepMax best (LongCert.cell a v lo hi k))
                    r' x hlen' hget' with hz | hw
                · rcases hstep hz with hb | hc
                  · exact Or.inl hb
                  · rcases hcell_wit hc with ⟨y, ha, hlo, hhi, hsum⟩
                    exact Or.inr ⟨0, y, Nat.zero_le (r' + 1), by simp, by simp,
                      by simpa using hc, by simpa using ha,
                      by simpa using hlo, by simpa using hhi,
                      by simpa using hsum⟩
                · rcases hw with
                    ⟨q', y, hqle, hqprior, hqvals, hcellq, hpriorq, hloq, hhiq, hsumq⟩
                  exact Or.inr ⟨q' + 1, y,
                    Nat.succ_le_succ hqle,
                    by simpa using Nat.succ_lt_succ hqprior,
                    by simpa using Nat.succ_lt_succ hqvals,
                    by
                      have hkq : k + (q' + 1) = (k + 1) + q' := by omega
                      rw [hkq]
                      simpa using hcellq,
                    by simpa using hpriorq,
                    by
                      have hkq : k + (q' + 1) = (k + 1) + q' := by omega
                      rw [hkq]
                      exact hloq,
                    by
                      have hkq : k + (q' + 1) = (k + 1) + q' := by omega
                      rw [hkq]
                      exact hhiq,
                    by simpa using hsumq⟩
theorem long_analytical_table_b_sixth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hUpper23 : Y 23 ≤ 2580 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(0, 16836019200), (1, 24181597440), (4, 13674076416), (5, 15129354240), (20, 6354107760),
      (21, 5212607400), (22, 2267295030)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 4, 5, 20, 21, 22] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 16836019200), (1, 2, 24181597440), (4, 5, 13674076416), (5, 6, 15129354240),
      (25, 48, 6354107760), (27, 64, 5212607400), (29, 128, 2267295030)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153163531520
    let kappa : ℤ := 179893510917120000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-4814686356480, 2272655024640, -16836019200), (11490790671360, -2659560583680, -65199214080),
      (-18532305792000, 7156092303360, -65199214080), (153618988723200, -43518572697600, -65199214080)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(45147284582400, -15665569920000, -133569596160), (123358389073920, -59487652224000, -224345721600),
      (-93830778961920, -8781151002624, -224345721600), (954767789015040, -332600254930944, -224345721600)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(570751429248000, -237931927833600, -224345721600), (774462648960000, -272027403648000, -224345721600),
      (168267247948800, -126087115714560, -224345721600), (1436729927592960, -393818751406080, -224345721600)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(566841598202880, -161614298926080, -224345721600), (907389155312640, -254496079918080, -224345721600),
      (-267705989591040, 59444339834880, -224345721600), (2407702223646720, -653887738183680, -224345721600)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1764211165516800, -482985261158400, -224345721600),
      (2310013228723200, -631596110745600, -224345721600), (1249840012861440, -349235496529920, -224345721600),
      (3952820920688640, -1077428659507200, -224345721600)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(2392937772825600, -661318280663040, -224345721600),
      (3267764360340480, -899095640002560, -224345721600), (1125143506206720, -326943869091840, -224345721600),
      (2736726747955200, -743054247936000, -224345721600)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(2721293884108800, -743054247936000, -224345721600),
      (3859159332188160, -1789563673497600, -529342894080),
      (3079076727767040, -1967909792808960, -529342894080),
      (2769807634513920, -1747171776430080, -862949767680)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(4211170880716800, -2105579536220160, -862949767680),
      (3837728232898560, -1040126129602560, -1153163531520), (9446715650211840, 0, -1153163531520)]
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
    let l (q : ℕ) : ℤ := 0
    let r (q : ℕ) : ℤ := if q ≤ 23 then 2580 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · simpa [l] using (hBounds q hq).1
      · by_cases hr0 : q ≤ 23
        · have hb := (hOrder q 23 (by omega) (by omega)).trans hUpper23
          simpa [r, ite_eq_left hr0] using hb
        · simp only [r, ite_eq_right hr0]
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
    let profile10 : Profile := (290600, 0, [0, 2641920], [0], [3])
    have hPiece10at0 : profilePiece profile10 0 = 0 := by
      norm_num [profilePiece, profile10, pieceResidual, abs, max_def, min_def]
    have hProf10 : profileError profile10 = 0 := by
      change profilePiece profile10 0 + (0) = 0
      simp only [hPiece10at0, add_zero]
    let profile11 : Profile := (290700, -6144000, [0, 2641920], [0], [3])
    have hPiece11at0 : profilePiece profile11 0 = 0 := by
      norm_num [profilePiece, profile11, pieceResidual, abs, max_def, min_def]
    have hProf11 : profileError profile11 = 0 := by
      change profilePiece profile11 0 + (0) = 0
      simp only [hPiece11at0, add_zero]
    let profiles : List Profile := [profile0, profile10, profile11]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (290600, 0, 0, 2641920), (290700, -6144000, 0, 2641920)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf10, hProf11]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -4814686356480, 2272655024640, -16836019200, 290600, 0, 11531520),
      (1, 11490790671360, -2659560583680, -65199214080, 290700, -6144000, 3843840),
      (2, -18532305792000, 7156092303360, -65199214080, 290700, -6144000, 1921920),
      (3, 153618988723200, -43518572697600, -65199214080, 290700, -6144000, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 45147284582400, -15665569920000, -133569596160, 290700, -6144000, 768768),
      (5, 123358389073920, -59487652224000, -224345721600, 290700, -6144000, 549120),
      (6, -93830778961920, -8781151002624, -224345721600, 290700, -6144000, 411840),
      (7, 954767789015040, -332600254930944, -224345721600, 290700, -6144000, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 570751429248000, -237931927833600, -224345721600, 290700, -6144000, 256256),
      (9, 774462648960000, -272027403648000, -224345721600, 290700, -6144000, 209664),
      (10, 168267247948800, -126087115714560, -224345721600, 290700, -6144000, 174720),
      (11, 1436729927592960, -393818751406080, -224345721600, 290700, -6144000, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 566841598202880, -161614298926080, -224345721600, 290700, -6144000, 126720),
      (13, 907389155312640, -254496079918080, -224345721600, 290700, -6144000, 109824),
      (14, -267705989591040, 59444339834880, -224345721600, 290700, -6144000, 96096),
      (15, 2407702223646720, -653887738183680, -224345721600, 290700, -6144000, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1764211165516800, -482985261158400, -224345721600, 290700, -6144000, 128128),
      (17, 2310013228723200, -631596110745600, -224345721600, 290700, -6144000, 104832),
      (18, 1249840012861440, -349235496529920, -224345721600, 290700, -6144000, 87360),
      (19, 3952820920688640, -1077428659507200, -224345721600, 290700, -6144000, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 2392937772825600, -661318280663040, -224345721600, 290700, -6144000, 63360),
      (21, 3267764360340480, -899095640002560, -224345721600, 290700, -6144000, 54912),
      (22, 1125143506206720, -326943869091840, -224345721600, 290700, -6144000, 48048),
      (23, 2736726747955200, -743054247936000, -224345721600, 0, 0, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 2721293884108800, -743054247936000, -224345721600, 0, 0, 96096),
      (25, 3859159332188160, -1789563673497600, -529342894080, 0, 0, 68640),
      (26, 3079076727767040, -1967909792808960, -529342894080, 0, 0, 51480),
      (27, 2769807634513920, -1747171776430080, -862949767680, 0, 0, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 4211170880716800, -2105579536220160, -862949767680, 0, 0, 60060),
      (29, 3837728232898560, -1040126129602560, -1153163531520, 0, 0, 90090),
      (30, 9446715650211840, 0, -1153163531520, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = 7707342434505546792960000 := by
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
    let coeff0at0 : List ℤ := [-2766679197023569713698753740800000000, 1507232916056532625167136849920000000,
      -1507659905608241626666279895040000000, 2713446238453467726799989374976000000]
    let coeff0at4 : List ℤ := [-461546269654863464914728517632000000, -866950396007200742240472268800000000,
      -1385157099688336470373407129600000000, 563903686673057643423281971200000000]
    let coeff0at8 : List ℤ := [-197074973506880605502507581440000000, 24680777735578045330898288640000000,
      -386061022735873258566765772800000000, 277790281674059517388023398400000000]
    let coeff0at12 : List ℤ := [-66753242197792546286783692800000000, -5559844784333527456898088960000000,
      -211056794670300893789647011840000000, 775698928431756789805586841600000000]
    let coeff0at16 : List ℤ := [270657684954359758910159585280000000, 250364672631339445135941304320000000,
      9829580720597829506668953600000000, 239828253661369856655831859200000000]
    let coeff0at20 : List ℤ := [53137475607680953681025433600000000, 72198961420200166186045931520000000,
      -39921873999329383219640401920000000, 960394942516278371907796992000000000]
    let coeff0at24 : List ℤ := [421574883891448702354587648000000000, 48763419367724377555599360000000000,
      -83918851526477973207121920000000000, -386387021030525662144757760000000000]
    let coeff0at28 : List ℤ := [1574305930555561082880000000000, 527198945500775288474173440000000000,
      -352522109155840937690866384896000000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 3, 7, 15, 16, 17, 18, 19, 20, 21, 23, 24, 28, 29, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = -10280049337559563305587415365713920000000 := by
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
    let prefixValues0 : List ℤ := [0, -2766679197023569713698753740800000000, -1259446280967037088531616890880000000,
      -2767106186575278715197896785920000000, -53659948121810988397907410944000000,
      -515206217776674453312635928576000000, -1382156613783875195553108197376000000,
      -2767313713472211665926515326976000000, -2203410026799154022503233355776000000,
      -2400485000306034628005740937216000000, -2375804222570456582674842648576000000,
      -2761865245306329841241608421376000000, -2484074963632270323853585022976000000,
      -2550828205830062870140368715776000000, -2556388050614396397597266804736000000,
      -2767444845284697291386913816576000000, -1991745916852940501581326974976000000,
      -1721088231898580742671167389696000000, -1470723559267241297535226085376000000,
      -1460893978546643468028557131776000000, -1221065724885273611372725272576000000,
      -1167928249277592657691699838976000000, -1095729287857392491505653907456000000,
      -1135651161856721874725294309376000000, -175256219340443502817497317376000000,
      246318664551005199537090330624000000, 295082083918729577092689690624000000,
      211163232392251603885567770624000000, -175223788638274058259189989376000000,
      -175222214332343502698107109376000000, 351976731168431785776066330624000000,
      -545377987409151914800054272000000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 15).map (groupError prefix0 G0) = List.replicate 15 0 := by rfl
    have hSupport0 : (List.range 15).map (groupSupport prefix0 G0) =
        [0, 0, 0, 0, 2001303235353932517698414051328000000000, 698296827182248177988211730022400000000,
        645940855388855768450728565145600000000, 25360318259142400127205900288000000000,
        618756894446334230172046196736000000000, 137094687067816860497045618688000000000,
        83274885545846620053326266368000000000, 2477818951691998199522116239360000000000,
        648614043388891166146560000000000000, 31486118611111221657600000000000000,
        3493536726898687015666141102080000000000] := by rfl
    have hZeroFast0 : sumPrefix 15 (groupError prefix0 G0) +
        max 0 (-10280049337559563305587415365713920000000 + sumPrefix 15 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 15).map (groupError prefix0 G0)).sum +
        max 0 (-10280049337559563305587415365713920000000 + ((List.range 15).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 15 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (-10280049337559563305587415365713920000000 + sumPrefix 15 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [8064472328413559223127061299200000000, 98889744225254953258498129920000000,
      -560300989038056482345624535040000000, 639412784418260444952423038976000000]
    let coeff1at4 : List ℤ := [-793367978324494259556955717632000000, -1509829565151599343759576268800000000,
      -1438536844945147047397923225600000000, -659187087690244219074301132800000000]
    let coeff1at8 : List ℤ := [-757050194779366821459331645440000000, -403895759512976427077452431360000000,
      -524011736932546364438269132800000000, -30704839198621660559808921600000000]
    let coeff1at12 : List ℤ := [-159765055691558184458964172800000000, -115572744800739955073781596160000000,
      -191382954886344999799766384640000000, 174553823921993362337012121600000000]
    let coeff1at16 : List ℤ := [-13520000813892043165893918720000000, 1596285280492190553153208320000000,
      -85694228147783060733453926400000000, 28829232309771881172644659200000000]
    let coeff1at20 : List ℤ := [-42012540495136768127297126400000000, -24965716696479963314997166080000000,
      -66973403702268737455726264320000000, 407068198592518853442404352000000000]
    let coeff1at24 : List ℤ := [175651886592000027481079808000000000, -253419356315980387099607040000000000,
      -270836480898781659770388480000000000, -1289899704597606275418685440000000000]
    let coeff1at28 : List ℤ := [-272212332033795989396520960000000000, 224641962068001498936115200000000000,
      -352522109155840937690866384896000000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = -104657348400915017697717041233920000000 := by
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
    let prefixValues1 : List ℤ := [0, 8064472328413559223127061299200000000, 8163362072638814176385559429120000000,
      7603061083600757694039934894080000000, 8242473868019018138992357933056000000,
      7449105889694523879435402215424000000, 5939276324542924535675825946624000000,
      4500739479597777488277902721024000000, 3841552391907533269203601588224000000,
      3084502197128166447744269942784000000, 2680606437615190020666817511424000000,
      2156594700682643656228548378624000000, 2125889861484021995668739457024000000,
      1966124805792463811209775284224000000, 1850552060991723856135993688064000000,
      1659169106105378856336227303424000000, 1833722930027372218673239425024000000,
      1820202929213480175507345506304000000, 1821799214493972366060498714624000000,
      1736104986346189305327044788224000000, 1764934218655961186499689447424000000,
      1722921678160824418372392321024000000, 1697955961464344455057395154944000000,
      1630982557762075717601668890624000000, 2038050756354594571044073242624000000,
      2213702642946594598525153050624000000, 1960283286630614211425546010624000000,
      1689446805731832551655157530624000000, 399547101134226276236472090624000000,
      127334769100430286839951130624000000, 351976731168431785776066330624000000,
      -545377987409151914800054272000000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 1).map (groupError prefix1 G1) = List.replicate 1 0 := by rfl
    have hSupport1 : (List.range 1).map (groupSupport prefix1 G1) =
        [0] := by rfl
    have hZeroFast1 : sumPrefix 1 (groupError prefix1 G1) +
        max 0 (-104657348400915017697717041233920000000 + sumPrefix 1 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 1).map (groupError prefix1 G1)).sum +
        max 0 (-104657348400915017697717041233920000000 + ((List.range 1).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 1 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (-104657348400915017697717041233920000000 + sumPrefix 1 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 15 1 G0 G1 row0 row1
      (-10280049337559563305587415365713920000000) (-104657348400915017697717041233920000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
theorem long_analytical_table_g_trial_4_score_bound (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ) (hMono : ∀ i : ℕ, i + 1 < 31 → Y i ≤ Y (i + 1)) :
      (fun (P K : ℕ → ℕ) (l r : ℕ → ℤ) =>
        (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
          (∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000) → (∀ q < 31, ∀ lo hi s b : ℝ,
          ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
            ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
              (if q + 1 = 31 then (7 : ℝ) / 24 ≤ hi else Y (q + 1) ≤ hi))) →
          (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ 7 / 24 →
            lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
            s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
              (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
          s * Y q + b ≤ U q) → (∀ t < 24, S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
          ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
            (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) → S ≤ (11 : ℝ) / 400)
          (fun l j => ((4 : ℝ) / 3 + (1 - 101 / 112 * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
          (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
          (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
        (fun i => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64,
          96, 128, 256, 512] : List ℕ)[i]?).getD 0)
        (fun i => (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0)
        (fun i => (([0, 0, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108,
          3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108] : List ℤ)[i]?).getD 0)
        (fun i => (([2994, 2994, 9150, 9150, 9150, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500, 17500] : List ℤ)[i]?).getD 0) := by
    let P (i : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64,
        96, 128, 256, 512] : List ℕ)[i]?).getD 0
    let p (i : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 2, 3, 1,
        1] : List ℕ)[i]?).getD 0
    let D (i : ℕ) : ℕ := (([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 32, 32, 128, 256] : List ℕ)[i]?).getD 0
    let K (i : ℕ) : ℕ := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0
    let g (i : ℕ) : ℕ := (([0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32, 35, 40, 45, 52, 57, 64, 71, 80, 100, 128,
        156, 192, 304, 448, 1024, 2304] : List ℕ)[i]?).getD 0
    let J (i : ℕ) : ℕ := (([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 209664, 174720, 147840,
        126720, 109824, 96096, 160160, 128128, 104832, 87360, 73920, 63360, 54912, 48048, 144144, 96096,
        68640, 51480, 120120, 60060, 90090, 45045] : List ℕ)[i]?).getD 0
    let l (i : ℕ) : ℤ := (([0, 0, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108,
        3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108, 3108] : List ℤ)[i]?).getD 0
    let r (i : ℕ) : ℤ := (([2994, 2994, 9150, 9150, 9150, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
        17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
        17500, 17500, 17500] : List ℤ)[i]?).getD 0
    let m (i : ℕ) : ℤ := (([262625, 262625, -92056, 0, 0, -66667, -66667, -66667, -66667, -66667, -43392, -66667, -66667, -66667,
        -66667, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000,
        100000, 100000, 100000, 100000, 100000] : List ℤ)[i]?).getD 0
    let b (i : ℕ) : ℤ := (([0, 0, 1121495040000, 768000000000, 768000000000, 1024001280000, 1024001280000, 1024001280000,
        1024001280000, 1024001280000, 666501120000, 1024001280000, 1024001280000, 1024001280000,
        1024001280000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000] : List ℤ)[i]?).getD 0
    let A (l j : ℕ) : ℝ := ((4 : ℝ) / 3 + (1 - 101 / 112 * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    change (∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000) → (∀ q < 31, ∀ lo hi s b : ℝ,
        ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
          ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
            (if q + 1 = 31 then (7 : ℝ) / 24 ≤ hi else Y (q + 1) ≤ hi))) →
        (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ 7 / 24 →
          lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
          s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
            (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
        s * Y q + b ≤ U q) → (∀ t < 24, S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
        ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
          (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) → S ≤ (11 : ℝ) / 400
    intro hBox hLift hCut
    have hFirst : P 0 = 1 := long_table_b_g_shared_aligned_knots_scales_and_doubles.1
    have hLast : P 31 = 512 := long_table_b_g_shared_aligned_knots_scales_and_doubles.2.1
    have hStrict : StrictMonoOn P (Set.Icc 0 31) := long_table_b_g_shared_aligned_knots_scales_and_doubles.2.2.1
    have hBlocks : ∀ q < 31, 1 ≤ p q ∧ 1 ≤ D q ∧ P q = p q * D q ∧ P (q + 1) = (p q + 1) * D q := by
      intro q hq
      obtain ⟨hp, _, hd, _, _, hStart, hEnd, _⟩ :=
        long_table_b_g_shared_aligned_knots_scales_and_doubles.2.2.2.1 q hq
      exact ⟨hp, hd, hStart, hEnd⟩
    have hIndex (t : ℕ) (ht : t < 24) : K t < 31 :=
      (long_table_b_g_shared_aligned_knots_scales_and_doubles.2.2.2.2 t ht).1
    have hG : ∀ i ≤ 31, g i = LongAudit.F (P i) (P i) := long_table_b_g_shared_knot_popcount_prefixes
    have hScale (q : ℕ) (hq : q < 31) : p q * P (q + 1) * J q = 23063040 :=
      (long_table_b_g_shared_aligned_knots_scales_and_doubles.2.2.2.1 q hq).2.2.2.2.2.2.2
    have hYLast : Y (31 - 1) ≤ (7 : ℝ) / 24 := by
      have hb := (hBox 30 (by omega)).2
      have hr : (r 30 : ℝ) / 60000 = 7 / 24 := by norm_num [r]
      exact hb.trans_eq hr
    let ds0 : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 17920000),
        (-65492, 1005957120000, 3065856, 17920000),
        (100000, -1536000000000, 0, 17920000),
        (262625, 0, 0, 3065856),
        (-164103, 2520619468800, 9369600, 17920000),
        (67464, -1036247040000, 9369600, 17920000),
        (47619, -731427840000, 9369600, 17920000)]
    let ds1 : List (ℤ × ℤ × ℤ × ℤ) := [(314813, -165888, 0, 1867776),
        (10351, -158991360000, 0, 17920000),
        (-92056, 1121495040000, 3182592, 9369600),
        (0, 768000000000, 2666496, 9873408),
        (-66667, 1024001280000, 3158016, 17920000),
        (-43392, 666501120000, 3182592, 17920000)]
    let descriptors := ds0 ++ ds1
    let idx (q : ℕ) : ℕ := (([3, 3, 9, 10, 10, 11, 11, 11, 11, 11, 12, 11, 11, 11, 11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] : List ℕ)[q]?).getD 0
    let descriptor (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (descriptors[idx q]?).getD (0, 0, 0, 17920000)
    let Enclosure := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
    let enclosure (q : ℕ) : Enclosure :=
      let (a, b, low, high) := descriptor q
      (a, b, low, high, l (if q < 15 then q else q - 1), if q < 15 then r q else if q + 1 = 31 then 17500 else r (q + 1))
    let enclosures : List Enclosure := [(262625, 0, 0, 3065856, 0, 2994),
        (262625, 0, 0, 3065856, 0, 2994),
        (-92056, 1121495040000, 3182592, 9369600, 3108, 9150),
        (0, 768000000000, 2666496, 9873408, 3108, 9150),
        (0, 768000000000, 2666496, 9873408, 3108, 9150),
        (-66667, 1024001280000, 3158016, 17920000, 3108, 17500),
        (-66667, 1024001280000, 3158016, 17920000, 3108, 17500),
        (-66667, 1024001280000, 3158016, 17920000, 3108, 17500),
        (-66667, 1024001280000, 3158016, 17920000, 3108, 17500),
        (-66667, 1024001280000, 3158016, 17920000, 3108, 17500),
        (-43392, 666501120000, 3182592, 17920000, 3108, 17500),
        (-66667, 1024001280000, 3158016, 17920000, 3108, 17500),
        (-66667, 1024001280000, 3158016, 17920000, 3108, 17500),
        (-66667, 1024001280000, 3158016, 17920000, 3108, 17500),
        (-66667, 1024001280000, 3158016, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500),
        (100000, -1536000000000, 0, 17920000, 3108, 17500)]
    let enclosureResult (u : Enclosure) : ℤ × ℤ × ℤ :=
      let (a, b, low, high, lq, rq) := u
      (a, b, max 0 (low - 1024 * lq) + max 0 (1024 * rq - high))
    have hEnclosures : (List.range 31).map enclosure = enclosures := by rfl
    have hAssignment : (List.range 31).map (fun q => enclosureResult (enclosure q)) =
        (List.range 31).map (fun q => (m q, b q, (0 : ℤ))) := by
      change (List.range 31).map (enclosureResult ∘ enclosure) = _
      rw [← List.map_map, hEnclosures]
      rfl
    have hSingleton : ∀ q < 31, q < 15 → P (q + 1) = P q + 1 := by
      have hSteps : (List.range 15).map (fun q => P (q + 1)) = (List.range 15).map (fun q => P q + 1) := by rfl
      intro q _ hq
      simpa [List.getElem?_map, List.getElem?_range, hq] using
        congrArg (fun xs : List ℕ => (xs[q]?).getD 0) hSteps
    have hU : ∀ q < 31, (m q : ℝ) / 100000 * Y q + (b q : ℝ) / 6144000000000 ≤ U q := by
      refine long_averaged_defect_of_signed_profile_lookup d 31 15 (by norm_num) P hSingleton
        (7 / 24) 17500 (by norm_num) (by norm_num) Y U hLift l r m b descriptors idx 0 17920000 hBox ?_ hAssignment
      intro a ha
      change a ∈ ds0 ++ ds1 at ha
      rcases List.mem_append.mp ha with hHere | hRest
      · exact long_first_two_g_trials_scalar_profile_bounds a hHere
      · exact long_g_scalar_profile_bounds_7_through_12 a hRest
    let pairs : List (ℕ × ℕ) := [(0, 37535904), (1, 5758872), (2, 15655304), (5, 2278108), (6, 6201144), (7, 1862973)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 37535904), (1, 2, 5758872), (2, 3, 15655304), (5, 6, 2278108), (6, 7, 6201144), (7, 8, 1862973)]
    let Block := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
    let blocks : List Block := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5), (4, 5, 5, 6, 5, 7),
        (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13), (8, 9, 9, 10, 13, 15), (9, 10,
        10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22), (12, 13, 13, 14, 22, 25),
        (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35), (16, 9, 18, 20, 35,
        40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57), (20, 13, 26,
        28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100), (24,
        5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192), (27, 2, 64, 96, 192,
        304), (28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let results : List (ℤ × ℤ × ℤ) := [(-114430848, 260928192, -37535904), (3274068672, -353070144, -49053648), (-2881408320, -544178880,
        -96019560), (22077652800, -6636490560, -96019560), (7916479200, -6355713840, -96019560),
        (19734571584, -4211470704, -109688208), (-25904328576, -8298744384, -153096216), (116928000000,
        -34351924800, -168000000), (55440000000, -33781352100, -168000000), (78960000000, -44487449900,
        -168000000), (-16128000000, -51747367680, -168000000), (161280000000, -59512417632, -168000000),
        (26544000000, -70193259612, -168000000), (67536000000, -21468900852, -168000000),
        (-112896000000, -26707580928, -168000000), (306432000000, 0, -168000000), (201600000000, 0,
        -168000000), (268800000000, 0, -168000000), (100800000000, 0, -168000000), (479808000000, 0,
        -168000000), (236544000000, 0, -168000000), (346752000000, 0, -168000000), (16128000000, 0,
        -168000000), (349440000000, 0, -168000000), (322560000000, 0, -168000000), (548352000000, 0,
        -168000000), (430080000000, 0, -168000000), (451584000000, 0, -168000000), (709632000000, 0,
        -168000000), (688128000000, 0, -168000000), (1634304000000, 0, -168000000)]
    let mix (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun entry => entry.2.2 * f entry.1 entry.2.1)).sum
    let cols (u : Block) : ℤ × ℤ × ℤ :=
      let (q, p, left, right, g, gNext) := u
      let N : ℤ := ((p * right : ℕ) : ℤ)
      (mix (fun k ell => (4 : ℤ) * (ell : ℤ) * N + 6 * (ell : ℤ) *
        (((p : ℤ) + 1) ^ 2 * (g : ℤ) - (p : ℤ) ^ 2 * (gNext : ℤ) - N * (if k ≤ q then 1 else 0))),
       mix (fun _ ell => 2 * ((p : ℤ) ^ 2 * (gNext : ℤ) * ((min ell (2 * ell - right) : ℕ) : ℤ) -
         ((p : ℤ) + 1) ^ 2 * (g : ℤ) * ((min ell (2 * ell - left) : ℕ) : ℤ))),
       mix (fun k ell => -(ell : ℤ) * (if k ≤ q then 1 else 0)))
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    have hBlockData : (List.range 31).map (fun q => (q, p q, P q, P (q + 1), g q, g (q + 1))) = blocks := by rfl
    have hResult : blocks.map cols = results := by rfl
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = 168000000 := by norm_num [cuts]
    let rowAt (q : ℕ) : ℤ × ℤ × ℤ := (results[q]?).getD (0, 0, 0)
    let signed (q : ℕ) : ℤ :=
      10000000 * (3696 * (rowAt q).1 + 9999 * (rowAt q).2.1) * (J q : ℤ) ^ 2 +
        25572298752000 * (J q : ℤ) * (rowAt q).2.2 * m q - (if q = 31 - 1 then 5897749490093260800 * 0 else 0)
    let Cfix : ℤ := 168000000 * (23998004110080000000000000 * ((4 : ℤ) + 21) * 28 - 1769324847027978240000000000 * 55) +
      3686093431308288000000 * 0 * 28 + 24972948000 * ((List.range 31).map (fun q => (rowAt q).2.2 * (J q : ℤ) * b q)).sum
    let EndpointInput := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
    let input (q : ℕ) : EndpointInput := ((rowAt q).1, (rowAt q).2.1, (rowAt q).2.2, J q, m q, b q)
    let inputs : List EndpointInput := [(-114430848, 260928192, -37535904, 11531520, 262625, 0), (3274068672, -353070144, -49053648, 3843840,
        262625, 0), (-2881408320, -544178880, -96019560, 1921920, -92056, 1121495040000), (22077652800,
        -6636490560, -96019560, 1153152, 0, 768000000000), (7916479200, -6355713840, -96019560, 768768,
        0, 768000000000), (19734571584, -4211470704, -109688208, 549120, -66667, 1024001280000),
        (-25904328576, -8298744384, -153096216, 411840, -66667, 1024001280000), (116928000000,
        -34351924800, -168000000, 320320, -66667, 1024001280000), (55440000000, -33781352100,
        -168000000, 256256, -66667, 1024001280000), (78960000000, -44487449900, -168000000, 209664,
        -66667, 1024001280000), (-16128000000, -51747367680, -168000000, 174720, -43392, 666501120000),
        (161280000000, -59512417632, -168000000, 147840, -66667, 1024001280000), (26544000000,
        -70193259612, -168000000, 126720, -66667, 1024001280000), (67536000000, -21468900852,
        -168000000, 109824, -66667, 1024001280000), (-112896000000, -26707580928, -168000000, 96096,
        -66667, 1024001280000), (306432000000, 0, -168000000, 160160, 100000, -1536000000000),
        (201600000000, 0, -168000000, 128128, 100000, -1536000000000), (268800000000, 0, -168000000,
        104832, 100000, -1536000000000), (100800000000, 0, -168000000, 87360, 100000, -1536000000000),
        (479808000000, 0, -168000000, 73920, 100000, -1536000000000), (236544000000, 0, -168000000,
        63360, 100000, -1536000000000), (346752000000, 0, -168000000, 54912, 100000, -1536000000000),
        (16128000000, 0, -168000000, 48048, 100000, -1536000000000), (349440000000, 0, -168000000,
        144144, 100000, -1536000000000), (322560000000, 0, -168000000, 96096, 100000, -1536000000000),
        (548352000000, 0, -168000000, 68640, 100000, -1536000000000), (430080000000, 0, -168000000,
        51480, 100000, -1536000000000), (451584000000, 0, -168000000, 120120, 100000, -1536000000000),
        (709632000000, 0, -168000000, 60060, 100000, -1536000000000), (688128000000, 0, -168000000,
        90090, 100000, -1536000000000), (1634304000000, 0, -168000000, 45045, 100000, -1536000000000)]
    let coeff (a : EndpointInput) : ℤ :=
      let (v, t, q, j, m, _b) := a
      10000000 * (3696 * v + 9999 * t) * j ^ 2 + 25572298752000 * j * q * m
    let fixedPart (a : EndpointInput) : ℤ :=
      let (_v, _t, q, j, _m, b) := a
      q * j * b
    let row : List ℤ := [5370490685678923284480000000, -403602656772048814080000000, -159935902221332131555678617600000,
        202665135384383178040934400000000, -202664073789474961253990400000000,
        195643181599166035915324784640000, -195642129843810307707544535040000,
        182734273771537318871040000000000, -13859640914887450755072000000000,
        -7204443095119821078528000000000, -143579692518084040458240000000000,
        42567325186828671516672000000000, -60656827321823491325952000000000,
        35669708623347373658603520000000, -35669487081609512374763520000000,
        221711693794246656000000000000000, 67278031220323123200000000000000,
        64144118421179596800000000000000, -9098456513642496000000000000000,
        65142795156848640000000000000000, 7876960434782208000000000000000,
        15053303460428513280000000000000, -19265981667637985280000000000000,
        206421232153264128000000000000000, 68807077384421376000000000000000,
        65998625246281728000000000000000, 20010221484244992000000000000000,
        189219462807158784000000000000000, 68807077384421376000000000000000,
        167717251124527104000000000000000, 103210616076632064000000000000000]
    have hInputs : (List.range 31).map input = inputs := by rfl
    have hLiteralRow : inputs.map coeff = row := by rfl
    have hRow : (List.range 31).map signed = row := by
      calc
        _ = (List.range 31).map (coeff ∘ input) := by
          apply List.map_congr_left
          intro q _
          simp only [signed, coeff, input, Function.comp_apply, mul_zero, ite_self, sub_zero]
        _ = inputs.map coeff := by rw [← List.map_map, hInputs]
        _ = row := hLiteralRow
    have hFixedMap : (List.range 31).map (fun q => (rowAt q).2.2 * (J q : ℤ) * b q) = inputs.map fixedPart := by
      change (List.range 31).map (fixedPart ∘ input) = _
      rw [← List.map_map, hInputs]
    have hFixed : Cfix = -22318787112200421252270981120000000000 := by
      dsimp only [Cfix]
      rw [hFixedMap]
      rfl
    let G (q : ℕ) : ℕ := (([0, 3, 5, 7, 13, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ)[q]?).getD 0
    let sumPrefix (p : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range p).map f).sum
    let prefixValue (q : ℕ) : ℤ := sumPrefix q (fun i => (row[i]?).getD 0)
    let groupSum (q : ℕ) : ℤ := prefixValue (G (q + 1)) - prefixValue (G q)
    let support (q : ℕ) : ℤ := max 0 (groupSum q) * r (G q) + min 0 (groupSum q) * l (G (q + 1) - 1)
    let discrepancy (q : ℕ) : ℤ := max 0 ((G q : ℤ) + 1 - (G (q + 1) : ℤ)) +
      sumPrefix (G (q + 1) - G q - 1) (fun u =>
        max 0 (max 0 (groupSum q) - (prefixValue (G q + 1 + u) - prefixValue (G q))))
    have hZero : sumPrefix 18 discrepancy + max 0 (-22318787112200421252270981120000000000 + sumPrefix 18 support) = 0 := by
      change ((List.range 18).map discrepancy).sum + max 0 (-22318787112200421252270981120000000000 + ((List.range 18).map support).sum) = 0
      have hDiscrepancy : (List.range 18).map discrepancy = List.replicate 18 0 := by rfl
      have hSupport : (List.range 18).map support = [-497065347015906422309195140300800000, 9713593410183600537600000000000,
        18405718725243636154368000000000, 17414397895768473600000000000000,
        3876980412572467200000000000000, 3879954641399316480000000000000000000,
        1177365546355654656000000000000000000, 963299083381899264000000000000000000,
        1139998915244851200000000000000000000, 64124938982522880000000000000000000,
        3612371562682122240000000000000000000, 1204123854227374080000000000000000000,
        1154975941809930240000000000000000000, 350178875974287360000000000000000000,
        3311340599125278720000000000000000000, 1204123854227374080000000000000000000,
        2935051894679224320000000000000000000, 1806185781341061120000000000000000000] := by rfl
      rw [hDiscrepancy, hSupport]
      rfl
    have hRaw : ∀ entry ∈ pairs, K entry.1 < 31 ∧
        S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
          ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
            (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have ht : entry.1 < 24 := by
        simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hEntry
        rcases hEntry with h | h | h | h | h | h <;> rw [h] <;> norm_num
      exact ⟨hIndex _ ht, hCut _ ht⟩
    have hScore := long_analytical_mixed_aligned_score_of_grouped_endpoints
      4 31 (by norm_num) P p D g K J hFirst hLast hStrict hBlocks hG hScale
      pairs (by norm_num [pairs]) Y U S (7 / 24) (101 / 112) 0 hMono hYLast m b l r hU hBox
      168000000 55 0 28 9999 28 9999 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      cuts blocks results hCutData hBlockData 18 18 G G row row (-22318787112200421252270981120000000000) (-22318787112200421252270981120000000000)
      (by rfl) (by rfl) (by rfl) (by rfl) hWData
      (by simpa only [Nat.cast_ofNat] using hRaw) hResult hRow hFixed hZero hRow hFixed hZero
    linarith only [hScore]
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_b_second_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_second_trial_compressed_score

#print axioms Frankl.Literature.long_analytical_table_b_fourth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_fourth_trial_compressed_score

#print axioms Frankl.Literature.longcert_scan_getd_some_extracts_cell
#check Frankl.Literature.longcert_scan_getd_some_extracts_cell

#print axioms Frankl.Literature.long_analytical_table_b_sixth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_sixth_trial_compressed_score

#print axioms Frankl.Literature.long_analytical_table_g_trial_4_score_bound
#check Frankl.Literature.long_analytical_table_g_trial_4_score_bound
