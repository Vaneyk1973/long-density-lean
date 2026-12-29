import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_g_r0_j13 (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ) :
      (fun (P K : ℕ → ℕ) (l r : ℕ → ℤ) =>
        (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
        (∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1)) →
          (∀ q < 31, ∀ lo hi s b : ℝ,
    ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
      ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
        (if q + 1 = 31 then (7 / 24 : ℝ) ≤ hi else Y (q + 1) ≤ hi))) →
    (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ (7 / 24 : ℝ) →
      lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
      s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
        (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
    s * Y q + b ≤ U q) →
        (∀ t < 24, S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24 : ℝ) / 512 +
          ∑ q ∈ Finset.range 31, ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
          (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) →
        (∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000) → S ≤ 11 / 400)
        (fun l j => ((4 : ℝ) / 3 + (1 - (101 / 112 : ℝ) * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
            (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
        (fun q => 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
      (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,30,32,40,48,56,64,96,128,256,512] : List ℕ)[i]?).getD 0) (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,30] : List ℕ)[i]?).getD 0)
      (fun i : ℕ => (([0,0,0,0,0,690,690,690,3084,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([498,1524,2604,2604,2604,2604,9642,9642,9642,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500] : List ℤ)[i]?).getD 0) := by
    intro hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,30,32,40,48,56,64,96,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,8,9,10,11,12,13,14,15,4,5,6,7,2,3,1,1] : List ℕ)[i]?).getD 0)
    let D := (fun i : ℕ => (([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,8,8,8,8,32,32,128,256] : List ℕ)[i]?).getD 0)
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,17,20,22,25,28,32,35,40,45,52,57,64,71,80,100,128,156,192,304,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,209664,174720,147840,126720,109824,96096,160160,128128,104832,87360,73920,63360,54912,48048,144144,96096,68640,51480,120120,60060,90090,45045] : List ℕ)[i]?).getD 0)
    let K := (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,30] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,0,0,0,690,690,690,3084,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([498,1524,2604,2604,2604,2604,9642,9642,9642,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([500000,361516,288018,288018,288018,257202,62335,99082,0,-97619,-97619,-97619,-97619,-97619,-97619,-97619,-97619,-97619,-97619,-97619,-97619,-97619,-97619,100000,100000,100000,100000,100000,100000,100000,100000] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([0,-393216,0,0,0,82171895808,289267200000,7050240000,768000000000,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000] : List ℤ)[i]?).getD 0)
    have hFirst : P 0 = 1 := long_table_b_g_shared_aligned_knots_scales_and_doubles.1
    have hLast : P 31 = 512 := long_table_b_g_shared_aligned_knots_scales_and_doubles.2.1
    have hMono : StrictMonoOn P (Set.Icc 0 31) := long_table_b_g_shared_aligned_knots_scales_and_doubles.2.2.1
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
    have hSingleton : ∀ q < 31, q < 15 → P (q + 1) = P q + 1 := by
      have hPrefix : (List.range 15).map (fun q => P (q + 1)) =
          (List.range 15).map (fun q => P q + 1) := by rfl
      intro q _ hq
      simpa [List.getElem?_map, List.getElem?_range, hq] using
        congrArg (fun values : List ℕ => (values[q]?).getD 0) hPrefix
    let Profile := ℤ × ℤ × List ℤ × List ℕ × List ℕ
    let pieces (k : List ℕ) : ℕ := (k.length - 1) + 1
    let xAt (X : List ℤ) (t : ℕ) : ℤ := (X[t]?).getD 0
    let nAt (xs : List ℕ) (t : ℕ) : ℕ := (xs[t]?).getD 0
    let residual (m b : ℤ) (X : ℕ → ℤ) (K I : ℕ → ℕ) (t : ℕ) : ℤ :=
      let D := (2 : ℤ) ^ K t
      let J := (2 : ℤ) ^ I t
      let w (u : ℤ) := if K t = 0 then u else |D * u - 61440000|
      let line (u : ℤ) := if K t = 0 then m * u + b else
        D * (m * u + b) - 100000 * (((K t : ℤ) - 2) * D * u + 2 * max 0 (61440000 - D * u))
      let tests (u : ℤ) := max 0 (J * w u - 61440000) +
        max 0 (J * line u - 100000 * min (J * (I t : ℤ) * w u) (61440000 + J * ((I t : ℤ) - 3) * w u))
      let side := if K t = 0 then 0 else
        min (max 0 (2 * 61440000 - 3 * (D * X t)) + max 0 (D * X (t + 1) - 61440000))
          (max 0 (61440000 - D * X t) + max 0 (3 * (D * X (t + 1)) - 4 * 61440000))
      tests (X t) + tests (X (t + 1)) + side
    let piece (entry : Profile) (t : ℕ) : ℤ :=
      let (m, b, X, k, i) := entry
      residual m b (xAt X) (nAt k) (nAt i) t
    let error (entry : Profile) : ℤ := ((List.range (pieces entry.2.2.2.1)).map (piece entry)).sum
    let pf0 : Profile := (500000,0,[0,509952],[0],[5])
    let pf1 : Profile := (361516,-393216,[0,1440000,1560576],[0,5],[4,1])
    let pf2 : Profile := (288018,0,[0,2666496],[0],[3])
    let pf3 : Profile := (257202,82171895808,[706560,1920000,2666496],[0,0],[4,3])
    let pf4 : Profile := (62335,289267200000,[706560,1920000,7680000,9873408],[0,0,0],[5,3,1])
    let pf5 : Profile := (99082,7050240000,[706560,7680000,9873408],[0,0],[2,1])
    let pf6 : Profile := (0,768000000000,[2666496,7680000,9873408],[0,0],[3,1])
    let pf7 : Profile := (-97619,1499427840000,[5038080,15360000,17920000],[0,0],[2,0])
    let pf8 : Profile := (100000,-1536000000000,[0,15360000,17920000],[0,2],[0,1])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(500000,0,0,509952),(361516,-393216,0,1560576),(288018,0,0,2666496),(257202,82171895808,706560,2666496),(62335,289267200000,706560,9873408),(99082,7050240000,706560,9873408),(0,768000000000,2666496,9873408),(-97619,1499427840000,5038080,17920000),(100000,-1536000000000,0,17920000)]
    have hTest0 : error pf0 = 0 := by
      change piece pf0 0 + (0) = 0
      norm_num [piece, pf0, residual, xAt, nAt, abs, max_def, min_def]
    have hTest1 : error pf1 = 0 := by
      change piece pf1 0 + (piece pf1 1 + (0)) = 0
      norm_num [piece, pf1, residual, xAt, nAt, abs, max_def, min_def]
    have hTest2 : error pf2 = 0 := by
      change piece pf2 0 + (0) = 0
      norm_num [piece, pf2, residual, xAt, nAt, abs, max_def, min_def]
    have hTest3 : error pf3 = 0 := by
      change piece pf3 0 + (piece pf3 1 + (0)) = 0
      norm_num [piece, pf3, residual, xAt, nAt, abs, max_def, min_def]
    have hTest4 : error pf4 = 0 := by
      change piece pf4 0 + (piece pf4 1 + (piece pf4 2 + (0))) = 0
      norm_num [piece, pf4, residual, xAt, nAt, abs, max_def, min_def]
    have hTest5 : error pf5 = 0 := by
      change piece pf5 0 + (piece pf5 1 + (0)) = 0
      norm_num [piece, pf5, residual, xAt, nAt, abs, max_def, min_def]
    have hTest6 : error pf6 = 0 := by
      change piece pf6 0 + (piece pf6 1 + (0)) = 0
      norm_num [piece, pf6, residual, xAt, nAt, abs, max_def, min_def]
    have hTest7 : error pf7 = 0 := by
      change piece pf7 0 + (piece pf7 1 + (0)) = 0
      norm_num [piece, pf7, residual, xAt, nAt, abs, max_def, min_def]
    have hTest8 : error pf8 = 0 := by
      change piece pf8 0 + (piece pf8 1 + (0)) = 0
      norm_num [piece, pf8, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,2,2,2,3,4,5,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,17920000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 15 then q else q - 1)) +
      max 0 (1024 * (if q < 15 then r q else if q + 1 = 31 then 17500 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 31).map check = (List.range 31).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 31, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 31 15 (by norm_num) P hSingleton (7 / 24 : ℝ) 17500
        (by norm_num) (by norm_num) Y U hLift l r m b ds idx 0 17920000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,8753304),(1,1927856),(6,921120),(7,1406671),(15,1605611)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,8753304),(1,2,1927856),(6,7,921120),(7,8,1406671),(15,16,1605611)]
    let W : ℤ := 56000000
    let kappa : ℤ := 0
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by rfl
    let A (l j : ℕ) : ℝ := ((4 : ℝ) / 3 + (1 - (101 / 112 : ℝ) * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
            (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let Hq (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    let cutScore (t : ℕ) : ℝ := ((4 : ℝ) / 3 + 7) * (7 / 24 : ℝ) / 512 +
      ∑ q ∈ Finset.range 31, ((A (P t) (P q) - A (P t) (P (q + 1))) * Y q -
        (if t ≤ q then (1 : ℝ) else 0) * Hq q * U q)
    have hCuts : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ cutScore (K entry.1) := by
      intro entry hEntry
      have he : entry = (0,8753304) ∨ entry = (1,1927856) ∨ entry = (6,921120) ∨ entry = (7,1406671) ∨ entry = (15,1605611) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact ⟨hIndex 0 (by norm_num), hRaw 0 (by norm_num)⟩
      · exact ⟨hIndex 1 (by norm_num), hRaw 1 (by norm_num)⟩
      · exact ⟨hIndex 6 (by norm_num), hRaw 6 (by norm_num)⟩
      · exact ⟨hIndex 7 (by norm_num), hRaw 7 (by norm_num)⟩
      · exact ⟨hIndex 15 (by norm_num), hRaw 15 (by norm_num)⟩
    let Block := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
    let rowV (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (k ell : ℕ) : ℤ :=
      let (q, a, _, right, g, gNext) := row
      4 * (ell : ℤ) * ((a * right : ℕ) : ℤ) + 6 * (ell : ℤ) *
        (((a : ℤ) + 1) ^ 2 * (g : ℤ) - (a : ℤ) ^ 2 * (gNext : ℤ) -
          ((a * right : ℕ) : ℤ) * (if k ≤ q then (1 : ℤ) else 0))
    let rowT (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (_ ell : ℕ) : ℤ :=
      let (_, a, left, right, g, gNext) := row
      2 * ((a : ℤ) ^ 2 * (gNext : ℤ) * ((min ell (2 * ell - right) : ℕ) : ℤ) -
        ((a : ℤ) + 1) ^ 2 * (g : ℤ) * ((min ell (2 * ell - left) : ℕ) : ℤ))
    let rowQ (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (k ell : ℕ) : ℤ :=
      -(ell : ℤ) * (if k ≤ row.1 then (1 : ℤ) else 0)
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let rowTriple (row : Block) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let blocks : List Block := [(0,1,1,2,0,1),(1,2,2,3,1,2),(2,3,3,4,2,4),(3,4,4,5,4,5),(4,5,5,6,5,7),(5,6,6,7,7,9),(6,7,7,8,9,12),(7,8,8,9,12,13),(8,9,9,10,13,15),(9,10,10,11,15,17),(10,11,11,12,17,20),(11,12,12,13,20,22),(12,13,13,14,22,25),(13,14,14,15,25,28),(14,15,15,16,28,32),(15,8,16,18,32,35),(16,9,18,20,35,40),(17,10,20,22,40,45),(18,11,22,24,45,52),(19,12,24,26,52,57),(20,13,26,28,57,64),(21,14,28,30,64,71),(22,15,30,32,71,80),(23,4,32,40,80,100),(24,5,40,48,100,128),(25,6,48,56,128,156),(26,7,56,64,156,192),(27,2,64,96,192,304),(28,3,96,128,304,448),(29,1,128,256,448,1024),(30,1,256,512,1024,2304)]
    let results : List (ℤ × ℤ × ℤ) := [(6960352,94493392,-8753304),(1226075424,-125339088,-12609016),(436150848,223745088,-12609016),(9686918080,-1735639360,-12609016),(6130377120,-433909840,-12609016),(12614527968,-1648857392,-12609016),(2108896384,-41853504,-19056856),(50073983232,-15765006144,-30310224),(32352479040,-12480684540,-30310224),(43275252160,-16611774260,-30310224),(14970302592,-13253751936,-30310224),(77805630336,-28808172576,-30310224),(36901235392,-25034412116,-30310224),(54881117760,-23249475228,-30310224),(-638722560,-18521889792,-30310224),(102144000000,-32471876864,-56000000),(67200000000,-32497566640,-56000000),(89600000000,-42002783760,-56000000),(33600000000,-46447115008,-56000000),(159936000000,-67615490432,-56000000),(78848000000,-76324324496,-56000000),(115584000000,-95591656496,-56000000),(5376000000,-116734342144,-56000000),(116480000000,0,-56000000),(107520000000,0,-56000000),(182784000000,0,-56000000),(143360000000,0,-56000000),(150528000000,0,-56000000),(236544000000,0,-56000000),(229376000000,0,-56000000),(544768000000,0,-56000000)]
    have hBlockData : (List.range 31).map (fun q => (q, p q, P q, P (q + 1), g q, g (q + 1))) = blocks := by rfl
    have hResults : blocks.map rowTriple = results := by rfl
    let rowAt (q : ℕ) : ℤ × ℤ × ℤ := (results[q]?).getD (0, 0, 0)
    let Cfix (H : ℤ) : ℤ :=
      W * (23998004110080000000000000 * (4 + 21) * H -
        1769324847027978240000000000 * 55) + 3686093431308288000000 * kappa * H +
        24972948000 * ((List.range 31).map (fun i => (rowAt i).2.2 * (J i : ℤ) * b i)).sum
    let dRow (C : ℤ) (i : ℕ) : ℤ :=
      10000000 * (3696 * (rowAt i).1 + C * (rowAt i).2.1) * (J i : ℤ) ^ 2 +
        25572298752000 * (J i : ℤ) * (rowAt i).2.2 * m i -
        (if i = 31 - 1 then 5897749490093260800 * kappa else 0)
    let sumPrefix (k : ℕ) (f : ℕ → ℤ) := ((List.range k).map f).sum
    let blockSum (row : List ℤ) (G : ℕ → ℕ) (j : ℕ) :=
      let d (i : ℕ) := (row[i]?).getD 0
      sumPrefix (G (j + 1)) d - sumPrefix (G j) d
    let support (row : List ℤ) (G : ℕ → ℕ) (j : ℕ) :=
      max 0 (blockSum row G j) * r (G j) + min 0 (blockSum row G j) * l (G (j + 1) - 1)
    let discrepancy (row : List ℤ) (G : ℕ → ℕ) (j : ℕ) :=
      let d (i : ℕ) := (row[i]?).getD 0
      max 0 ((G j : ℤ) + 1 - (G (j + 1) : ℤ)) +
        sumPrefix (G (j + 1) - G j - 1) (fun u =>
          max 0 (max 0 (blockSum row G j) - (sumPrefix (G j + 1 + u) d - sumPrefix (G j) d)))
    let Entry := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
    let input (i : ℕ) : Entry := ((rowAt i).1, (rowAt i).2.1, (rowAt i).2.2, J i, m i, if i = 31 - 1 then 5897749490093260800 * kappa else 0)
    let inputs : List Entry := [(6960352,94493392,-8753304,11531520,500000,0),(1226075424,-125339088,-12609016,3843840,361516,0),(436150848,223745088,-12609016,1921920,288018,0),(9686918080,-1735639360,-12609016,1153152,288018,0),(6130377120,-433909840,-12609016,768768,288018,0),(12614527968,-1648857392,-12609016,549120,257202,0),(2108896384,-41853504,-19056856,411840,62335,0),(50073983232,-15765006144,-30310224,320320,99082,0),(32352479040,-12480684540,-30310224,256256,0,0),(43275252160,-16611774260,-30310224,209664,-97619,0),(14970302592,-13253751936,-30310224,174720,-97619,0),(77805630336,-28808172576,-30310224,147840,-97619,0),(36901235392,-25034412116,-30310224,126720,-97619,0),(54881117760,-23249475228,-30310224,109824,-97619,0),(-638722560,-18521889792,-30310224,96096,-97619,0),(102144000000,-32471876864,-56000000,160160,-97619,0),(67200000000,-32497566640,-56000000,128128,-97619,0),(89600000000,-42002783760,-56000000,104832,-97619,0),(33600000000,-46447115008,-56000000,87360,-97619,0),(159936000000,-67615490432,-56000000,73920,-97619,0),(78848000000,-76324324496,-56000000,63360,-97619,0),(115584000000,-95591656496,-56000000,54912,-97619,0),(5376000000,-116734342144,-56000000,48048,-97619,0),(116480000000,0,-56000000,144144,100000,0),(107520000000,0,-56000000,96096,100000,0),(182784000000,0,-56000000,68640,100000,0),(143360000000,0,-56000000,51480,100000,0),(150528000000,0,-56000000,120120,100000,0),(236544000000,0,-56000000,60060,100000,0),(229376000000,0,-56000000,90090,100000,0),(544768000000,0,-56000000,45045,100000,0)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 31).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,3,4,5,7,15,23,24,25,26,27,28,29,30,31] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-1941342540489031680000000000,36305804226617278044485713920000,-36304370424738741471852625920000,138224552075113853414642024448000,36872616700672117000353349632000,45331081495019663386812088320000,-122941978323932204236800000,3553759666465708710014484480000,-3427563344749804663603200000000,13158134855621082993464967168000,-10344946185822877558096527360000,11080633115093056733923246080000,-8706942753295812399055503360000,4735925182850358139932377088000,-10049144761620639438285570048000,35943169541857932017664000000000,5341019877216489347481600000000,4893446967487577417318400000000,-13753758814322539364352000000000,5691093390051238084608000000000,-10080720773865055125504000000000,-8263269084412016929013760000000,-19771123632959636035338240000000,68807077384421376000000000000000,22935692461473792000000000000000,21999541748760576000000000000000,6670073828081664000000000000000,63073154269052928000000000000000,22935692461473792000000000000000,55905750374842368000000000000000,34403538692210688000000000000000]
    have hFixed0 : Cfix 28 = -5771873242066670604953302975119360000 := by rfl
    have hLiteral0 : inputs.map (coeff 9999) = row0 := by rfl
    have hRow0 : (List.range 31).map (dRow 9999) = row0 := by
      change (List.range 31).map (coeff 9999 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 15).map (discrepancy row0 G0)).sum +
        max 0 (-5771873242066670604953302975119360000 + ((List.range 15).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 15).map (discrepancy row0 G0) = List.replicate 15 0 := by rfl
      have hs : (List.range 15).map (support row0 G0) = [0,2185114062889736692826112000000,359936733603596474291727831662592000,96016293888550192668920122441728000,118041816072119647939798845358080000,-709589257923209992171683840000,-701242414372088709120000000000,1204123854227374080000000000000000000,401374618075791360000000000000000000,384991980603310080000000000000000000,116726291991429120000000000000000000,1103780199708426240000000000000000000,401374618075791360000000000000000000,978350631559741440000000000000000000,602061927113687040000000000000000000] := by rfl
      rw [hd, hs] <;> rfl
    have hLastY : Y (31 - 1) ≤ (7 : ℝ) / 24 := (hBox 30 (by omega)).2.trans (by norm_num [r])
    have hBound := long_analytical_mixed_aligned_score_of_grouped_endpoints
      4 31 (by norm_num) P p D g K J hFirst hLast hMono hBlocks hG hScale
      pairs hPositive Y U S (7 / 24 : ℝ) (101 / 112 : ℝ) 0 hY hLastY
      m b l r hU hBox W 55 kappa 28 9999 28 9999 (by norm_num [kappa])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      cuts blocks results hCutData hBlockData
      15 15 G0 G0 row0 row0 (-5771873242066670604953302975119360000) (-5771873242066670604953302975119360000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow0 hFixed0 hZero0
    linarith only [hBound]
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_g_r0_j13
#check Frankl.Literature.long_auto_g_r0_j13
