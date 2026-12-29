import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_g_r0_j14 (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ) :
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
      (fun i : ℕ => (([0,0,1176,1176,1176,2604,2604,2604,3084,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([498,1524,3108,4884,4884,9642,9642,9642,9642,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500] : List ℤ)[i]?).getD 0) := by
    intro hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,30,32,40,48,56,64,96,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,8,9,10,11,12,13,14,15,4,5,6,7,2,3,1,1] : List ℕ)[i]?).getD 0)
    let D := (fun i : ℕ => (([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,8,8,8,8,32,32,128,256] : List ℕ)[i]?).getD 0)
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,17,20,22,25,28,32,35,40,45,52,57,64,71,80,100,128,156,192,304,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,209664,174720,147840,126720,109824,96096,160160,128128,104832,87360,73920,63360,54912,48048,144144,96096,68640,51480,120120,60060,90090,45045] : List ℕ)[i]?).getD 0)
    let K := (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,30] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,1176,1176,1176,2604,2604,2604,3084,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920,4920] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([498,1524,3108,4884,4884,9642,9642,9642,9642,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500,17500] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([500000,361516,131760,108625,108625,0,0,100000,100000,-97619,-97619,-97619,-97619,-97619,-97619,100000,22673,0,0,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([0,-393216,323020800000,350880000000,350880000000,768000000000,768000000000,0,0,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,1499427840000,-1536000000000,-348257280000,0,0,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000] : List ℤ)[i]?).getD 0)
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
    let pf2 : Profile := (131760,323020800000,[1204224,1920000,3182592],[0,0],[4,3])
    let pf3 : Profile := (108625,350880000000,[1204224,3840000,5001216],[0,0],[4,2])
    let pf4 : Profile := (0,768000000000,[2666496,7680000,9873408],[0,0],[3,1])
    let pf5 : Profile := (100000,0,[0,9873408],[0],[1])
    let pf6 : Profile := (-97619,1499427840000,[5038080,15360000,17920000],[0,0],[2,0])
    let pf7 : Profile := (100000,-1536000000000,[0,15360000,17920000],[0,2],[0,1])
    let pf8 : Profile := (22673,-348257280000,[5038080,15360000,17920000],[0,2],[0,1])
    let pf9 : Profile := (0,0,[0,17920000],[0],[0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(500000,0,0,509952),(361516,-393216,0,1560576),(131760,323020800000,1204224,3182592),(108625,350880000000,1204224,5001216),(0,768000000000,2666496,9873408),(100000,0,0,9873408),(-97619,1499427840000,5038080,17920000),(100000,-1536000000000,0,17920000),(22673,-348257280000,5038080,17920000),(0,0,0,17920000)]
    have hTest0 : error pf0 = 0 := by
      change piece pf0 0 + (0) = 0
      norm_num [piece, pf0, residual, xAt, nAt, abs, max_def, min_def]
    have hTest1 : error pf1 = 0 := by
      change piece pf1 0 + (piece pf1 1 + (0)) = 0
      norm_num [piece, pf1, residual, xAt, nAt, abs, max_def, min_def]
    have hTest2 : error pf2 = 0 := by
      change piece pf2 0 + (piece pf2 1 + (0)) = 0
      norm_num [piece, pf2, residual, xAt, nAt, abs, max_def, min_def]
    have hTest3 : error pf3 = 0 := by
      change piece pf3 0 + (piece pf3 1 + (0)) = 0
      norm_num [piece, pf3, residual, xAt, nAt, abs, max_def, min_def]
    have hTest4 : error pf4 = 0 := by
      change piece pf4 0 + (piece pf4 1 + (0)) = 0
      norm_num [piece, pf4, residual, xAt, nAt, abs, max_def, min_def]
    have hTest5 : error pf5 = 0 := by
      change piece pf5 0 + (0) = 0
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
    have hTest9 : error pf9 = 0 := by
      change piece pf9 0 + (0) = 0
      norm_num [piece, pf9, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8, hTest9] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,2,3,3,4,4,5,5,6,6,6,6,6,6,7,8,9,9,7,7,7,7,7,7,7,7,7,7,7,7] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,17920000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 15 then q else q - 1)) +
      max 0 (1024 * (if q < 15 then r q else if q + 1 = 31 then 17500 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 31).map check = (List.range 31).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 31, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 31 15 (by norm_num) P hSingleton (7 / 24 : ℝ) 17500
        (by norm_num) (by norm_num) Y U hLift l r m b ds idx 0 17920000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,32824890),(1,8245335),(2,13027140),(5,1550990),(6,6578670),(9,1325793),(11,63910),(13,3730110)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,32824890),(1,2,8245335),(2,3,13027140),(5,6,1550990),(6,7,6578670),(9,10,1325793),(11,12,63910),(13,14,3730110)]
    let W : ℤ := 210000000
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
      have he : entry = (0,32824890) ∨ entry = (1,8245335) ∨ entry = (2,13027140) ∨ entry = (5,1550990) ∨ entry = (6,6578670) ∨ entry = (9,1325793) ∨ entry = (11,63910) ∨ entry = (13,3730110) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hIndex 0 (by norm_num), hRaw 0 (by norm_num)⟩
      · exact ⟨hIndex 1 (by norm_num), hRaw 1 (by norm_num)⟩
      · exact ⟨hIndex 2 (by norm_num), hRaw 2 (by norm_num)⟩
      · exact ⟨hIndex 5 (by norm_num), hRaw 5 (by norm_num)⟩
      · exact ⟨hIndex 6 (by norm_num), hRaw 6 (by norm_num)⟩
      · exact ⟨hIndex 9 (by norm_num), hRaw 9 (by norm_num)⟩
      · exact ⟨hIndex 11 (by norm_num), hRaw 11 (by norm_num)⟩
      · exact ⟨hIndex 13 (by norm_num), hRaw 13 (by norm_num)⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(26101320,354350220,-32824890),(4524639840,-486275580,-49315560),(-1324582560,-180180000,-88396980),(31392362400,-7990634400,-88396980),(15588543600,-5905800600,-88396980),(34598864160,-5625956280,-97702920),(-16381212960,-6679231440,-143753610),(174778440480,-44866017840,-143753610),(105073050600,-37399834500,-143753610),(133672383600,-54151041700,-157011540),(21806860320,-50592017952,-157011540),(250479361440,-83030520384,-157778460),(90205921680,-79301128004,-157778460),(84420000000,-72858486540,-210000000),(-141120000000,-70160789760,-210000000),(383040000000,-81478867968,-210000000),(252000000000,-87327572400,-210000000),(336000000000,-88757993600,-210000000),(126000000000,-103951083840,-210000000),(599760000000,-139774681920,-210000000),(295680000000,-166691155680,-210000000),(433440000000,0,-210000000),(20160000000,0,-210000000),(436800000000,0,-210000000),(403200000000,0,-210000000),(685440000000,0,-210000000),(537600000000,0,-210000000),(564480000000,0,-210000000),(887040000000,0,-210000000),(860160000000,0,-210000000),(2042880000000,0,-210000000)]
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
    let inputs : List Entry := [(26101320,354350220,-32824890,11531520,500000,0),(4524639840,-486275580,-49315560,3843840,361516,0),(-1324582560,-180180000,-88396980,1921920,131760,0),(31392362400,-7990634400,-88396980,1153152,108625,0),(15588543600,-5905800600,-88396980,768768,108625,0),(34598864160,-5625956280,-97702920,549120,0,0),(-16381212960,-6679231440,-143753610,411840,0,0),(174778440480,-44866017840,-143753610,320320,100000,0),(105073050600,-37399834500,-143753610,256256,100000,0),(133672383600,-54151041700,-157011540,209664,-97619,0),(21806860320,-50592017952,-157011540,174720,-97619,0),(250479361440,-83030520384,-157778460,147840,-97619,0),(90205921680,-79301128004,-157778460,126720,-97619,0),(84420000000,-72858486540,-210000000,109824,-97619,0),(-141120000000,-70160789760,-210000000,96096,-97619,0),(383040000000,-81478867968,-210000000,160160,100000,0),(252000000000,-87327572400,-210000000,128128,22673,0),(336000000000,-88757993600,-210000000,104832,0,0),(126000000000,-103951083840,-210000000,87360,0,0),(599760000000,-139774681920,-210000000,73920,100000,0),(295680000000,-166691155680,-210000000,63360,100000,0),(433440000000,0,-210000000,54912,100000,0),(20160000000,0,-210000000,48048,100000,0),(436800000000,0,-210000000,144144,100000,0),(403200000000,0,-210000000,96096,100000,0),(685440000000,0,-210000000,68640,100000,0),(537600000000,0,-210000000,51480,100000,0),(564480000000,0,-210000000,120120,100000,0),(887040000000,0,-210000000,60060,100000,0),(860160000000,0,-210000000,90090,100000,0),(2042880000000,0,-210000000,45045,100000,0)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 31).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,2,3,5,7,9,11,15,23,24,25,26,27,28,29,30,31] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-7280034526833868800000000000,-8077602917711154040012800000,-819817323247996221634117632000000,197258556295852505467453440000000,-197261502836071712269271040000000,215968221412237594460160000000000,-215968210661131753144320000000000,84753826287984188375040000000000,-84753653963116274712576000000000,61340815033096369149868769280000,-61340646472860250838768025600000,79113542709924250451391283200000,-23880195675037965624960614400000,7338400747081656002150400000000,-62571458428969642190438400000000,68157235183068959735808000000000,-6045468553170829246464000000000,38943801731522417393664000000000,-43784293090084954767360000000000,5060919415470830714880000000000,-57065098746347439390720000000000,18816629325535641600000000000000,-24082477084547481600000000000000,258026540191580160000000000000000,86008846730526720000000000000000,82498281557852160000000000000000,25012776855306240000000000000000,236524328508948480000000000000000,86008846730526720000000000000000,209646563905658880000000000000000,129013270095790080000000000000000]
    have hFixed0 : Cfix 28 = -18530793157385239314598849727692800000 := by rfl
    have hLiteral0 : inputs.map (coeff 9999) = row0 := by rfl
    have hRow0 : (List.range 31).map (dRow 9999) = row0 := by
      change (List.range 31).map (coeff 9999 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 17).map (discrepancy row0 G0)).sum +
        max 0 (-18530793157385239314598849727692800000 + ((List.range 17).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 17).map (discrepancy row0 G0) = List.replicate 17 0 := by rfl
      have hs : (List.range 17).map (support row0 G0) = [0,0,-964105172139643556641722335232000000,-3465131297787198937497600000000,103662162521967329280000000000,1661556376423533477888000000000,2949804132070444263014400000000,5063677470226167496704000000000,21843175325027696640000000000000,4515464453352652800000000000000000000,1505154817784217600000000000000000000,1443719927262412800000000000000000000,437723594967859200000000000000000000,4139175748906598400000000000000000000,1505154817784217600000000000000000000,3668814868349030400000000000000000000,2257732226676326400000000000000000000] := by rfl
      rw [hd, hs] <;> rfl
    have hLastY : Y (31 - 1) ≤ (7 : ℝ) / 24 := (hBox 30 (by omega)).2.trans (by norm_num [r])
    have hBound := long_analytical_mixed_aligned_score_of_grouped_endpoints
      4 31 (by norm_num) P p D g K J hFirst hLast hMono hBlocks hG hScale
      pairs hPositive Y U S (7 / 24 : ℝ) (101 / 112 : ℝ) 0 hY hLastY
      m b l r hU hBox W 55 kappa 28 9999 28 9999 (by norm_num [kappa])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      cuts blocks results hCutData hBlockData
      17 17 G0 G0 row0 row0 (-18530793157385239314598849727692800000) (-18530793157385239314598849727692800000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow0 hFixed0 hZero0
    linarith only [hBound]
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_g_r0_j14
#check Frankl.Literature.long_auto_g_r0_j14
