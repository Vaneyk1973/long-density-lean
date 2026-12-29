import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_b_r0_j29 (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 1 / 3)
      (hc : c = 2 / 3 + (128 / 33 : ℝ) * (h - 1 / 4))
      (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ) :
      (fun (P K : ℕ → ℕ) (l r : ℕ → ℤ) =>
        (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
        (∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) →
        (∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1)) →
          (∀ q < 31, ∀ lo hi s b : ℝ,
    ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
      ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
        (if q + 1 = 31 then h ≤ hi else Y (q + 1) ≤ hi))) →
    (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
      lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
      s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
        (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
    s * Y q + b ≤ U q) →
        (∀ t < 24, S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
          ∑ q ∈ Finset.range 31, ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
          (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) →
        (∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000) → S ≤ 1 / 100)
        (fun l j => ((1 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
            (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
        (fun q => 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
      (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,30,32,40,48,56,64,96,128,256,512] : List ℕ)[i]?).getD 0) (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,30] : List ℕ)[i]?).getD 0)
      (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,0,0,624,624,624,624,1332,2574,2574,3300,3624,3624,3624,3624,5136,5136,8394,8394,8934,8934,8934,8934] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([1026,1026,1026,1026,1092,1092,1524,1524,1524,2160,2160,2160,2160,4482,4482,4482,4482,6618,6618,6618,6618,8406,8406,8406,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,30,32,40,48,56,64,96,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,8,9,10,11,12,13,14,15,4,5,6,7,2,3,1,1] : List ℕ)[i]?).getD 0)
    let D := (fun i : ℕ => (([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,8,8,8,8,32,32,128,256] : List ℕ)[i]?).getD 0)
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,17,20,22,25,28,32,35,40,45,52,57,64,71,80,100,128,156,192,304,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,209664,174720,147840,126720,109824,96096,160160,128128,104832,87360,73920,63360,54912,48048,144144,96096,68640,51480,120120,60060,90090,45045] : List ℕ)[i]?).getD 0)
    let K := (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,30] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,0,0,624,624,624,624,1332,2574,2574,3300,3624,3624,3624,3624,5136,5136,8394,8394,8934,8934,8934,8934] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([1026,1026,1026,1026,1092,1092,1524,1524,1524,2160,2160,2160,2160,4482,4482,4482,4482,6618,6618,6618,6618,8406,8406,8406,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([0,400000,400000,400000,400000,400000,361500,361500,361500,300000,300000,200200,200200,140100,140100,256200,81200,65400,65400,65400,0,0,0,-66700,-100000,-100000,-141900,-63200,0,0,0] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,0,0,191565004800,191565004800,229967462400,229967462400,-215847321600,409642598400,516795187200,516795187200,516795187200,768000000000,768000000000,768000000000,1024128000000,1536000000000,1536000000000,2179584000000,970752000000,0,0,0] : List ℤ)[i]?).getD 0)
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
    let pf0 : Profile := (0,0,[0,20480000],[0],[0])
    let pf1 : Profile := (400000,0,[0,1118208],[0],[4])
    let pf2 : Profile := (361500,0,[0,1468451,1560576],[0,5],[4,1])
    let pf3 : Profile := (300000,0,[0,2211840],[0],[3])
    let pf4 : Profile := (200200,191565004800,[638976,1920000,2635776],[0,0],[5,3])
    let pf5 : Profile := (140100,229967462400,[638976,1920000,3840346,4589568],[0,0,0],[5,3,2])
    let pf6 : Profile := (256200,-215847321600,[638976,3840699,4589568],[0,4],[2,1])
    let pf7 : Profile := (81200,409642598400,[1363968,3840000,6216100,6776832],[0,0,3],[4,2,2])
    let pf8 : Profile := (65400,516795187200,[2211840,3841052,6162060,6776832],[0,0,3],[3,2,2])
    let pf9 : Profile := (0,768000000000,[2635776,7680000,10444800],[0,0],[3,1])
    let pf10 : Profile := (-66700,1024128000000,[3176448,3840000,15360000,20480000],[4,0,0],[1,2,0])
    let pf11 : Profile := (-100000,1536000000000,[5259264,15360000,20480000],[0,0],[2,0])
    let pf12 : Profile := (-141900,2179584000000,[8595456,9600000,15360000,20480000],[3,0,0],[2,1,0])
    let pf13 : Profile := (-63200,970752000000,[8595456,15360000,20480000],[0,0],[1,0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10, pf11, pf12, pf13]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(0,0,0,20480000),(400000,0,0,1118208),(361500,0,0,1560576),(300000,0,0,2211840),(200200,191565004800,638976,2635776),(140100,229967462400,638976,4589568),(256200,-215847321600,638976,4589568),(81200,409642598400,1363968,6776832),(65400,516795187200,2211840,6776832),(0,768000000000,2635776,10444800),(-66700,1024128000000,3176448,20480000),(-100000,1536000000000,5259264,20480000),(-141900,2179584000000,8595456,20480000),(-63200,970752000000,8595456,20480000)]
    have hTest0 : error pf0 = 0 := by
      change piece pf0 0 + (0) = 0
      norm_num [piece, pf0, residual, xAt, nAt, abs, max_def, min_def]
    have hTest1 : error pf1 = 0 := by
      change piece pf1 0 + (0) = 0
      norm_num [piece, pf1, residual, xAt, nAt, abs, max_def, min_def]
    have hTest2 : error pf2 = 0 := by
      change piece pf2 0 + (piece pf2 1 + (0)) = 0
      norm_num [piece, pf2, residual, xAt, nAt, abs, max_def, min_def]
    have hTest3 : error pf3 = 0 := by
      change piece pf3 0 + (0) = 0
      norm_num [piece, pf3, residual, xAt, nAt, abs, max_def, min_def]
    have hTest4 : error pf4 = 0 := by
      change piece pf4 0 + (piece pf4 1 + (0)) = 0
      norm_num [piece, pf4, residual, xAt, nAt, abs, max_def, min_def]
    have hTest5 : error pf5 = 0 := by
      change piece pf5 0 + (piece pf5 1 + (piece pf5 2 + (0))) = 0
      norm_num [piece, pf5, residual, xAt, nAt, abs, max_def, min_def]
    have hTest6 : error pf6 = 0 := by
      change piece pf6 0 + (piece pf6 1 + (0)) = 0
      norm_num [piece, pf6, residual, xAt, nAt, abs, max_def, min_def]
    have hTest7 : error pf7 = 0 := by
      change piece pf7 0 + (piece pf7 1 + (piece pf7 2 + (0))) = 0
      norm_num [piece, pf7, residual, xAt, nAt, abs, max_def, min_def]
    have hTest8 : error pf8 = 0 := by
      change piece pf8 0 + (piece pf8 1 + (piece pf8 2 + (0))) = 0
      norm_num [piece, pf8, residual, xAt, nAt, abs, max_def, min_def]
    have hTest9 : error pf9 = 0 := by
      change piece pf9 0 + (piece pf9 1 + (0)) = 0
      norm_num [piece, pf9, residual, xAt, nAt, abs, max_def, min_def]
    have hTest10 : error pf10 = 0 := by
      change piece pf10 0 + (piece pf10 1 + (piece pf10 2 + (0))) = 0
      norm_num [piece, pf10, residual, xAt, nAt, abs, max_def, min_def]
    have hTest11 : error pf11 = 0 := by
      change piece pf11 0 + (piece pf11 1 + (0)) = 0
      norm_num [piece, pf11, residual, xAt, nAt, abs, max_def, min_def]
    have hTest12 : error pf12 = 0 := by
      change piece pf12 0 + (piece pf12 1 + (piece pf12 2 + (0))) = 0
      norm_num [piece, pf12, residual, xAt, nAt, abs, max_def, min_def]
    have hTest13 : error pf13 = 0 := by
      change piece pf13 0 + (piece pf13 1 + (0)) = 0
      norm_num [piece, pf13, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8, hTest9, hTest10, hTest11, hTest12, hTest13] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,1,1,1,1,2,2,2,3,3,4,4,5,5,6,7,8,8,8,9,9,9,10,11,11,12,13,0,0,0] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,20480000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 15 then q else q - 1)) +
      max 0 (1024 * (if q < 15 then r q else if q + 1 = 31 then 20000 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 31).map check = (List.range 31).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 31, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 31 15 (by norm_num) P hSingleton h 20000
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 20480000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(1,26205379200),(3,15483948480),(7,12569356800),(15,13241788560),(19,3335852520),(20,12909056160)]
    let cuts : List (ℕ × ℕ × ℤ) := [(1,2,26205379200),(3,4,15483948480),(7,8,12569356800),(15,16,13241788560),(23,32,3335852520),(25,48,12909056160)]
    let W : ℤ := 1153152000000
    let kappa : ℤ := 395415820800000000
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by rfl
    let A (l j : ℕ) : ℝ := ((1 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
            (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let Hq (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    let cutScore (t : ℕ) : ℝ := ((1 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 31, ((A (P t) (P q) - A (P t) (P (q + 1))) * Y q -
        (if t ≤ q then (1 : ℝ) else 0) * Hq q * U q)
    have hCuts : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ cutScore (K entry.1) := by
      intro entry hEntry
      have he : entry = (1,26205379200) ∨ entry = (3,15483948480) ∨ entry = (7,12569356800) ∨ entry = (15,13241788560) ∨ entry = (19,3335852520) ∨ entry = (20,12909056160) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hIndex 1 (by norm_num), hRaw 1 (by norm_num)⟩
      · exact ⟨hIndex 3 (by norm_num), hRaw 3 (by norm_num)⟩
      · exact ⟨hIndex 7 (by norm_num), hRaw 7 (by norm_num)⟩
      · exact ⟨hIndex 15 (by norm_num), hRaw 15 (by norm_num)⟩
      · exact ⟨hIndex 19 (by norm_num), hRaw 19 (by norm_num)⟩
      · exact ⟨hIndex 20 (by norm_num), hRaw 20 (by norm_num)⟩
    let Block := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
    let rowV (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (k ell : ℕ) : ℤ :=
      let (q, a, _, right, g, gNext) := row
      1 * (ell : ℤ) * ((a * right : ℕ) : ℤ) + 6 * (ell : ℤ) *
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
    let results : List (ℤ × ℤ × ℤ) := [(-4612608000000,2306304000000,0),(11951036697600,-2725590067200,-52410758400),(-17611398604800,7128785664000,-52410758400),(147719693721600,-46507081420800,-114346552320),(48606740582400,-16271954899200,-114346552320),(151076380815360,-50684985711360,-114346552320),(-56870873579520,7093822095360,-114346552320),(958837216296960,-311780935065600,-214901406720),(575844440371200,-205003672473600,-214901406720),(780686671564800,-275879161958400,-214901406720),(175743685877760,-116897140039680,-214901406720),(1445553339310080,-498775325368320,-214901406720),(577146671861760,-276027872440320,-214901406720),(919277091532800,-401929930321920,-214901406720),(-254106729676800,-120146261114880,-214901406720),(2232781611540480,-779174843166720,-426770023680),(1545572854425600,-645732428140800,-426770023680),(2042787088742400,-840344932627200,-426770023680),(929183866490880,-656178082560000,-426770023680),(3573838899671040,-1400241292369920,-426770023680),(1950814268282880,-1146645628128000,-426770023680),(2757616788326400,-1491500876785920,-426770023680),(542143803801600,-1218417451130880,-426770023680),(2439892507852800,-666503405568000,-533517304320),(2276056361779200,-730551773952000,-533517304320),(2601510912000000,-2342689451182080,-1153152000000),(1402232832000000,-3070906138460160,-1153152000000),(2435457024000000,-1427638338846720,-1153152000000),(3542482944000000,0,-1153152000000),(3837689856000000,0,-1153152000000),(9446621184000000,0,-1153152000000)]
    have hBlockData : (List.range 31).map (fun q => (q, p q, P q, P (q + 1), g q, g (q + 1))) = blocks := by rfl
    have hResults : blocks.map rowTriple = results := by rfl
    let rowAt (q : ℕ) : ℤ × ℤ × ℤ := (results[q]?).getD (0, 0, 0)
    let Cfix (H : ℤ) : ℤ :=
      W * (23998004110080000000000000 * (1 + 21) * H -
        1769324847027978240000000000 * 20) + 3686093431308288000000 * kappa * H +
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
    let inputs : List Entry := [(-4612608000000,2306304000000,0,11531520,0,0),(11951036697600,-2725590067200,-52410758400,3843840,400000,0),(-17611398604800,7128785664000,-52410758400,1921920,400000,0),(147719693721600,-46507081420800,-114346552320,1153152,400000,0),(48606740582400,-16271954899200,-114346552320,768768,400000,0),(151076380815360,-50684985711360,-114346552320,549120,400000,0),(-56870873579520,7093822095360,-114346552320,411840,361500,0),(958837216296960,-311780935065600,-214901406720,320320,361500,0),(575844440371200,-205003672473600,-214901406720,256256,361500,0),(780686671564800,-275879161958400,-214901406720,209664,300000,0),(175743685877760,-116897140039680,-214901406720,174720,300000,0),(1445553339310080,-498775325368320,-214901406720,147840,200200,0),(577146671861760,-276027872440320,-214901406720,126720,200200,0),(919277091532800,-401929930321920,-214901406720,109824,140100,0),(-254106729676800,-120146261114880,-214901406720,96096,140100,0),(2232781611540480,-779174843166720,-426770023680,160160,256200,0),(1545572854425600,-645732428140800,-426770023680,128128,81200,0),(2042787088742400,-840344932627200,-426770023680,104832,65400,0),(929183866490880,-656178082560000,-426770023680,87360,65400,0),(3573838899671040,-1400241292369920,-426770023680,73920,65400,0),(1950814268282880,-1146645628128000,-426770023680,63360,0,0),(2757616788326400,-1491500876785920,-426770023680,54912,0,0),(542143803801600,-1218417451130880,-426770023680,48048,0,0),(2439892507852800,-666503405568000,-533517304320,144144,-66700,0),(2276056361779200,-730551773952000,-533517304320,96096,-100000,0),(2601510912000000,-2342689451182080,-1153152000000,68640,-100000,0),(1402232832000000,-3070906138460160,-1153152000000,51480,-141900,0),(2435457024000000,-1427638338846720,-1153152000000,120120,-63200,0),(3542482944000000,0,-1153152000000,60060,0,0),(3837689856000000,0,-1153152000000,90090,0,0),(9446621184000000,0,-1153152000000,45045,0,2332063455498008187780464640000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 31).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,3,7,15,23,27,28,31] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [0,1488789632407783004857958400000000000,-1488222882272783002868121600000000000,1339887999161604704292569088000000000,-548314382830824147331842048000000000,-88313036569063802126991360000000000,-702916562429771753625904742400000000,635099228709782908820049100800000000,-106590105668798053245895311360000000,26281468409011662521106432000000000,-353550704142390589327933440000000000,199252474483546311664682926080000000,-124526293889649985812021903360000000,-33104606274549157498774880256000000,-242727409027164596650559668224000000,191595031816835114040431738880000000,40639788762381584659963183104000000,72254015638773042110678433792000000,-170434014319158375705571491840000000,103423801519578621828157931520000000,-50815206526666070210641920000000000,-25118368553495485014972825600000000,-161666861397969456494700134400000000,981189381858268219916232425472000000,409253735956548659095535616000000000,-160463959296812071318978560000000000,-248831068455286587921530880000000000,-18891671166666732994560000000000,472291779166668324864000000000000000,1151211211718754041856000000000000000,-1623625786748005700484464640000000000]
    have hFixed0 : Cfix 24 = -8326769662315692542963020562694144000000 := by rfl
    have hLiteral0 : inputs.map (coeff 7392) = row0 := by rfl
    have hRow0 : (List.range 31).map (dRow 7392) = row0 := by
      change (List.range 31).map (coeff 7392 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 8).map (discrepancy row0 G0)).sum +
        max 0 (-8326769662315692542963020562694144000000 + ((List.range 8).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 8).map (discrepancy row0 G0) = List.replicate 8 0 := by rfl
      have hs : (List.range 8).map (support row0 G0) = [0,581485638510002041572556800000000000,352961782575571239234541977600000000,204296162077674717275561656320000000,-441450528428993826838026387456000000,8247530845067209355397199803973632000000,-168778190203000592573399040000000000,-1097058236319503851727093760000000000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,15,16,17,18,19,20,21,22,23,27,28,31] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [10991517769697008287744000000000000000,45481221271346961029529600000000000,-544478953769075985717657600000000000,-876573542133336410947584000000000000,-892980290654221990436536320000000000,-636062364102095066282065920000000000,-659793922102291082743539302400000000,-511431417757321752592200499200000000,-589068341777408202127032975360000000,-408363476716293544942239744000000000,-481446753351169511805419520000000000,-191459632896913052260022353920000000,-283385090178725980941959823360000000,-206849825660010008011452973056000000,-282491300734622244677483495424000000,-524731510454648134211595141120000000,-339294676762405682682733264896000000,-258734807996223161300007518208000000,-349913564264368678333411491840000000,-170793465432726287703059988480000000,-215793785179016863332433920000000000,-186303893380684583879363788800000000,-262479444185958766672556851200000000,484867396967599810683152105472000000,167468587117483837133684736000000000,-556046643169437798818119680000000000,-540514405528629603351920640000000000,-738291661467290470900039680000000000,472291779166668324864000000000000000,1151211211718754041856000000000000000,-1623625786748005700484464640000000000]
    have hFixed1 : Cfix 32 = 8204056587830615496099302637305856000000 := by rfl
    have hLiteral1 : inputs.map (coeff 10976) = row1 := by rfl
    have hRow1 : (List.range 31).map (dRow 10976) = row1 := by
      change (List.range 31).map (coeff 10976 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 12).map (discrepancy row1 G1)).sum +
        max 0 (8204056587830615496099302637305856000000 + ((List.range 12).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 12).map (discrepancy row1 G1) = List.replicate 12 0 := by rfl
      have hs : (List.range 12).map (support row1 G1) = [4588902045192377046085831785185280000000,-698942371925591314769844727971840000000,-873344497986432227225355423842304000000,-665983395782278417186219351867392000000,-1154714762072416638500257923072000000000,-618955518728200066635889398251520000000,-782036677488757112716740526080000000000,-675165309611600931978814370611200000000,-951225505729914570421346028748800000000,-3728825192361385634040789998764032000000,-6595897703548773067020954501120000000000,-1097058236319503851727093760000000000] := by rfl
      rw [hd, hs] <;> rfl
    let theta : ℝ := 12 * (h - 1 / 4)
    have hTheta0 : 0 ≤ theta := by dsimp only [theta]; linarith only [hh0]
    have hTheta1 : theta ≤ 1 := by dsimp only [theta]; linarith only [hh1]
    have hhInterp : h = (1 - theta) * (((24 : ℤ) : ℝ) / 96) + theta * (((32 : ℤ) : ℝ) / 96) := by
      norm_num [theta] <;> ring
    have hcInterp : c = (1 - theta) * (((7392 : ℤ) : ℝ) / 11088) + theta * (((10976 : ℤ) : ℝ) / 11088) := by
      rw [hc]
      norm_num [theta] <;> ring
    have hBound := long_analytical_mixed_aligned_score_of_grouped_endpoints
      1 31 (by norm_num) P p D g K J hFirst hLast hMono hBlocks hG hScale
      pairs hPositive Y U S h c theta hY ((hData 30 (by norm_num)).2.1)
      m b l r hU hBox W 20 kappa 24 7392 32 10976 (by norm_num [kappa])
      hTheta0 hTheta1 hhInterp hcInterp
      cuts blocks results hCutData hBlockData
      8 12 G0 G1 row0 row1 (-8326769662315692542963020562694144000000) (8204056587830615496099302637305856000000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    linarith only [hBound]
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_b_r0_j29
#check Frankl.Literature.long_auto_b_r0_j29
