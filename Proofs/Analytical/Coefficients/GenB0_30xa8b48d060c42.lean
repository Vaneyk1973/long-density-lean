import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_b_r0_j30 (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 1 / 3)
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
      (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,0,0,624,624,624,624,1332,2574,2574,3300,3624,3624,3624,3624,8406,8406,8406,8406,8934,8934,8934,8934] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([1026,1026,1026,1026,1092,1092,1524,1524,1524,2160,2160,2160,2160,4482,4482,4482,4482,6618,6618,6618,6618,10200,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,30,32,40,48,56,64,96,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,8,9,10,11,12,13,14,15,4,5,6,7,2,3,1,1] : List ℕ)[i]?).getD 0)
    let D := (fun i : ℕ => (([1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,8,8,8,8,32,32,128,256] : List ℕ)[i]?).getD 0)
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,17,20,22,25,28,32,35,40,45,52,57,64,71,80,100,128,156,192,304,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,209664,174720,147840,126720,109824,96096,160160,128128,104832,87360,73920,63360,54912,48048,144144,96096,68640,51480,120120,60060,90090,45045] : List ℕ)[i]?).getD 0)
    let K := (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,17,19,21,23,25,27,29,30] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,0,0,624,624,624,624,1332,2574,2574,3300,3624,3624,3624,3624,8406,8406,8406,8406,8934,8934,8934,8934] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([1026,1026,1026,1026,1092,1092,1524,1524,1524,2160,2160,2160,2160,4482,4482,4482,4482,6618,6618,6618,6618,10200,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([394600,399900,399900,400000,400000,400000,361500,361500,361500,300000,300000,200200,200200,140100,140100,256100,81200,65400,65400,65400,0,-66700,-66700,-66700,-142200,-142200,-142200,0,0,0,0] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,0,0,191565004800,191565004800,229967462400,229967462400,-215424000000,409642598400,516795187200,516795187200,516795187200,768000000000,1024128000000,1024128000000,1024128000000,2184021196800,2184021196800,2184021196800,0,0,0,0] : List ℤ)[i]?).getD 0)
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
    let pf0 : Profile := (394600,0,[0,1050624],[0],[4])
    let pf1 : Profile := (399900,0,[0,1050624],[0],[4])
    let pf2 : Profile := (400000,0,[0,1118208],[0],[4])
    let pf3 : Profile := (361500,0,[0,1468451,1560576],[0,5],[4,1])
    let pf4 : Profile := (300000,0,[0,2211840],[0],[3])
    let pf5 : Profile := (200200,191565004800,[638976,1920000,2635776],[0,0],[5,3])
    let pf6 : Profile := (140100,229967462400,[638976,1920000,3840346,4589568],[0,0,0],[5,3,2])
    let pf7 : Profile := (256100,-215424000000,[638976,3840000,4589568],[0,4],[2,1])
    let pf8 : Profile := (81200,409642598400,[1363968,3840000,6216100,6776832],[0,0,3],[4,2,2])
    let pf9 : Profile := (65400,516795187200,[2211840,3841052,6162060,6776832],[0,0,3],[3,2,2])
    let pf10 : Profile := (0,768000000000,[2635776,7680000,10444800],[0,0],[3,1])
    let pf11 : Profile := (-66700,1024128000000,[3176448,3840000,15360000,20480000],[4,0,0],[1,2,0])
    let pf12 : Profile := (-142200,2184021196800,[8607744,9600000,15362955,20480000],[3,0,0],[2,1,0])
    let pf13 : Profile := (0,0,[0,20480000],[0],[0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10, pf11, pf12, pf13]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(394600,0,0,1050624),(399900,0,0,1050624),(400000,0,0,1118208),(361500,0,0,1560576),(300000,0,0,2211840),(200200,191565004800,638976,2635776),(140100,229967462400,638976,4589568),(256100,-215424000000,638976,4589568),(81200,409642598400,1363968,6776832),(65400,516795187200,2211840,6776832),(0,768000000000,2635776,10444800),(-66700,1024128000000,3176448,20480000),(-142200,2184021196800,8607744,20480000),(0,0,0,20480000)]
    have hTest0 : error pf0 = 0 := by
      change piece pf0 0 + (0) = 0
      norm_num [piece, pf0, residual, xAt, nAt, abs, max_def, min_def]
    have hTest1 : error pf1 = 0 := by
      change piece pf1 0 + (0) = 0
      norm_num [piece, pf1, residual, xAt, nAt, abs, max_def, min_def]
    have hTest2 : error pf2 = 0 := by
      change piece pf2 0 + (0) = 0
      norm_num [piece, pf2, residual, xAt, nAt, abs, max_def, min_def]
    have hTest3 : error pf3 = 0 := by
      change piece pf3 0 + (piece pf3 1 + (0)) = 0
      norm_num [piece, pf3, residual, xAt, nAt, abs, max_def, min_def]
    have hTest4 : error pf4 = 0 := by
      change piece pf4 0 + (0) = 0
      norm_num [piece, pf4, residual, xAt, nAt, abs, max_def, min_def]
    have hTest5 : error pf5 = 0 := by
      change piece pf5 0 + (piece pf5 1 + (0)) = 0
      norm_num [piece, pf5, residual, xAt, nAt, abs, max_def, min_def]
    have hTest6 : error pf6 = 0 := by
      change piece pf6 0 + (piece pf6 1 + (piece pf6 2 + (0))) = 0
      norm_num [piece, pf6, residual, xAt, nAt, abs, max_def, min_def]
    have hTest7 : error pf7 = 0 := by
      change piece pf7 0 + (piece pf7 1 + (0)) = 0
      norm_num [piece, pf7, residual, xAt, nAt, abs, max_def, min_def]
    have hTest8 : error pf8 = 0 := by
      change piece pf8 0 + (piece pf8 1 + (piece pf8 2 + (0))) = 0
      norm_num [piece, pf8, residual, xAt, nAt, abs, max_def, min_def]
    have hTest9 : error pf9 = 0 := by
      change piece pf9 0 + (piece pf9 1 + (piece pf9 2 + (0))) = 0
      norm_num [piece, pf9, residual, xAt, nAt, abs, max_def, min_def]
    have hTest10 : error pf10 = 0 := by
      change piece pf10 0 + (piece pf10 1 + (0)) = 0
      norm_num [piece, pf10, residual, xAt, nAt, abs, max_def, min_def]
    have hTest11 : error pf11 = 0 := by
      change piece pf11 0 + (piece pf11 1 + (piece pf11 2 + (0))) = 0
      norm_num [piece, pf11, residual, xAt, nAt, abs, max_def, min_def]
    have hTest12 : error pf12 = 0 := by
      change piece pf12 0 + (piece pf12 1 + (piece pf12 2 + (0))) = 0
      norm_num [piece, pf12, residual, xAt, nAt, abs, max_def, min_def]
    have hTest13 : error pf13 = 0 := by
      change piece pf13 0 + (0) = 0
      norm_num [piece, pf13, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8, hTest9, hTest10, hTest11, hTest12, hTest13] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,1,2,2,2,3,3,3,4,4,5,5,6,6,7,8,9,9,9,10,11,11,11,12,12,12,13,13,13,13] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,20480000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 15 then q else q - 1)) +
      max 0 (1024 * (if q < 15 then r q else if q + 1 = 31 then 20000 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 31).map check = (List.range 31).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 31, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 31 15 (by norm_num) P hSingleton h 20000
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 20480000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,184504320),(1,26136190080),(3,15478182720),(7,12567915360),(15,13651878240),(19,14883949080),(20,5073388320)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,184504320),(1,2,26136190080),(3,4,15478182720),(7,8,12567915360),(15,16,13651878240),(23,32,14883949080),(25,48,5073388320)]
    let W : ℤ := 1153152000000
    let kappa : ℤ := 514190476800000000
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
      have he : entry = (0,184504320) ∨ entry = (1,26136190080) ∨ entry = (3,15478182720) ∨ entry = (7,12567915360) ∨ entry = (15,13651878240) ∨ entry = (19,14883949080) ∨ entry = (20,5073388320) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hIndex 0 (by norm_num), hRaw 0 (by norm_num)⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(-4614822051840,2305934991360,-184504320),(11949376158720,-2724114032640,-52456884480),(-17614719682560,7132844759040,-52456884480),(147716926156800,-46504313856000,-114369615360),(48602589235200,-16269533280000,-114369615360),(151070568929280,-50679934905600,-114369615360),(-56878622760960,7099910737920,-114369615360),(958832234680320,-311772078858240,-214912938240),(575838213350400,-204996494102400,-214912938240),(780679060761600,-275869619625600,-214912938240),(175734552913920,-116889114101760,-214912938240),(1445542545807360,-498758858357760,-214912938240),(577134079441920,-276012933356160,-214912938240),(919262561817600,-401910159530880,-214912938240),(-254123335065600,-120126334648320,-214912938240),(2227102568570880,-782841128509440,-433342990080),(1538474050713600,-650614700736000,-433342990080),(2034110773094400,-846603261504000,-433342990080),(918772287713280,-665569721456640,-433342990080),(3561534306570240,-1409886347950080,-433342990080),(1936458909665280,-1161459699079680,-433342990080),(2741052912998400,-1509553344499200,-433342990080),(523213660569600,-1245918927052800,-433342990080),(2078824933785600,-956876304384000,-909629360640),(1734455000678400,-1242648126720000,-909629360640),(2601510912000000,-2425232071342080,-1153152000000),(1402232832000000,-3375090292654080,-1153152000000),(2435457024000000,-561076161085440,-1153152000000),(3542482944000000,0,-1153152000000),(3837689856000000,0,-1153152000000),(9446621184000000,0,-1153152000000)]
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
    let inputs : List Entry := [(-4614822051840,2305934991360,-184504320,11531520,394600,0),(11949376158720,-2724114032640,-52456884480,3843840,399900,0),(-17614719682560,7132844759040,-52456884480,1921920,399900,0),(147716926156800,-46504313856000,-114369615360,1153152,400000,0),(48602589235200,-16269533280000,-114369615360,768768,400000,0),(151070568929280,-50679934905600,-114369615360,549120,400000,0),(-56878622760960,7099910737920,-114369615360,411840,361500,0),(958832234680320,-311772078858240,-214912938240,320320,361500,0),(575838213350400,-204996494102400,-214912938240,256256,361500,0),(780679060761600,-275869619625600,-214912938240,209664,300000,0),(175734552913920,-116889114101760,-214912938240,174720,300000,0),(1445542545807360,-498758858357760,-214912938240,147840,200200,0),(577134079441920,-276012933356160,-214912938240,126720,200200,0),(919262561817600,-401910159530880,-214912938240,109824,140100,0),(-254123335065600,-120126334648320,-214912938240,96096,140100,0),(2227102568570880,-782841128509440,-433342990080,160160,256100,0),(1538474050713600,-650614700736000,-433342990080,128128,81200,0),(2034110773094400,-846603261504000,-433342990080,104832,65400,0),(918772287713280,-665569721456640,-433342990080,87360,65400,0),(3561534306570240,-1409886347950080,-433342990080,73920,65400,0),(1936458909665280,-1161459699079680,-433342990080,63360,0,0),(2741052912998400,-1509553344499200,-433342990080,54912,-66700,0),(523213660569600,-1245918927052800,-433342990080,48048,-66700,0),(2078824933785600,-956876304384000,-909629360640,144144,-66700,0),(1734455000678400,-1242648126720000,-909629360640,96096,-142200,0),(2601510912000000,-2425232071342080,-1153152000000,68640,-142200,0),(1402232832000000,-3375090292654080,-1153152000000,51480,-142200,0),(2435457024000000,-561076161085440,-1153152000000,120120,0,0),(3542482944000000,0,-1153152000000,60060,0,0),(3837689856000000,0,-1153152000000,90090,0,0),(9446621184000000,0,-1153152000000,45045,0,3032566622358010647218749440000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 31).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,3,7,15,23,31] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-35978205370016126318023802880000000,1488196950305494891665964400640000000,-1488216956585260391736205639680000000,1339751979129204703815008256000000000,-548480629537090814582194176000000000,-88394771962682850033008640000000000,-702976609028258539551011635200000000,635113360729352862573369753600000000,-106597691724308756976233349120000000,26281562086719926984245248000000000,-353558354488565520484270080000000000,199261632137305575996637839360000000,-124523515862675012006833029120000000,-33097993572769928904129380352000000,-242723444609970271636640759808000000,172539537150574601149706403840000000,28658945596196530250028417024000000,62493431698923850816869629952000000,-179629345822390028742992855040000000,96230485470001670208482181120000000,-57341281974730125245153280000000000,9599594740741143227598372864000000,-132461040387039494232021663744000000,350408689401173905270735110144000000,61596557062868471818575937536000000,-103793765100680919971266560000000000,-307965951036126081255997440000000000,700370925161835792307322880000000000,472291779166668324864000000000000000,1151211211718754041856000000000000000,-2324128953608008159922749440000000000]
    have hFixed0 : Cfix 24 = -268881284459187532579390913249280000000 := by rfl
    have hLiteral0 : inputs.map (coeff 7392) = row0 := by rfl
    have hRow0 : (List.range 31).map (dRow 7392) = row0 := by
      change (List.range 31).map (coeff 7392 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 6).map (discrepancy row0 G0)).sum +
        max 0 (-268881284459187532579390913249280000000 + ((List.range 6).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 6).map (discrepancy row0 G0) = List.replicate 6 0 := by rfl
      have hs : (List.range 6).map (support row0 G0) = [0,0,0,237065355315446332326873661440000000,404843248750656792542117363712000000,-84937624219660048212563066880000000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,15,16,17,18,19,20,21,22,23,24,25,26,27,31] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [10953780921483840640099937157120000000,45670158210459523982441840640000000,-543935664990590409736118599680000000,-876577663952500047325691904000000000,-893095243610896738314878976000000000,-636089515768014258296586240000000000,-659816956447063582824411955200000000,-511384718277693437332842086400000000,-589059033463013630826113925120000000,-408348349185768050273550336000000000,-481445622594993996316016640000000000,-191437575927428009387769200640000000,-283373714451430609555417989120000000,-206834666492373117049138839552000000,-282480741406766101458591940608000000,-547157567614761259011051356160000000,-354148139527926025891375742976000000,-270960376054411655012363010048000000,-361677721467844211608953815040000000,-179875627922703620508619898880000000,-224451298893368381983948800000000000,-153536848472135620014045659136000000,-235549111609306522836736671744000000,-362143928813858899502989049856000000,-349673215985853510853500862464000000,-513314459920637143736647680000000000,-628541558071391276048056320000000000,410222334836259016031600640000000000,472291779166668324864000000000000000,1151211211718754041856000000000000000,-2324128953608008159922749440000000000]
    have hFixed1 : Cfix 32 = 19764460799987132803674356286750720000000 := by rfl
    have hLiteral1 : inputs.map (coeff 10976) = row1 := by rfl
    have hRow1 : (List.range 31).map (dRow 10976) = row1 := by
      change (List.range 31).map (coeff 10976 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 14).map (discrepancy row1 G1)).sum +
        max 0 (19764460799987132803674356286750720000000 + ((List.range 14).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 14).map (discrepancy row1 G1) = List.replicate 14 0 := by rfl
      have hs : (List.range 14).map (support row1 G1) = [4550896475067038147945266874941440000000,-728813880062861997002720406405120000000,-911577311144881590644401162420224000000,-697452007964055600001822387863552000000,-1193536480843885898309547589632000000000,-651869275591877920723238513541120000000,-813411507189567016309830451200000000000,-556417538863019486930901468708864000000,-853629980472126838760333698400256000000,-3044181865609297909222125953089536000000,-2939353053577084612234528249872384000000,-4314921350092875830250260398080000000000,-5283520337148115066459961425920000000000,-2594466011536443427247043379200000000000] := by rfl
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
      6 14 G0 G1 row0 row1 (-268881284459187532579390913249280000000) (19764460799987132803674356286750720000000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    linarith only [hBound]
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_b_r0_j30
#check Frankl.Literature.long_auto_b_r0_j30
