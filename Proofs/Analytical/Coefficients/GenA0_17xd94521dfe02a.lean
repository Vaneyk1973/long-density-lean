import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r0_j17 (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
      (hc : c = 2 / 3 + (128 / 33 : ℝ) * (h - 1 / 4))
      (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ) :
      (fun (P : ℕ → ℕ) (l r : ℕ → ℤ) =>
        (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
        (∀ q < 20, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) →
        (∀ q : ℕ, q + 1 < 20 → Y q ≤ Y (q + 1)) →
          (∀ q < 20, ∀ lo hi s b : ℝ,
    ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
      ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
        (if q + 1 = 20 then h ≤ hi else Y (q + 1) ≤ hi))) →
    (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
      lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
      s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
        (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
    s * Y q + b ≤ U q) →
        (∀ t < 20, (∃ r ≤ 20, P r = 2 * P t) → S ≤ ((4 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 20, ((A (P t) (P q) - A (P t) (P (q + 1))) * Y q -
        (if t ≤ q then (1 : ℝ) else 0) * H q * U q)) →
        (∀ q < 20, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000) → S ≤ 67 / 2000)
        (fun l j => ((4 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
            (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
        (fun q => 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
      (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0) 
      (fun i : ℕ => (([0,534,534,534,1014,1290,1338,3204,3480,3720,4512,4512,4512,4512,4512,4512,4512,4512,4512,4512] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([168,1470,2448,3750,4620,4878,5442,8046,8076,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,534,534,534,1014,1290,1338,3204,3480,3720,4512,4512,4512,4512,4512,4512,4512,4512,4512,4512] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([168,1470,2448,3750,4620,4878,5442,8046,8076,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([600001,251487,215492,148158,120285,100000,100000,259063,300000,-66667,-66667,-89388,100000,100000,100000,100000,100000,100000,100000,100000] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([-172032,142572480000,162255126528,199073280000,306105354240,384000000000,384000000000,-1221603840000,-1536000000000,1024001280000,1024001280000,1372998303744,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000] : List ℤ)[i]?).getD 0)
    have hGrid := long_analytic_table_a_twenty_block_aligned_grid
    have hFirst : P 0 = 1 := hGrid.1
    have hLast : P 20 = 512 := hGrid.2.1
    have hMono : StrictMonoOn P (Set.Icc 0 20) := hGrid.2.2.1
    have hBlocks : ∀ q < 20, 1 ≤ p q ∧ 1 ≤ D q ∧ P q = p q * D q ∧
        P (q + 1) = (p q + 1) * D q := by
      intro q hq
      obtain ⟨hp, _, _, hStart, hEnd, _⟩ := hGrid.2.2.2.1 q hq
      exact ⟨hp, Nat.pow_pos (Nat.succ_pos 1), hStart, hEnd⟩
    have hG : ∀ q ≤ 20, g q = LongAudit.F (P q) (P q) :=
      long_analytic_table_a_twenty_one_knot_bit_sums
    have hScale : ∀ q < 20, p q * P (q + 1) * J q = 23063040 := by
      intro q hq
      exact (hGrid.2.2.2.1 q hq).2.2.2.2.2
    have hSingleton : ∀ q < 20, q < 9 → P (q + 1) = P q + 1 := by
      have hPrefix : (List.range 9).map (fun q => P (q + 1)) =
          (List.range 9).map (fun q => P q + 1) := by rfl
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
    let pf0 : Profile := (600001,-172032,[0,172032],[0],[6])
    let pf1 : Profile := (251487,142572480000,[546816,640000,960000,1505280],[7,0,0],[1,5,4])
    let pf2 : Profile := (215492,162255126528,[546816,640000,1920000,2506752],[7,0,0],[1,5,3])
    let pf3 : Profile := (148158,199073280000,[546816,640000,1920000,3840000],[7,0,0],[1,5,3])
    let pf4 : Profile := (120285,306105354240,[1038336,1200000,3840000,4730880],[6,0,0],[2,4,2])
    let pf5 : Profile := (100000,384000000000,[1320960,3840000,4995072],[0,0],[4,2])
    let pf6 : Profile := (100000,384000000000,[1370112,3840000,5572608],[0,0],[4,2])
    let pf7 : Profile := (259063,-1221603840000,[3280896,7680000,8239104],[0,3],[1,2])
    let pf8 : Profile := (300000,-1536000000000,[3563520,7680000,8269824],[0,3],[1,2])
    let pf9 : Profile := (-66667,1024001280000,[3563520,3840000,15360000,17280000],[4,0,0],[1,2,0])
    let pf10 : Profile := (-66667,1024001280000,[3809280,3840000,15360000,17280000],[4,0,0],[1,2,0])
    let pf11 : Profile := (-89388,1372998303744,[4620288,5120000,15360000,17280000],[4,0,0],[1,2,0])
    let pf12 : Profile := (100000,-1536000000000,[4620288,15360000,17280000],[0,2],[0,1])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10, pf11, pf12]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(600001,-172032,0,172032),(251487,142572480000,546816,1505280),(215492,162255126528,546816,2506752),(148158,199073280000,546816,3840000),(120285,306105354240,1038336,4730880),(100000,384000000000,1320960,4995072),(100000,384000000000,1370112,5572608),(259063,-1221603840000,3280896,8239104),(300000,-1536000000000,3563520,8269824),(-66667,1024001280000,3563520,17280000),(-66667,1024001280000,3809280,17280000),(-89388,1372998303744,4620288,17280000),(100000,-1536000000000,4620288,17280000)]
    have hTest0 : error pf0 = 0 := by
      change piece pf0 0 + (0) = 0
      norm_num [piece, pf0, residual, xAt, nAt, abs, max_def, min_def]
    have hTest1 : error pf1 = 0 := by
      change piece pf1 0 + (piece pf1 1 + (piece pf1 2 + (0))) = 0
      norm_num [piece, pf1, residual, xAt, nAt, abs, max_def, min_def]
    have hTest2 : error pf2 = 0 := by
      change piece pf2 0 + (piece pf2 1 + (piece pf2 2 + (0))) = 0
      norm_num [piece, pf2, residual, xAt, nAt, abs, max_def, min_def]
    have hTest3 : error pf3 = 0 := by
      change piece pf3 0 + (piece pf3 1 + (piece pf3 2 + (0))) = 0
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
    have hTest9 : error pf9 = 0 := by
      change piece pf9 0 + (piece pf9 1 + (piece pf9 2 + (0))) = 0
      norm_num [piece, pf9, residual, xAt, nAt, abs, max_def, min_def]
    have hTest10 : error pf10 = 0 := by
      change piece pf10 0 + (piece pf10 1 + (piece pf10 2 + (0))) = 0
      norm_num [piece, pf10, residual, xAt, nAt, abs, max_def, min_def]
    have hTest11 : error pf11 = 0 := by
      change piece pf11 0 + (piece pf11 1 + (piece pf11 2 + (0))) = 0
      norm_num [piece, pf11, residual, xAt, nAt, abs, max_def, min_def]
    have hTest12 : error pf12 = 0 := by
      change piece pf12 0 + (piece pf12 1 + (0)) = 0
      norm_num [piece, pf12, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8, hTest9, hTest10, hTest11, hTest12] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,9,10,11,12,12,12,12,12,12,12,12] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,17280000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
      max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 16875 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 20).map check = (List.range 20).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 16875
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 17280000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,1471260510720),(1,2692189019520),(2,70503713280),(7,24435290880),(9,426887645184)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1471260510720),(1,2,2692189019520),(2,3,70503713280),(7,8,24435290880),(9,10,426887645184)]
    let W : ℤ := 11531508468480
    let kappa : ℤ := 11801818828800000000
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hCutData : pairs.map (fun e => (e.1, P e.1, (e.2 : ℤ))) = cuts := by rfl
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by rfl
    let A (l j : ℕ) : ℝ := ((4 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
            (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let Hq (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    let cutScore (t : ℕ) : ℝ := ((4 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 20, ((A (P t) (P q) - A (P t) (P (q + 1))) * Y q -
        (if t ≤ q then (1 : ℝ) else 0) * Hq q * U q)
    have hCuts : ∀ entry ∈ pairs, entry.1 < 20 ∧ S ≤ cutScore (entry.1) := by
      intro entry hEntry
      have he : entry = (0,1471260510720) ∨ entry = (1,2692189019520) ∨ entry = (2,70503713280) ∨ entry = (7,24435290880) ∨ entry = (9,426887645184) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 1 (by norm_num) ⟨3, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 2 (by norm_num) ⟨5, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 7 (by norm_num) ⟨12, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 9 (by norm_num) ⟨14, by norm_num, rfl⟩⟩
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
    let blocks : List Block := [(0,1,1,2,0,1),(1,2,2,3,1,2),(2,3,3,4,2,4),(3,4,4,5,4,5),(4,5,5,6,5,7),(5,6,6,7,7,9),(6,7,7,8,9,12),(7,8,8,9,12,13),(8,9,9,10,13,15),(9,5,10,12,15,20),(10,6,12,14,20,25),(11,7,14,16,25,32),(12,8,16,18,32,35),(13,9,18,20,35,40),(14,5,20,24,40,52),(15,3,24,32,52,80),(16,1,32,64,80,192),(17,1,64,128,192,448),(18,1,128,256,448,1024),(19,1,256,512,1024,2304)]
    let results : List (ℤ × ℤ × ℤ) := [(5407890808320,20120495915520,-1471260510720),(99142266263040,-63195520227840,-6855638549760),(-232078574407680,-139969405255680,-7067149689600),(1458243730944000,-195495242342400,-7067149689600),(457639326144000,-70024924569600,-7067149689600),(1470963666332160,-169645633597440,-7067149689600),(-621773008496640,107144610693120,-7067149689600),(9870084521256960,-1290680782110720,-7262632016640),(6110591078592000,-814164749798400,-7262632016640),(1383781016217600,-1255884927897600,-11531508468480),(3597830642165760,-2186817341829120,-11531508468480),(-369008270991360,-2997750027976704,-11531508468480),(21033471446507520,-5027028909686784,-11531508468480),(13837810162176000,-5976427032576000,-11531508468480),(6918905081088000,0,-11531508468480),(5535124064870400,0,-11531508468480),(7380165419827200,0,-11531508468480),(19188430091550720,0,-11531508468480),(47233058686894080,0,-11531508468480),(112178514381373440,0,-11531508468480)]
    have hBlockData : (List.range 20).map (fun q => (q, p q, P q, P (q + 1), g q, g (q + 1))) = blocks := by rfl
    have hResults : blocks.map rowTriple = results := by rfl
    let rowAt (q : ℕ) : ℤ × ℤ × ℤ := (results[q]?).getD (0, 0, 0)
    let Cfix (H : ℤ) : ℤ :=
      W * (23998004110080000000000000 * (4 + 21) * H -
        1769324847027978240000000000 * 67) + 3686093431308288000000 * kappa * H +
        24972948000 * ((List.range 20).map (fun i => (rowAt i).2.2 * (J i : ℤ) * b i)).sum
    let dRow (C : ℤ) (i : ℕ) : ℤ :=
      10000000 * (3696 * (rowAt i).1 + C * (rowAt i).2.1) * (J i : ℤ) ^ 2 +
        25572298752000 * (J i : ℤ) * (rowAt i).2.2 * m i -
        (if i = 20 - 1 then 5897749490093260800 * kappa else 0)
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
    let input (i : ℕ) : Entry := ((rowAt i).1, (rowAt i).2.1, (rowAt i).2.2, J i, m i, if i = 20 - 1 then 5897749490093260800 * kappa else 0)
    let inputs : List Entry := [(5407890808320,20120495915520,-1471260510720,11531520,600001,0),(99142266263040,-63195520227840,-6855638549760,3843840,251487,0),(-232078574407680,-139969405255680,-7067149689600,1921920,215492,0),(1458243730944000,-195495242342400,-7067149689600,1153152,148158,0),(457639326144000,-70024924569600,-7067149689600,768768,120285,0),(1470963666332160,-169645633597440,-7067149689600,549120,100000,0),(-621773008496640,107144610693120,-7067149689600,411840,100000,0),(9870084521256960,-1290680782110720,-7262632016640,320320,259063,0),(6110591078592000,-814164749798400,-7262632016640,256256,300000,0),(1383781016217600,-1255884927897600,-11531508468480,384384,-66667,0),(3597830642165760,-2186817341829120,-11531508468480,274560,-66667,0),(-369008270991360,-2997750027976704,-11531508468480,205920,-89388,0),(21033471446507520,-5027028909686784,-11531508468480,160160,100000,0),(13837810162176000,-5976427032576000,-11531508468480,128128,100000,0),(6918905081088000,0,-11531508468480,192192,100000,0),(5535124064870400,0,-11531508468480,240240,100000,0),(7380165419827200,0,-11531508468480,360360,100000,0),(19188430091550720,0,-11531508468480,180180,100000,0),(47233058686894080,0,-11531508468480,90090,100000,0),(112178514381373440,0,-11531508468480,45045,100000,69604170979728244377428951040000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,2,3,7,9,12,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-35959483071749470912290570947788800000,-184352448330841782735100488292761600000,-144749681388098601199165388095488000000,21576935580476117465748076285132800000,-9774436633395372767651662135296000000,2688218493395438009654968320000000000,-9997368284436463671784243200000000000,12229061698787969692253327405875200000,-3399021941993424279507566592000000000,1396887949367888228750422054010880000,3236125535784785165001098998579200000,-4546640525070066039499551827558400000,5686331903112004841024520192000000000,-2634606292440319126539337728000000000,3778330454999113265565401088000000000,4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-62519801376604907004493824000000000000]
    have hFixed0 : Cfix 24 = 31363994790098118809482092992475955200000 := by rfl
    have hLiteral0 : inputs.map (coeff 7392) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 7392) = row0 := by
      change (List.range 20).map (coeff 7392 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 7).map (discrepancy row0 G0)).sum +
        max 0 (31363994790098118809482092992475955200000 + ((List.range 7).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 7).map (discrepancy row0 G0) = List.replicate 7 0 := by rfl
      have hs : (List.range 7).map (support row0 G0) = [0,-98444207408669511980543660748334694400000,-77296329861244653040354317242990592000000,16850059335148946384876772261888000000000,71046499883168912390952391508439859200000,1457543701393999103001980672409600000000,51493825940010148566177546240000000000000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,1,2,3,7,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [-196851694435569782047427788800000,-196901651940266756087776062052761600000,-151698372368530787211899974975488000000,18083050835504759744314603261132800000,-10330651398613120175044659511296000000,2000712515902240790654484480000000000,-9753122739800722554507755520000000000,10449200137675299021233623085875200000,-4117576336003962380325224448000000000,-1097015987710859921184821209989120000,1020551279153885611317724918579200000,-6255049103738768141549073491558400000,3953251259360291461074518016000000000,-3953254608338361915631730688000000000,3778330454999113265565401088000000000,4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-62519801376604907004493824000000000000]
    have hFixed1 : Cfix 27 = 182626804448738979476932256192475955200000 := by rfl
    have hLiteral1 : inputs.map (coeff 8736) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 8736) = row1 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 5).map (discrepancy row1 G1)).sum +
        max 0 (182626804448738979476932256192475955200000 + ((List.range 5).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 5).map (discrepancy row1 G1) = List.replicate 5 0 := by rfl
      have hs : (List.range 5).map (support row1 G1) = [0,-105145482136102447750872417136174694400000,-81006930844795440371154586636910592000000,-14433015154856352491914238361600000,-600044761416461769278341188157440000] := by rfl
      rw [hd, hs] <;> rfl
    let theta : ℝ := 32 * (h - 1 / 4)
    have hTheta0 : 0 ≤ theta := by dsimp only [theta]; linarith only [hh0]
    have hTheta1 : theta ≤ 1 := by dsimp only [theta]; linarith only [hh1]
    have hhInterp : h = (1 - theta) * (((24 : ℤ) : ℝ) / 96) + theta * (((27 : ℤ) : ℝ) / 96) := by
      norm_num [theta] <;> ring
    have hcInterp : c = (1 - theta) * (((7392 : ℤ) : ℝ) / 11088) + theta * (((8736 : ℤ) : ℝ) / 11088) := by
      rw [hc]
      norm_num [theta] <;> ring
    have hBound := long_analytical_mixed_aligned_score_of_grouped_endpoints
      4 20 (by norm_num) P p D g id J hFirst hLast hMono hBlocks hG hScale
      pairs hPositive Y U S h c theta hY ((hData 19 (by norm_num)).2.1)
      m b l r hU hBox W 67 kappa 24 7392 27 8736 (by norm_num [kappa])
      hTheta0 hTheta1 hhInterp hcInterp
      cuts blocks results hCutData hBlockData
      7 5 G0 G1 row0 row1 (31363994790098118809482092992475955200000) (182626804448738979476932256192475955200000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r0_j17
#check Frankl.Literature.long_auto_a_r0_j17
