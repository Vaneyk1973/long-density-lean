import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r0_j21 (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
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
      (fun i : ℕ => (([0,0,0,0,1014,3300,3300,3300,3480,3720,4512,4512,4512,4512,4512,4512,4512,4512,4512,4512] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([168,534,1020,2448,2742,4878,5442,8046,8076,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,0,0,1014,3300,3300,3300,3480,3720,4512,4512,4512,4512,4512,4512,4512,4512,4512,4512] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([168,534,1020,2448,2742,4878,5442,8046,8076,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([600001,499999,399999,300000,216263,-108333,-108333,0,0,-66667,-66667,-89388,100000,100000,100000,100000,100000,100000,100000,100000] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([-172032,0,0,0,160775018496,1183998720000,1183998720000,768000000000,768000000000,1024001280000,1024001280000,1372998303744,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000] : List ℤ)[i]?).getD 0)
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
    let pf1 : Profile := (499999,0,[0,546816],[0],[5])
    let pf2 : Profile := (399999,0,[0,1044480],[0],[4])
    let pf3 : Profile := (300000,0,[0,2506752],[0],[3])
    let pf4 : Profile := (216263,160775018496,[1038336,1920000,2807808],[0,0],[4,3])
    let pf5 : Profile := (-108333,1183998720000,[3379200,3840000,4995072],[4,0],[2,2])
    let pf6 : Profile := (-108333,1183998720000,[3379200,3840000,5572608],[4,0],[2,2])
    let pf7 : Profile := (0,768000000000,[3379200,7680000,8239104],[0,0],[3,1])
    let pf8 : Profile := (0,768000000000,[3563520,7680000,8269824],[0,0],[3,1])
    let pf9 : Profile := (-66667,1024001280000,[3563520,3840000,15360000,17280000],[4,0,0],[1,2,0])
    let pf10 : Profile := (-66667,1024001280000,[3809280,3840000,15360000,17280000],[4,0,0],[1,2,0])
    let pf11 : Profile := (-89388,1372998303744,[4620288,5120000,15360000,17280000],[4,0,0],[1,2,0])
    let pf12 : Profile := (100000,-1536000000000,[4620288,15360000,17280000],[0,2],[0,1])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10, pf11, pf12]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(600001,-172032,0,172032),(499999,0,0,546816),(399999,0,0,1044480),(300000,0,0,2506752),(216263,160775018496,1038336,2807808),(-108333,1183998720000,3379200,4995072),(-108333,1183998720000,3379200,5572608),(0,768000000000,3379200,8239104),(0,768000000000,3563520,8269824),(-66667,1024001280000,3563520,17280000),(-66667,1024001280000,3809280,17280000),(-89388,1372998303744,4620288,17280000),(100000,-1536000000000,4620288,17280000)]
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
      change piece pf3 0 + (0) = 0
      norm_num [piece, pf3, residual, xAt, nAt, abs, max_def, min_def]
    have hTest4 : error pf4 = 0 := by
      change piece pf4 0 + (piece pf4 1 + (0)) = 0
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
    let pairs : List (ℕ × ℕ) := [(0,1461550970880),(1,351982350720),(3,488622214080),(4,14428237824),(5,531462771840),(7,244770926400),(10,182701559040)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1461550970880),(1,2,351982350720),(3,4,488622214080),(4,5,14428237824),(5,6,531462771840),(7,8,244770926400),(10,12,182701559040)]
    let W : ℤ := 11531508468480
    let kappa : ℤ := 12286257984000000000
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
      have he : entry = (0,1461550970880) ∨ entry = (1,351982350720) ∨ entry = (3,488622214080) ∨ entry = (4,14428237824) ∨ entry = (5,531462771840) ∨ entry = (7,244770926400) ∨ entry = (10,182701559040) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 1 (by norm_num) ⟨3, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 3 (by norm_num) ⟨7, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 4 (by norm_num) ⟨9, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 5 (by norm_num) ⟨10, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 7 (by norm_num) ⟨12, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 10 (by norm_num) ⟨15, by norm_num, rfl⟩⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(5524405286400,20139914995200,-1461550970880),(267986689850880,-25771632606720,-2165515672320),(120839074836480,52401071923200,-2165515672320),(1811901150259200,-452819266099200,-4120004528640),(975140041075200,-264841363987200,-4192145717760),(1391892956213760,-988588733932800,-7380922348800),(-727200621987840,-1040432185368576,-7380922348800),(8973054776125440,-3081143692763136,-9339089760000),(4989303897177600,-2858795901561600,-9339089760000),(2173051751270400,-1930384981324800,-9339089760000),(3597830642165760,-2046341333836800,-11531508468480),(-369008270991360,-2829367105044480,-11531508468480),(21033471446507520,-2665981149511680,-11531508468480),(13837810162176000,-2937841069363200,-11531508468480),(6918905081088000,-2104721960140800,-11531508468480),(5535124064870400,0,-11531508468480),(7380165419827200,0,-11531508468480),(19188430091550720,0,-11531508468480),(47233058686894080,0,-11531508468480),(112178514381373440,0,-11531508468480)]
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
    let inputs : List Entry := [(5524405286400,20139914995200,-1461550970880,11531520,600001,0),(267986689850880,-25771632606720,-2165515672320,3843840,499999,0),(120839074836480,52401071923200,-2165515672320,1921920,399999,0),(1811901150259200,-452819266099200,-4120004528640,1153152,300000,0),(975140041075200,-264841363987200,-4192145717760,768768,216263,0),(1391892956213760,-988588733932800,-7380922348800,549120,-108333,0),(-727200621987840,-1040432185368576,-7380922348800,411840,-108333,0),(8973054776125440,-3081143692763136,-9339089760000,320320,0,0),(4989303897177600,-2858795901561600,-9339089760000,256256,0,0),(2173051751270400,-1930384981324800,-9339089760000,384384,-66667,0),(3597830642165760,-2046341333836800,-11531508468480,274560,-66667,0),(-369008270991360,-2829367105044480,-11531508468480,205920,-89388,0),(21033471446507520,-2665981149511680,-11531508468480,160160,100000,0),(13837810162176000,-2937841069363200,-11531508468480,128128,100000,0),(6918905081088000,-2104721960140800,-11531508468480,192192,100000,0),(5535124064870400,0,-11531508468480,240240,100000,0),(7380165419827200,0,-11531508468480,360360,100000,0),(19188430091550720,0,-11531508468480,180180,100000,0),(47233058686894080,0,-11531508468480,90090,100000,0),(112178514381373440,0,-11531508468480,45045,100000,72461271760290254408594227200000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,3,5,7,10,12,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-33478021417443780179979073172275200000,11766776897280578216011075525017600000,-11767137705718772862277859357491200000,8092783867702828413436821504000000000,-8092762871398738200474215440711680000,4705364174220719652882975031296000000,-9182267230856988222497413398528000000,10659209069365360263558070272000000000,-1767596553881379045466177536000000000,-3096437730017260885356513853440000000,4018903601267629183144494838579200000,-4018855502820949900753400915558400000,10163205689010460065320140800000000000,1052804986395654313639673856000000000,-1968485687227040244606959616000000000,4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-65376902157166917035659100160000000000]
    have hFixed0 : Cfix 24 = -76487441091430881023764897800954839040000 := by rfl
    have hLiteral0 : inputs.map (coeff 7392) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 7392) = row0 := by
      change (List.range 20).map (coeff 7392 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 7).map (discrepancy row0 G0)).sum +
        max 0 (-76487441091430881023764897800954839040000 + ((List.range 7).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 7).map (discrepancy row0 G0) = List.replicate 7 0 := by rfl
      have hs : (List.range 7).map (support row0 G0) = [0,0,51398952412841332459642929807360000,-14773780086899686279727646611865600000000,46627976323865231797188858489077760000000,811661287712890349709950976000000000,44075038335353372519114342400000000000000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,3,5,7,10,12,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [2515970519969073466198002027724800000,6649112484312439035977109445017600000,-9165720237575733425776048157491200000,12365457490909134323712000000000,-10196423503602256697452717072711680000,699008988716621892648274231296000000,-11554023720782056289898256662528000000,6410281449907388892321939456000000000,-4290673556607249632282542080000000000,-6929746497455654141928344125440000000,1945652629269973996396283638579200000,-5631303168353449068485440595558400000,9244102097240283998878433280000000000,404595084831424877307101184000000000,-3013361349449977246456479744000000000,4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-65376902157166917035659100160000000000]
    have hFixed1 : Cfix 27 = 80132432530763748452120158199045160960000 := by rfl
    have hLiteral1 : inputs.map (coeff 8736) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 8736) = row1 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 6).map (discrepancy row1 G1)).sum +
        max 0 (80132432530763748452120158199045160960000 + ((List.range 6).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 6).map (discrepancy row1 G1) = List.replicate 6 0 := by rfl
      have hs : (List.range 6).map (support row1 G1) = [0,-10339160894078792509354850867761643520000,-35821548615815933510924942023065600000000,-17893715607458515360626881907916800000000,-16629655232344639525266276189890150400000,-1511664297578755307392204800000000000] := by rfl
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
      7 6 G0 G1 row0 row1 (-76487441091430881023764897800954839040000) (80132432530763748452120158199045160960000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r0_j21
#check Frankl.Literature.long_auto_a_r0_j21
