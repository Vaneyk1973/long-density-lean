import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r2_j25 (h c : ℝ) (hh0 : 9 / 32 ≤ h) (hh1 : h ≤ 1 / 3)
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
      (fun i : ℕ => (([0,0,120,900,1380,1716,1794,1794,3486,3630,7212,7434,7434,7434,7434,7434,7434,7434,7434,7434] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([258,984,1914,3750,4728,4728,5472,6954,6954,6954,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,120,900,1380,1716,1794,1794,3486,3630,7212,7434,7434,7434,7434,7434,7434,7434,7434,7434] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([258,984,1914,3750,4728,4728,5472,6954,6954,6954,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([600001,400001,279488,133334,100000,100000,100000,69167,51124,-66667,-66667,-100000,-100000,-100000,-100000,-22938,0,0,0,0] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([-264192,-960000,39383040000,255997440000,384000000000,384000000000,384000000000,443199360000,571682512896,1024001280000,1024001280000,1536000000000,1536000000000,1536000000000,1536000000000,352327680000,0,0,0,0] : List ℤ)[i]?).getD 0)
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
    let pf0 : Profile := (600001,-264192,[0,264192],[0],[6])
    let pf1 : Profile := (400001,-960000,[0,960000,1007616],[0,6],[4,1])
    let pf2 : Profile := (279488,39383040000,[122880,960000,1920000,1959936],[0,0,0],[6,4,3])
    let pf3 : Profile := (133334,255997440000,[921600,960000,3840000],[6,0],[1,4])
    let pf4 : Profile := (100000,384000000000,[1413120,3840000,4841472],[0,0],[4,2])
    let pf5 : Profile := (100000,384000000000,[1757184,3840000,4841472],[0,0],[4,2])
    let pf6 : Profile := (100000,384000000000,[1837056,3840000,5603328],[0,0],[4,2])
    let pf7 : Profile := (69167,443199360000,[1837056,1920000,4320000,5760000,7120896],[5,0,0,3],[1,3,2,2])
    let pf8 : Profile := (51124,571682512896,[3569664,3840000,5760000,7120896],[0,0,3],[3,2,2])
    let pf9 : Profile := (-66667,1024001280000,[3569664,3840000,15360000,20480000],[4,0,0],[1,2,0])
    let pf10 : Profile := (-66667,1024001280000,[3717120,3840000,15360000,20480000],[4,0,0],[1,2,0])
    let pf11 : Profile := (-100000,1536000000000,[7385088,15360000,20480000],[0,0],[2,0])
    let pf12 : Profile := (-100000,1536000000000,[7612416,15360000,20480000],[0,0],[2,0])
    let pf13 : Profile := (-22938,352327680000,[7612416,15360000,20480000],[0,0],[1,0])
    let pf14 : Profile := (0,0,[7612416,20480000],[0],[0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10, pf11, pf12, pf13, pf14]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(600001,-264192,0,264192),(400001,-960000,0,1007616),(279488,39383040000,122880,1959936),(133334,255997440000,921600,3840000),(100000,384000000000,1413120,4841472),(100000,384000000000,1757184,4841472),(100000,384000000000,1837056,5603328),(69167,443199360000,1837056,7120896),(51124,571682512896,3569664,7120896),(-66667,1024001280000,3569664,20480000),(-66667,1024001280000,3717120,20480000),(-100000,1536000000000,7385088,20480000),(-100000,1536000000000,7612416,20480000),(-22938,352327680000,7612416,20480000),(0,0,7612416,20480000)]
    have hTest0 : error pf0 = 0 := by
      change piece pf0 0 + (0) = 0
      norm_num [piece, pf0, residual, xAt, nAt, abs, max_def, min_def]
    have hTest1 : error pf1 = 0 := by
      change piece pf1 0 + (piece pf1 1 + (0)) = 0
      norm_num [piece, pf1, residual, xAt, nAt, abs, max_def, min_def]
    have hTest2 : error pf2 = 0 := by
      change piece pf2 0 + (piece pf2 1 + (piece pf2 2 + (0))) = 0
      norm_num [piece, pf2, residual, xAt, nAt, abs, max_def, min_def]
    have hTest3 : error pf3 = 0 := by
      change piece pf3 0 + (piece pf3 1 + (0)) = 0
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
      change piece pf7 0 + (piece pf7 1 + (piece pf7 2 + (piece pf7 3 + (0)))) = 0
      norm_num [piece, pf7, residual, xAt, nAt, abs, max_def, min_def]
    have hTest8 : error pf8 = 0 := by
      change piece pf8 0 + (piece pf8 1 + (piece pf8 2 + (0))) = 0
      norm_num [piece, pf8, residual, xAt, nAt, abs, max_def, min_def]
    have hTest9 : error pf9 = 0 := by
      change piece pf9 0 + (piece pf9 1 + (piece pf9 2 + (0))) = 0
      norm_num [piece, pf9, residual, xAt, nAt, abs, max_def, min_def]
    have hTest10 : error pf10 = 0 := by
      change piece pf10 0 + (piece pf10 1 + (piece pf10 2 + (0))) = 0
      norm_num [piece, pf10, residual, xAt, nAt, abs, max_def, min_def]
    have hTest11 : error pf11 = 0 := by
      change piece pf11 0 + (piece pf11 1 + (0)) = 0
      norm_num [piece, pf11, residual, xAt, nAt, abs, max_def, min_def]
    have hTest12 : error pf12 = 0 := by
      change piece pf12 0 + (piece pf12 1 + (0)) = 0
      norm_num [piece, pf12, residual, xAt, nAt, abs, max_def, min_def]
    have hTest13 : error pf13 = 0 := by
      change piece pf13 0 + (piece pf13 1 + (0)) = 0
      norm_num [piece, pf13, residual, xAt, nAt, abs, max_def, min_def]
    have hTest14 : error pf14 = 0 := by
      change piece pf14 0 + (0) = 0
      norm_num [piece, pf14, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8, hTest9, hTest10, hTest11, hTest12, hTest13, hTest14] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,9,10,11,12,12,12,13,14,14,14,14] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,20480000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
      max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 20000 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 20).map check = (List.range 20).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 20000
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 20480000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,1678608771840),(1,416639583360),(3,542566664640),(7,3499816320),(10,342209387520),(12,169677668160)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1678608771840),(1,2,416639583360),(3,4,542566664640),(7,8,3499816320),(10,12,342209387520),(12,16,169677668160)]
    let W : ℤ := 11531508468480
    let kappa : ℤ := 13738768243200000000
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
      have he : entry = (0,1678608771840) ∨ entry = (1,416639583360) ∨ entry = (3,542566664640) ∨ entry = (7,3499816320) ∨ entry = (10,342209387520) ∨ entry = (12,169677668160) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 1 (by norm_num) ⟨3, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 3 (by norm_num) ⟨7, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 7 (by norm_num) ⟨12, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 10 (by norm_num) ⟨15, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 12 (by norm_num) ⟨16, by norm_num, rfl⟩⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(2919711674880,19705799393280,-1678608771840),(255517288266240,-26372032727040,-2511887938560),(95900271667200,45492030904320,-2511887938560),(1744443142041600,-447595487539200,-4682154597120),(886938442790400,-274668871276800,-4682154597120),(2071982429637120,-653093712311040,-4682154597120),(179585342576640,-460652304752640,-4682154597120),(10972755401287680,-1923642778337280,-4710153127680),(7488929678630400,-1172299743014400,-4710153127680),(3839468938905600,-554387971737600,-4710153127680),(4966111358208000,-2338209870796800,-8816665777920),(1455366017064960,-2561500043182080,-8816665777920),(21033471446507520,-8425080543559680,-11531508468480),(13837810162176000,-8937002954880000,-11531508468480),(6918905081088000,-6277016858112000,-11531508468480),(5535124064870400,-2258749118545920,-11531508468480),(7380165419827200,0,-11531508468480),(19188430091550720,0,-11531508468480),(47233058686894080,0,-11531508468480),(112178514381373440,0,-11531508468480)]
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
    let inputs : List Entry := [(2919711674880,19705799393280,-1678608771840,11531520,600001,0),(255517288266240,-26372032727040,-2511887938560,3843840,400001,0),(95900271667200,45492030904320,-2511887938560,1921920,279488,0),(1744443142041600,-447595487539200,-4682154597120,1153152,133334,0),(886938442790400,-274668871276800,-4682154597120,768768,100000,0),(2071982429637120,-653093712311040,-4682154597120,549120,100000,0),(179585342576640,-460652304752640,-4682154597120,411840,100000,0),(10972755401287680,-1923642778337280,-4710153127680,320320,69167,0),(7488929678630400,-1172299743014400,-4710153127680,256256,51124,0),(3839468938905600,-554387971737600,-4710153127680,384384,-66667,0),(4966111358208000,-2338209870796800,-8816665777920,274560,-66667,0),(1455366017064960,-2561500043182080,-8816665777920,205920,-100000,0),(21033471446507520,-8425080543559680,-11531508468480,160160,-100000,0),(13837810162176000,-8937002954880000,-11531508468480,128128,-100000,0),(6918905081088000,-6277016858112000,-11531508468480,192192,-100000,0),(5535124064870400,-2258749118545920,-11531508468480,240240,-22938,0),(7380165419827200,0,-11531508468480,360360,0,0),(19188430091550720,0,-11531508468480,180180,0,0),(47233058686894080,0,-11531508468480,90090,0,0),(112178514381373440,0,-11531508468480,45045,0,81027813400842284485375426560000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,3,7,8,9,10,15,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-53733220022575143379707545360793600000,6731630659579260579533468939059200000,-6731683466265475506991598351155200000,15330016851658282694523641061703680000,-4012059928097765601331642368000000000,-687013111667695052767887360000000000,-10630938996392102259861749760000000000,21700407887170079378348065790361600000,9872964513326422703076257468252160000,16897699789695384448039471105966080000,2565055010329132258048256822476800000,-2565046050407776862915788800000000000,5784413840495906251603968000000000000,-642563709001572289685225472000000000,-5141878039644921083228848128000000000,2043671238967014035890996720435200000,35421848015616686864675635200000000000,23024201210150846462039162880000000000,14168739206246674745870254080000000000,-72615124497133321355014963200000000000]
    have hFixed0 : Cfix 27 = -378470502150586446010631375388766371840000 := by rfl
    have hLiteral0 : inputs.map (coeff 8736) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 8736) = row0 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 8).map (discrepancy row0 G0)).sum +
        max 0 (-378470502150586446010631375388766371840000 + ((List.range 8).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 8).map (discrepancy row0 G0) = List.replicate 8 0 := by rfl
      have hs : (List.range 8).map (support row0 G0) = [0,-6336802345791294975529451520000000,18058127699177108855901388800000000,150904636447380731997032449506174566400000,68656595225671943477192294434225520640000,117506604337541703451666482070888120320000,-140861136108652404557751307468800000,40866703476958015069221713608704000000000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,3,5,6,7,8,9,10,11,12,14,15,16,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [4963683171160820278502963439206400000,-1996519877380500704380668660940800000,-2967645839031186197331643151155200000,1997663021343326794259520741703680000,-7648262387171253115366146048000000000,-5098226273633785576433909760000000000,-12381101266713407105909391360000000000,17279203865837822927883092990361600000,8148577379868475758437445308252160000,15062884201800172618870769665966080000,-1383207682707485740746495177523200000,-4998031126543975881218457600000000000,943468265945058727742668800000000000,-3929021161308935118989033472000000000,-10335519029296555479508451328000000000,-876488794999561873238424079564800000,35421848015616686864675635200000000000,23024201210150846462039162880000000000,14168739206246674745870254080000000000,-72615124497133321355014963200000000000]
    have hFixed1 : Cfix 32 = -90666936820203636227548367388766371840000 := by rfl
    have hLiteral1 : inputs.map (coeff 10976) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 10976) = row1 := by
      change (List.range 20).map (coeff 10976 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 13).map (discrepancy row1 G1)).sum +
        max 0 (-90666936820203636227548367388766371840000 + ((List.range 13).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 13).map (discrepancy row1 G1) = List.replicate 13 0 := by rfl
      have hs : (List.range 13).map (support row1 G1) = [-57905430103994785121804746752000000,-7797827124842538323127142922688921600000,-8748556285555576049160589148160000000000,-22211695672483852348001448099840000000000,120159583683036220640499028654974566400000,56665207099605380424173994673585520640000,104747296739318400391627332257128120320000,-9975693807686387162263723220297318400000,-37155363394727916700978013798400000000000,-22194600224135057092525474971648000000000,-76834248463790593434665827172352000000000,-6515817702026742965654444607484723200000,-2498308095488141583958671360000000000] := by rfl
      rw [hd, hs] <;> rfl
    let theta : ℝ := (96 / 5) * (h - 9 / 32)
    have hTheta0 : 0 ≤ theta := by dsimp only [theta]; linarith only [hh0]
    have hTheta1 : theta ≤ 1 := by dsimp only [theta]; linarith only [hh1]
    have hhInterp : h = (1 - theta) * (((27 : ℤ) : ℝ) / 96) + theta * (((32 : ℤ) : ℝ) / 96) := by
      norm_num [theta] <;> ring
    have hcInterp : c = (1 - theta) * (((8736 : ℤ) : ℝ) / 11088) + theta * (((10976 : ℤ) : ℝ) / 11088) := by
      rw [hc]
      norm_num [theta] <;> ring
    have hBound := long_analytical_mixed_aligned_score_of_grouped_endpoints
      4 20 (by norm_num) P p D g id J hFirst hLast hMono hBlocks hG hScale
      pairs hPositive Y U S h c theta hY ((hData 19 (by norm_num)).2.1)
      m b l r hU hBox W 67 kappa 27 8736 32 10976 (by norm_num [kappa])
      hTheta0 hTheta1 hhInterp hcInterp
      cuts blocks results hCutData hBlockData
      8 13 G0 G1 row0 row1 (-378470502150586446010631375388766371840000) (-90666936820203636227548367388766371840000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r2_j25
#check Frankl.Literature.long_auto_a_r2_j25
