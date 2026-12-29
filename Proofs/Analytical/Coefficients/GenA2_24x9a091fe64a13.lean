import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r2_j24 (h c : ℝ) (hh0 : 9 / 32 ≤ h) (hh1 : h ≤ 1 / 3)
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
      (fun i : ℕ => (([0,0,120,900,1380,1716,1794,1794,3486,3630,4488,7434,7434,7434,7434,7434,7434,7434,7434,7434] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([258,984,1914,3750,4728,4728,5472,7212,7212,7212,7212,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,120,900,1380,1716,1794,1794,3486,3630,4488,7434,7434,7434,7434,7434,7434,7434,7434,7434] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([258,984,1914,3750,4728,4728,5472,7212,7212,7212,7212,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([600001,400001,279488,133333,100000,100000,100000,56717,33276,33276,-66667,-89184,-100000,-100000,-100000,-80808,0,0,0,0] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([-264192,-960000,39383040000,256000320000,384000000000,384000000000,384000000000,467103360000,640218611712,640218611712,1024001280000,1369863979008,1536000000000,1536000000000,1536000000000,1241210880000,0,0,0,0] : List ℤ)[i]?).getD 0)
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
    let pf3 : Profile := (133333,256000320000,[921600,960000,3840000],[6,0],[1,4])
    let pf4 : Profile := (100000,384000000000,[1413120,3840000,4841472],[0,0],[4,2])
    let pf5 : Profile := (100000,384000000000,[1757184,3840000,4841472],[0,0],[4,2])
    let pf6 : Profile := (100000,384000000000,[1837056,3840000,5603328],[0,0],[4,2])
    let pf7 : Profile := (56717,467103360000,[1837056,1920000,5120000,6720000,7385088],[5,0,0,3],[1,3,2,3])
    let pf8 : Profile := (33276,640218611712,[3569664,3840000,6720000,7385088],[0,0,3],[3,2,3])
    let pf9 : Profile := (-66667,1024001280000,[3717120,3840000,15360000,20480000],[4,0,0],[1,2,0])
    let pf10 : Profile := (-89184,1369863979008,[4595712,5120000,15360000,20480000],[4,0,0],[1,2,0])
    let pf11 : Profile := (-100000,1536000000000,[7612416,15360000,20480000],[0,0],[2,0])
    let pf12 : Profile := (-80808,1241210880000,[7612416,15360000,20480000],[0,0],[1,0])
    let pf13 : Profile := (0,0,[7612416,20480000],[0],[0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10, pf11, pf12, pf13]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(600001,-264192,0,264192),(400001,-960000,0,1007616),(279488,39383040000,122880,1959936),(133333,256000320000,921600,3840000),(100000,384000000000,1413120,4841472),(100000,384000000000,1757184,4841472),(100000,384000000000,1837056,5603328),(56717,467103360000,1837056,7385088),(33276,640218611712,3569664,7385088),(-66667,1024001280000,3717120,20480000),(-89184,1369863979008,4595712,20480000),(-100000,1536000000000,7612416,20480000),(-80808,1241210880000,7612416,20480000),(0,0,7612416,20480000)]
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
      change piece pf13 0 + (0) = 0
      norm_num [piece, pf13, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8, hTest9, hTest10, hTest11, hTest12, hTest13] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,8,9,10,11,11,11,12,13,13,13,13] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,20480000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
      max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 20000 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 20).map check = (List.range 20).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 20000
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 20480000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,1678608771840),(1,416639583360),(3,490637347200),(9,43674478848),(10,203416973760),(12,261207666720)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1678608771840),(1,2,416639583360),(3,4,490637347200),(9,10,43674478848),(10,12,203416973760),(12,16,261207666720)]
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
      have he : entry = (0,1678608771840) ∨ entry = (1,416639583360) ∨ entry = (3,490637347200) ∨ entry = (9,43674478848) ∨ entry = (10,203416973760) ∨ entry = (12,261207666720) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 1 (by norm_num) ⟨3, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 3 (by norm_num) ⟨7, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 9 (by norm_num) ⟨14, by norm_num, rfl⟩⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(2919711674880,19705799393280,-1678608771840),(255517288266240,-26372032727040,-2511887938560),(95900271667200,45492030904320,-2511887938560),(1769369214412800,-439286796748800,-4474437327360),(924327551347200,-257012903347200,-4474437327360),(2124327181616640,-623390142735360,-4474437327360),(249378345216000,-395844516587520,-4474437327360),(11074584627025920,-1975979919513600,-4474437327360),(7616216210803200,-1199702093990400,-4474437327360),(3767098503168000,-651914648985600,-4911182115840),(5704209266595840,-2004684778736640,-7352185800960),(2439496561582080,-1964192104562688,-7352185800960),(21033471446507520,-8765234995765248,-11531508468480),(13837810162176000,-9169230816345600,-11531508468480),(6918905081088000,-5937581031782400,-11531508468480),(5535124064870400,-3477196459376640,-11531508468480),(7380165419827200,0,-11531508468480),(19188430091550720,0,-11531508468480),(47233058686894080,0,-11531508468480),(112178514381373440,0,-11531508468480)]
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
    let inputs : List Entry := [(2919711674880,19705799393280,-1678608771840,11531520,600001,0),(255517288266240,-26372032727040,-2511887938560,3843840,400001,0),(95900271667200,45492030904320,-2511887938560,1921920,279488,0),(1769369214412800,-439286796748800,-4474437327360,1153152,133333,0),(924327551347200,-257012903347200,-4474437327360,768768,100000,0),(2124327181616640,-623390142735360,-4474437327360,549120,100000,0),(249378345216000,-395844516587520,-4474437327360,411840,100000,0),(11074584627025920,-1975979919513600,-4474437327360,320320,56717,0),(7616216210803200,-1199702093990400,-4474437327360,256256,33276,0),(3767098503168000,-651914648985600,-4911182115840,384384,33276,0),(5704209266595840,-2004684778736640,-7352185800960,274560,-66667,0),(2439496561582080,-1964192104562688,-7352185800960,205920,-89184,0),(21033471446507520,-8765234995765248,-11531508468480,160160,-100000,0),(13837810162176000,-9169230816345600,-11531508468480,128128,-100000,0),(6918905081088000,-5937581031782400,-11531508468480,192192,-100000,0),(5535124064870400,-3477196459376640,-11531508468480,240240,-80808,0),(7380165419827200,0,-11531508468480,360360,0,0),(19188430091550720,0,-11531508468480,180180,0,0),(47233058686894080,0,-11531508468480,90090,0,0),(112178514381373440,0,-11531508468480,45045,0,81027813400842284485375426560000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,3,7,8,9,10,11,15,16,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-53733220022575143379707545360793600000,6731630659579260579533468939059200000,-6731683466265475506991598351155200000,18337129188839259048737061187092480000,-1875415582987014665316335616000000000,970481457524279020596756480000000000,-9014376714364658272488652800000000000,22207306162302855271944713089843200000,10626992191781929350463873540423680000,10550665581808582505424749466746880000,6132446977165128511603016623718400000,5854085168099241332677017600000,5022164766666511768419827712000000000,-975618006982763470248738816000000000,-4046558295052657641645932544000000000,-21539361779670429159181516800000,35421848015616686864675635200000000000,23024201210150846462039162880000000000,14168739206246674745870254080000000000,-72615124497133321355014963200000000000]
    have hFixed0 : Cfix 27 = -391861947804238689067958906382943518720000 := by rfl
    have hLiteral0 : inputs.map (coeff 8736) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 8736) = row0 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 10).map (discrepancy row0 G0)).sum +
        max 0 (-391861947804238689067958906382943518720000 + ((List.range 10).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 10).map (discrepancy row0 G0) = List.replicate 10 0 := by rfl
      have hs : (List.range 10).map (support row0 G0) = [0,-6336802345791294975529451520000000,31566818808794494243233109691596800000000,160159092042528192221265270803949158400000,76641867687131274475545455973535580160000,76091400176003497029123293154178498560000,44227207599314906825680955890257100800000,-42234663332409631920558283161600000,-160123615470069970369355395891200000,-2498308095488141583958671360000000000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,3,5,6,7,8,9,10,11,12,13,14,15,16,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [4963683171160820278502963439206400000,-1996519877380500704380668660940800000,-2967645839031186197331643151155200000,5252263120506243411331856707092480000,-5277879600188669708872974336000000000,-3240103870182075348937605120000000000,-10518313915367196020283801600000000000,17665813082295272922157577089843200000,8862297737836125923118014980423680000,8393073388408386378017276826746880000,2747369263637637069252527023718400000,-1865639274356422866547667002982400000,-14229288353411263950225408000000000,-4347473997234021474056011776000000000,-8959348068142173206750429184000000000,-4495416821445347642132352781516800000,35421848015616686864675635200000000000,23024201210150846462039162880000000000,14168739206246674745870254080000000000,-72615124497133321355014963200000000000]
    have hFixed1 : Cfix 32 = -104058382473855879284875898382943518720000 := by rfl
    have hLiteral1 : inputs.map (coeff 10976) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 10976) = row1 := by
      change (List.range 20).map (coeff 10976 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 14).map (discrepancy row1 G1)).sum +
        max 0 (-104058382473855879284875898382943518720000 + ((List.range 14).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 14).map (discrepancy row1 G1) = List.replicate 14 0 := by rfl
      have hs : (List.range 14).map (support row1 G1) = [-57905430103994785121804746752000000,-35350741961748290606742327892377600000,-5560018241232441298776930385920000000000,-18869855164168749660389140070400000000000,127405843949513508314600445971949158400000,63914891285274140157527124038815580160000,60530845277201282558260600474498498560000,19814027129354638543449224895057100800000,-13869162365565647589915356500171161600000,-105780529619259336205975683072000000000,-32319121695437715638132391542784000000000,-66603793538568915618982690553856000000000,-33418928650624714371611910577795891200000,-2498308095488141583958671360000000000] := by rfl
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
      10 14 G0 G1 row0 row1 (-391861947804238689067958906382943518720000) (-104058382473855879284875898382943518720000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r2_j24
#check Frankl.Literature.long_auto_a_r2_j24
