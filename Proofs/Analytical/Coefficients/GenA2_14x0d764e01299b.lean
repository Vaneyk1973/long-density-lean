import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r2_j14 (h c : ℝ) (hh0 : 9 / 32 ≤ h) (hh1 : h ≤ 1 / 3)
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
      (fun i : ℕ => (([0,0,0,0,1380,1716,1794,1794,3486,3630,4488,4686,4686,4686,4686,4686,4686,4686,4686,4686] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([588,900,900,900,6096,7662,8130,9810,9810,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,0,0,1380,1716,1794,1794,3486,3630,4488,4686,4686,4686,4686,4686,4686,4686,4686,4686] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([588,900,900,900,6096,7662,8130,9810,9810,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([500000,420833,420833,420833,100000,33333,33333,100000,100000,-66667,-66667,-89184,-19507,0,-69669,0,0,0,0,0] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([0,0,0,0,384000000000,512000640000,512000640000,0,0,1024001280000,1024001280000,1369863979008,299627520000,0,1070115840000,0,0,0,0,0] : List ℤ)[i]?).getD 0)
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
    let pf0 : Profile := (500000,0,[0,602112],[0],[5])
    let pf1 : Profile := (420833,0,[0,840000,921600],[0,6],[5,3])
    let pf2 : Profile := (100000,384000000000,[1413120,3840000,5760000,6242304],[0,0,3],[4,2,1])
    let pf3 : Profile := (33333,512000640000,[1757184,1920000,7680000,7845888],[5,0,0],[1,3,1])
    let pf4 : Profile := (33333,512000640000,[1837056,1920000,7680000,8325120],[5,0,0],[1,3,1])
    let pf5 : Profile := (100000,0,[1837056,10045440],[0],[1])
    let pf6 : Profile := (100000,0,[3569664,10045440],[0],[1])
    let pf7 : Profile := (-66667,1024001280000,[3569664,3840000,15360000,20480000],[4,0,0],[1,2,0])
    let pf8 : Profile := (-66667,1024001280000,[3717120,3840000,15360000,20480000],[4,0,0],[1,2,0])
    let pf9 : Profile := (-89184,1369863979008,[4595712,5120000,15360000,20480000],[4,0,0],[1,2,0])
    let pf10 : Profile := (-19507,299627520000,[4798464,15360000,20480000],[0,0],[1,0])
    let pf11 : Profile := (0,0,[4798464,20480000],[0],[0])
    let pf12 : Profile := (-69669,1070115840000,[4798464,15360000,20480000],[0,0],[2,0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10, pf11, pf12]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(500000,0,0,602112),(420833,0,0,921600),(100000,384000000000,1413120,6242304),(33333,512000640000,1757184,7845888),(33333,512000640000,1837056,8325120),(100000,0,1837056,10045440),(100000,0,3569664,10045440),(-66667,1024001280000,3569664,20480000),(-66667,1024001280000,3717120,20480000),(-89184,1369863979008,4595712,20480000),(-19507,299627520000,4798464,20480000),(0,0,4798464,20480000),(-69669,1070115840000,4798464,20480000)]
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
      change piece pf3 0 + (piece pf3 1 + (piece pf3 2 + (0))) = 0
      norm_num [piece, pf3, residual, xAt, nAt, abs, max_def, min_def]
    have hTest4 : error pf4 = 0 := by
      change piece pf4 0 + (piece pf4 1 + (piece pf4 2 + (0))) = 0
      norm_num [piece, pf4, residual, xAt, nAt, abs, max_def, min_def]
    have hTest5 : error pf5 = 0 := by
      change piece pf5 0 + (0) = 0
      norm_num [piece, pf5, residual, xAt, nAt, abs, max_def, min_def]
    have hTest6 : error pf6 = 0 := by
      change piece pf6 0 + (0) = 0
      norm_num [piece, pf6, residual, xAt, nAt, abs, max_def, min_def]
    have hTest7 : error pf7 = 0 := by
      change piece pf7 0 + (piece pf7 1 + (piece pf7 2 + (0))) = 0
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
      change piece pf11 0 + (0) = 0
      norm_num [piece, pf11, residual, xAt, nAt, abs, max_def, min_def]
    have hTest12 : error pf12 = 0 := by
      change piece pf12 0 + (piece pf12 1 + (0)) = 0
      norm_num [piece, pf12, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8, hTest9, hTest10, hTest11, hTest12] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,1,1,2,3,4,5,6,7,8,9,10,11,12,11,11,11,11,11] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,20480000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
      max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 20000 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 20).map check = (List.range 20).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 20000
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 20480000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,1909769621760),(1,214878343680),(4,404539559424),(5,35334499200),(7,127835547840),(8,153048896000),(10,193078966080),(12,140014274400)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1909769621760),(1,2,214878343680),(4,5,404539559424),(5,6,35334499200),(7,8,127835547840),(8,9,153048896000),(10,12,193078966080),(12,16,140014274400)]
    let W : ℤ := 11531531531520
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
      have he : entry = (0,1909769621760) ∨ entry = (1,214878343680) ∨ entry = (4,404539559424) ∨ entry = (5,35334499200) ∨ entry = (7,127835547840) ∨ entry = (8,153048896000) ∨ entry = (10,193078966080) ∨ entry = (12,140014274400) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 1 (by norm_num) ⟨3, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 4 (by norm_num) ⟨9, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 5 (by norm_num) ⟨10, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 7 (by norm_num) ⟨12, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 8 (by norm_num) ⟨13, by norm_num, rfl⟩⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(145827601920,19243523819520,-1909769621760),(261722998817280,-22681577318400,-2339526309120),(108310862499840,59783827783680,-2339526309120),(2025563149209600,-367680208896000,-2339526309120),(944529390604800,-233508898022400,-4362224106240),(2099185654325760,-618962085181440,-4574231101440),(215851142707200,-316949694437376,-4574231101440),(10589700078397440,-3158829697959936,-5596915484160),(6266280436416000,-2999244510662400,-6974355548160),(3024367137792000,-1161977841024000,-6974355548160),(4726912946595840,-2664158123827200,-9291303141120),(1136424469340160,-3295187129794560,-9291303141120),(21033513513492480,-7235867912232960,-11531531531520),(13837837837824000,-5938598688422400,-11531531531520),(6918918918912000,-4150866104985600,-11531531531520),(5535135135129600,-1863870020812800,-11531531531520),(7380180180172800,0,-11531531531520),(19188468468449280,0,-11531531531520),(47233153153105920,0,-11531531531520),(112178738738626560,0,-11531531531520)]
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
    let inputs : List Entry := [(145827601920,19243523819520,-1909769621760,11531520,500000,0),(261722998817280,-22681577318400,-2339526309120,3843840,420833,0),(108310862499840,59783827783680,-2339526309120,1921920,420833,0),(2025563149209600,-367680208896000,-2339526309120,1153152,420833,0),(944529390604800,-233508898022400,-4362224106240,768768,100000,0),(2099185654325760,-618962085181440,-4574231101440,549120,33333,0),(215851142707200,-316949694437376,-4574231101440,411840,33333,0),(10589700078397440,-3158829697959936,-5596915484160,320320,100000,0),(6266280436416000,-2999244510662400,-6974355548160,256256,100000,0),(3024367137792000,-1161977841024000,-6974355548160,384384,-66667,0),(4726912946595840,-2664158123827200,-9291303141120,274560,-66667,0),(1136424469340160,-3295187129794560,-9291303141120,205920,-89184,0),(21033513513492480,-7235867912232960,-11531531531520,160160,-19507,0),(13837837837824000,-5938598688422400,-11531531531520,128128,0,0),(6918918918912000,-4150866104985600,-11531531531520,192192,-69669,0),(5535135135129600,-1863870020812800,-11531531531520,240240,0,0),(7380180180172800,0,-11531531531520,360360,0,0),(19188468468449280,0,-11531531531520,180180,0,0),(47233153153105920,0,-11531531531520,90090,0,0),(112178738738626560,0,-11531531531520,45045,0,81027813400842284485375426560000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,3,4,5,7,9,12,15,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-57319088962510019426821079040000000000,16870305087919284430049700426547200000,-14310215167173574006677539546726400000,27806459237509001550717299887964160000,-19693136004040473182208000000000,4948989462472573432729242383155200000,-4949000825595239726910551988633600000,7260093190604330147581526016000000000,-6567420621442911048969486336000000000,6087793050900437709968225819688960000,-25747880722948938492600857395200000,-6061968884689595979258294750412800000,4647737113071451891295631232204800000,-120655073672723992638652416000000000,-19351236256690790163629998080000,2409664501223755303668940800000000000,35421918859383561864924364800000000000,23024247258599315212200837120000000000,14168767543753424745969745920000000000,-72615107671738688542455889920000000000]
    have hFixed0 : Cfix 27 = -173515229418392332388565870846777753600000 := by rfl
    have hLiteral0 : inputs.map (coeff 8736) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 8736) = row0 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 9).map (discrepancy row0 G0)).sum +
        max 0 (-173515229418392332388565870846777753600000 + ((List.range 9).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 9).map (discrepancy row0 G0) = List.replicate 9 0 := by rfl
      have hs : (List.range 9).map (support row0 G0) = [0,2304080928671139381034944791838720000000,25025813313758101395645569899167744000000,-27176527685575852991447040000000000,-20385442063331761269432228249600000,6795117903473521357384109260800000000000,1525709757855844346604237619200000000,90541253763249424157336303724134400000000,48189809824427371686159974400000000000000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,3,4,5,7,8,9,11,12,14,15,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [851842627151518142300160000000000,9363556431123298478199204426547200000,-9363665786884263710249814746726400000,16854510931782902492809178287964160000,-3091326055075058664968552448000000000,768312715105593867577395983155200000,-6153191906527811054343829428633600000,-2457401445809959993344000000000,-10979140981443953848479645696000000000,2242083612404947215694280219688960000,-4524401427623269366721208857395200000,-9191830674544094702564176350412800000,490098195953305980862248832204800000,-2304491423997684521952608256000000000,-3434470593397342823083631789998080000,12761419285564017868800000000000,35421918859383561864924364800000000000,23024247258599315212200837120000000000,14168767543753424745969745920000000000,-72615107671738688542455889920000000000]
    have hFixed1 : Cfix 32 = 114288405095356566261947537153222246400000 := by rfl
    have hLiteral1 : inputs.map (coeff 10976) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 10976) = row1 := by
      change (List.range 20).map (coeff 10976 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 11).map (discrepancy row1 G1)).sum +
        max 0 (114288405095356566261947537153222246400000 + ((List.range 11).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 11).map (discrepancy row1 G1) = List.replicate 11 0 := by rfl
      have hs : (List.range 11).map (support row1 G1) = [436582277317536221913625814630400000,15169059838604612243528260459167744000000,-4266029956003580957656602378240000000000,-9660473269411457633058981601188249600000,-4408578193783068228059136000000000,-38273285461313623115800044896256000000000,-10243042354699829813808855726025605120000,-43072918540913627776215730378034380800000,-8502246666615957843549424259904307200000,-16093929200659948468969898567931002880000,-755610860412013937641390080000000000] := by rfl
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
      9 11 G0 G1 row0 row1 (-173515229418392332388565870846777753600000) (114288405095356566261947537153222246400000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r2_j14
#check Frankl.Literature.long_auto_a_r2_j14
