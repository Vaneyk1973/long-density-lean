import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r2_j11 (h c : ℝ) (hh0 : 9 / 32 ≤ h) (hh1 : h ≤ 1 / 3)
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
      (fun i : ℕ => (([0,0,0,0,0,0,0,0,3486,3630,4488,4686,4686,4686,4686,4686,4686,4686,4686,4686] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([588,1794,1794,1794,1794,1794,1794,9810,9810,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,0,0,0,0,0,0,3486,3630,4488,4686,4686,4686,4686,4686,4686,4686,4686,4686] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([588,1794,1794,1794,1794,1794,1794,9810,9810,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([500000,322095,322095,322095,322095,322095,322095,100000,100000,-66667,-66667,-89184,-90896,-35317,-90896,-78940,0,0,0,0] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([0,-952320,-952320,-952320,-952320,-952320,-952320,0,0,1024001280000,1024001280000,1369863979008,1396161183744,542469120000,1396161183744,1212518400000,0,0,0,0] : List ℤ)[i]?).getD 0)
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
    let pf1 : Profile := (322095,-952320,[0,1680000,1837056],[0,5],[4,3])
    let pf2 : Profile := (100000,0,[0,10045440],[0],[1])
    let pf3 : Profile := (100000,0,[3569664,10045440],[0],[1])
    let pf4 : Profile := (-66667,1024001280000,[3569664,3840000,15360000,20480000],[4,0,0],[1,2,0])
    let pf5 : Profile := (-66667,1024001280000,[3717120,3840000,15360000,20480000],[4,0,0],[1,2,0])
    let pf6 : Profile := (-89184,1369863979008,[4595712,5120000,15360000,20480000],[4,0,0],[1,2,0])
    let pf7 : Profile := (-90896,1396161183744,[4798464,5120000,15360000,20480000],[4,0,0],[1,2,0])
    let pf8 : Profile := (-35317,542469120000,[4798464,15360000,20480000],[0,0],[1,0])
    let pf9 : Profile := (-78940,1212518400000,[4798464,15360000,20480000],[0,0],[2,0])
    let pf10 : Profile := (0,0,[4798464,20480000],[0],[0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(500000,0,0,602112),(322095,-952320,0,1837056),(100000,0,0,10045440),(100000,0,3569664,10045440),(-66667,1024001280000,3569664,20480000),(-66667,1024001280000,3717120,20480000),(-89184,1369863979008,4595712,20480000),(-90896,1396161183744,4798464,20480000),(-35317,542469120000,4798464,20480000),(-78940,1212518400000,4798464,20480000),(0,0,4798464,20480000)]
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
      change piece pf3 0 + (0) = 0
      norm_num [piece, pf3, residual, xAt, nAt, abs, max_def, min_def]
    have hTest4 : error pf4 = 0 := by
      change piece pf4 0 + (piece pf4 1 + (piece pf4 2 + (0))) = 0
      norm_num [piece, pf4, residual, xAt, nAt, abs, max_def, min_def]
    have hTest5 : error pf5 = 0 := by
      change piece pf5 0 + (piece pf5 1 + (piece pf5 2 + (0))) = 0
      norm_num [piece, pf5, residual, xAt, nAt, abs, max_def, min_def]
    have hTest6 : error pf6 = 0 := by
      change piece pf6 0 + (piece pf6 1 + (piece pf6 2 + (0))) = 0
      norm_num [piece, pf6, residual, xAt, nAt, abs, max_def, min_def]
    have hTest7 : error pf7 = 0 := by
      change piece pf7 0 + (piece pf7 1 + (piece pf7 2 + (0))) = 0
      norm_num [piece, pf7, residual, xAt, nAt, abs, max_def, min_def]
    have hTest8 : error pf8 = 0 := by
      change piece pf8 0 + (piece pf8 1 + (0)) = 0
      norm_num [piece, pf8, residual, xAt, nAt, abs, max_def, min_def]
    have hTest9 : error pf9 = 0 := by
      change piece pf9 0 + (piece pf9 1 + (0)) = 0
      norm_num [piece, pf9, residual, xAt, nAt, abs, max_def, min_def]
    have hTest10 : error pf10 = 0 := by
      change piece pf10 0 + (0) = 0
      norm_num [piece, pf10, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8, hTest9, hTest10] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,1,1,1,1,1,2,3,4,5,6,7,8,7,9,10,10,10,10] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,20480000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
      max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 20000 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 20).map check = (List.range 20).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 20000
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 20480000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,1889266579200),(1,405459774720),(7,327549942720),(10,171929197440),(12,259236497520)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1889266579200),(1,2,405459774720),(7,8,327549942720),(10,12,171929197440),(12,16,259236497520)]
    let W : ℤ := 11531520000000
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
      have he : entry = (0,1889266579200) ∨ entry = (1,405459774720) ∨ entry = (7,327549942720) ∨ entry = (10,171929197440) ∨ entry = (12,259236497520) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 1 (by norm_num) ⟨3, by norm_num, rfl⟩⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(391841049600,19284506841600,-1889266579200),(248738899368960,-25771863237120,-2700186128640),(82343078737920,44701245388800,-2700186128640),(1982281664563200,-353253354854400,-2700186128640),(1243694496844800,-88313338713600,-2700186128640),(2571441735582720,-335590687111680,-2700186128640),(845528500776960,211952012912640,-2700186128640),(10709061550387200,-3017816588666880,-5320585670400),(7159306137984000,-2241589628678400,-5320585670400),(3619718758656000,-1309198604313600,-5320585670400),(5688317356001280,-3001506360652800,-7383736039680),(2418302181335040,-3550152419573760,-7383736039680),(21033492480000000,-7751589774888960,-11531520000000),(13837824000000000,-8011568204640000,-11531520000000),(6918912000000000,-5547718560384000,-11531520000000),(5535129600000000,-3450956254986240,-11531520000000),(7380172800000000,0,-11531520000000),(19188449280000000,0,-11531520000000),(47233105920000000,0,-11531520000000),(112178626560000000,0,-11531520000000)]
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
    let inputs : List Entry := [(391841049600,19284506841600,-1889266579200,11531520,500000,0),(248738899368960,-25771863237120,-2700186128640,3843840,322095,0),(82343078737920,44701245388800,-2700186128640,1921920,322095,0),(1982281664563200,-353253354854400,-2700186128640,1153152,322095,0),(1243694496844800,-88313338713600,-2700186128640,768768,322095,0),(2571441735582720,-335590687111680,-2700186128640,549120,322095,0),(845528500776960,211952012912640,-2700186128640,411840,322095,0),(10709061550387200,-3017816588666880,-5320585670400,320320,100000,0),(7159306137984000,-2241589628678400,-5320585670400,256256,100000,0),(3619718758656000,-1309198604313600,-5320585670400,384384,-66667,0),(5688317356001280,-3001506360652800,-7383736039680,274560,-66667,0),(2418302181335040,-3550152419573760,-7383736039680,205920,-89184,0),(21033492480000000,-7751589774888960,-11531520000000,160160,-90896,0),(13837824000000000,-8011568204640000,-11531520000000,128128,-35317,0),(6918912000000000,-5547718560384000,-11531520000000,192192,-90896,0),(5535129600000000,-3450956254986240,-11531520000000,240240,-78940,0),(7380172800000000,0,-11531520000000,360360,0,0),(19188449280000000,0,-11531520000000,180180,0,0),(47233105920000000,0,-11531520000000,90090,0,0),(112178626560000000,0,-11531520000000,45045,0,81027813400842284485375426560000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,3,4,5,7,8,9,12,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-52610848281915184714560307200000000000,17078694817188135740889530105856000000,-17078538404197809951704006787072000000,30741494257948318544415630871756800000,5509133060064341568706976101171200000,7604939070307477641542561169408000000,-718522745227050680658841042944000000,9203075605179605543949434880000000000,1030152982150334929956765696000000000,6354949600427785473031607314022400000,-461606907991546603951581088972800000,-5893313997170306248070187397939200000,6863683517043659620000727040000000000,-1759260448138702304638402560000000000,-3304471869322867662473134080000000000,-36924630007575887216640000000000,35421883437500124364800000000000000000,23024224234375080837120000000000000000,14168753375000049745920000000000000000,-72615116084436004948735426560000000000]
    have hFixed0 : Cfix 27 = -214585983017197327413411770934912614400000 := by rfl
    have hLiteral0 : inputs.map (coeff 8736) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 8736) = row0 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 9).map (discrepancy row0 G0)).sum +
        max 0 (-214585983017197327413411770934912614400000 + ((List.range 9).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 9).map (discrepancy row0 G0) = List.replicate 9 0 := by rfl
      have hs : (List.range 9).map (support row0 G0) = [0,280604904644465798828833898496000000,55150240698759283468681641783931699200000,9883384709755428774260315125501132800000,12354230887194285967825393906876416000000,90282171686811930386143956172800000000000,10105800754894785662875871477760000000000,573905318652420196776542208000000000,35993184747826641522130944000000000000000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,3,4,5,6,7,9,11,12,14,15,16,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [4831167067451683628698828800000000000,8549177798923391989386477305856000000,-13379930839687022555268038787072000000,20219273078825736146777220631756800000,4339997373495165746747152741171200000,5338247433081524517334740369408000000,86749283787432666099200557056000000,2267077410655243369269166080000000000,-2267099565433247914801496064000000000,2021994829933204603637011474022400000,-5529901133710106967070173088972800000,-9265349019313694710525380997939200000,2409717288178669234830704640000000000,-4705402254708283355493826560000000000,-7894687120541393879543316480000000000,-4461508299222119199528714240000000000,35421883437500124364800000000000000000,23024224234375080837120000000000000000,14168753375000049745920000000000000000,-72615116084436004948735426560000000000]
    have hFixed1 : Cfix 32 = 73217616904868526803386437065087385600000 := by rfl
    have hLiteral1 : inputs.map (coeff 10976) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 10976) = row1 := by
      change (List.range 20).map (coeff 10976 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 12).map (discrepancy row1 G1)).sum +
        max 0 (73217616904868526803386437065087385600000 + ((List.range 12).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 12).map (discrepancy row1 G1) = List.replicate 12 0 := by rfl
      have hs : (List.range 12).map (support row1 G1) = [243447692575200936553183444992000000,36273375903413370647318333813371699200000,7785955288050327349664392017661132800000,9576815894948254984098524222717952000000,155628215114654202981965799358464000000,-77231556123845725702324224000000000,-15743483491350737807088029327897395200000,-43417425504503973413521935356343091200000,-10757579753157771769427389317120000000000,-36994503846856971719539981025280000000000,-20906627890154850568991554928640000000000,-1195106009674504195968860160000000000] := by rfl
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
      9 12 G0 G1 row0 row1 (-214585983017197327413411770934912614400000) (73217616904868526803386437065087385600000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r2_j11
#check Frankl.Literature.long_auto_a_r2_j11
