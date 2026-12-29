import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r1_j03 (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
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
      (fun i : ℕ => (([0,0,0,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([528,1980,2442,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,0,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700,5700] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([528,1980,2442,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([500002,300000,300000,-108333,-108333,-108333,-108333,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000,100000] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([-960000,0,0,1599997440000,1599997440000,1599997440000,1599997440000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000] : List ℤ)[i]?).getD 0)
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
    let pf0 : Profile := (500002,-960000,[0,480000,540672],[0,7],[5,1])
    let pf1 : Profile := (300000,0,[0,2027520],[0],[3])
    let pf2 : Profile := (300000,0,[0,2500608],[0],[3])
    let pf3 : Profile := (-108333,1599997440000,[5836800,7680000,15840000,17280000],[3,0,0],[1,1,0])
    let pf4 : Profile := (100000,-1536000000000,[5836800,15360000,17280000],[0,2],[0,1])
    let profiles := [pf0, pf1, pf2, pf3, pf4]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(500002,-960000,0,540672),(300000,0,0,2027520),(300000,0,0,2500608),(-108333,1599997440000,5836800,17280000),(100000,-1536000000000,5836800,17280000)]
    have hTest0 : error pf0 = 0 := by
      change piece pf0 0 + (piece pf0 1 + (0)) = 0
      norm_num [piece, pf0, residual, xAt, nAt, abs, max_def, min_def]
    have hTest1 : error pf1 = 0 := by
      change piece pf1 0 + (0) = 0
      norm_num [piece, pf1, residual, xAt, nAt, abs, max_def, min_def]
    have hTest2 : error pf2 = 0 := by
      change piece pf2 0 + (0) = 0
      norm_num [piece, pf2, residual, xAt, nAt, abs, max_def, min_def]
    have hTest3 : error pf3 = 0 := by
      change piece pf3 0 + (piece pf3 1 + (piece pf3 2 + (0))) = 0
      norm_num [piece, pf3, residual, xAt, nAt, abs, max_def, min_def]
    have hTest4 : error pf4 = 0 := by
      change piece pf4 0 + (piece pf4 1 + (0)) = 0
      norm_num [piece, pf4, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,2,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,4] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,17280000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
      max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 16875 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 20).map check = (List.range 20).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 16875
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 17280000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,1642572771840),(1,565459614720),(3,1824410427840),(4,292077257472)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1642572771840),(1,2,565459614720),(3,4,1824410427840),(4,5,292077257472)]
    let W : ℤ := 11531520000000
    let kappa : ℤ := 15841656230400000000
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
      have he : entry = (0,1642572771840) ∨ entry = (1,565459614720) ∨ entry = (3,1824410427840) ∨ entry = (4,292077257472) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 1 (by norm_num) ⟨3, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 3 (by norm_num) ⟨7, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 4 (by norm_num) ⟨9, by norm_num, rfl⟩⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(3352166737920,19777894456320,-1642572771840),(246099887953920,-28825248291840,-2773492001280),(77065055907840,33874808647680,-2773492001280),(1097767954483200,-642226788403200,-10071133712640),(-345945600000000,-810106865568000,-11531520000000),(345945600000000,-1554534955733760,-11531520000000),(-2121799680000000,-2424174105120768,-11531520000000),(8025937920000000,-649579820617728,-11531520000000),(3805401600000000,-759400869427200,-11531520000000),(1383782400000000,0,-11531520000000),(3597834240000000,0,-11531520000000),(-369008640000000,0,-11531520000000),(21033492480000000,0,-11531520000000),(13837824000000000,0,-11531520000000),(6918912000000000,0,-11531520000000),(5535129600000000,0,-11531520000000),(7380172800000000,0,-11531520000000),(19188449280000000,0,-11531520000000),(47233105920000000,0,-11531520000000),(112178626560000000,0,-11531520000000)]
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
    let inputs : List Entry := [(3352166737920,19777894456320,-1642572771840,11531520,500002,0),(246099887953920,-28825248291840,-2773492001280,3843840,300000,0),(77065055907840,33874808647680,-2773492001280,1921920,300000,0),(1097767954483200,-642226788403200,-10071133712640,1153152,-108333,0),(-345945600000000,-810106865568000,-11531520000000,768768,-108333,0),(345945600000000,-1554534955733760,-11531520000000,549120,-108333,0),(-2121799680000000,-2424174105120768,-11531520000000,411840,-108333,0),(8025937920000000,-649579820617728,-11531520000000,320320,100000,0),(3805401600000000,-759400869427200,-11531520000000,256256,100000,0),(1383782400000000,0,-11531520000000,384384,100000,0),(3597834240000000,0,-11531520000000,274560,100000,0),(-369008640000000,0,-11531520000000,205920,100000,0),(21033492480000000,0,-11531520000000,160160,100000,0),(13837824000000000,0,-11531520000000,128128,100000,0),(6918912000000000,0,-11531520000000,192192,100000,0),(5535129600000000,0,-11531520000000,240240,100000,0),(7380172800000000,0,-11531520000000,360360,100000,0),(19188449280000000,0,-11531520000000,180180,100000,0),(47233105920000000,0,-11531520000000,90090,100000,0),(112178626560000000,0,-11531520000000,45045,100000,93430119955074328029372088320000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,3,6,7,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-31304392304754865948455177761587200000,21123130175978518606900101120000000000,-21123016825951518606502133760000000000,22998080236881625106329482276372480000,-18388737096867731228778823680000000000,-13251844958292951288596398080000000000,-30538266690854235790047707136000000000,16063972263602083560450686976000000000,-2006959345218634206846910464000000000,-3778334233333346598912000000000000000,1927721547619054387200000000000000000,-6650639339285737635840000000000000000,15218290662037090467840000000000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000,4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-86345743267574303156412088320000000000]
    have hFixed0 : Cfix 24 = 194724393243530955355718439822950400000000 := by rfl
    have hLiteral0 : inputs.map (coeff 7392) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 7392) = row0 := by
      change (List.range 20).map (coeff 7392 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 5).map (discrepancy row0 G0)).sum +
        max 0 (194724393243530955355718439822950400000000 + ((List.range 5).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 5).map (discrepancy row0 G0) = List.replicate 5 0 := by rfl
      have hs : (List.range 5).map (support row0 G0) = [0,224433053460000787975372800000000000,-49262260364190627242960715056676864000000,-174068120137869144003271930675200000000000,26424505428697780275369738240000000000000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,3,5,6,7,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [4042597678541985426124206558412800000,15399086626651549015065231360000000000,-19441323766786017752650874880000000000,11520223528308275717129745444372480000,-24823494475082844730042613760000000000,-19551754078413155225504317440000000000,-36064384344059746101114175488000000000,15168195267758677946278084608000000000,-2677180982396434090832166912000000000,-3778334233333346598912000000000000000,1927721547619054387200000000000000000,-6650639339285737635840000000000000000,15218290662037090467840000000000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000,4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-86345743267574303156412088320000000000]
    have hFixed1 : Cfix 27 = 390660877985955549530791105422950400000000 := by rfl
    have hLiteral1 : inputs.map (coeff 8736) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 8736) = row1 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 5).map (discrepancy row1 G1)).sum +
        max 0 (390660877985955549530791105422950400000000 + ((List.range 5).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 5).map (discrepancy row1 G1) = List.replicate 5 0 := by rfl
      have hs : (List.range 5).map (support row1 G1) = [190364279168811548361284281958400000,-75828644396615043373603349399076864000000,-111444998246954984785374609408000000000000,-205566990761140552776350800281600000000000,-581485638510002041572556800000000000] := by rfl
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
      5 5 G0 G1 row0 row1 (194724393243530955355718439822950400000000) (390660877985955549530791105422950400000000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r1_j03
#check Frankl.Literature.long_auto_a_r1_j03
