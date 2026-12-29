import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r3_j27 (h c : ℝ) (hh0 : 9 / 32 ≤ h) (hh1 : h ≤ 1 / 3)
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
      (fun i : ℕ => (([0,96,192,3750,3750,3750,5820,13956,13956,13956,13956,13956,13956,13956,13956,13956,13956,13956,13956,13956] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([450,1986,2508,5802,5802,5802,11658,15108,15108,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,96,192,3750,3750,3750,5820,13956,13956,13956,13956,13956,13956,13956,13956,13956,13956,13956,13956,13956] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([450,1986,2508,5802,5802,5802,11658,15108,15108,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([520833,283811,265775,100000,100000,100000,-123214,-77660,-400000,-103805,-260432,-259948,0,0,0,0,0,0,0,0] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([0,31082643456,65711308800,384000000000,384000000000,384000000000,1714283520000,1192857600000,6144000000000,1594444800000,4000235520000,3992801280000,0,0,0,0,0,0,0,0] : List ℤ)[i]?).getD 0)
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
    let pf0 : Profile := (520833,0,[0,420000,460800],[0,7],[6,3])
    let pf1 : Profile := (283811,31082643456,[98304,960000,1920000,2033664],[0,0,0],[6,4,3])
    let pf2 : Profile := (265775,65711308800,[196608,960000,1920000,2568192],[0,0,0],[6,4,3])
    let pf3 : Profile := (100000,384000000000,[3840000,5760000,5941248],[0,3],[2,1])
    let pf4 : Profile := (-123214,1714283520000,[5959680,7680000,11937792],[3,0],[1,1])
    let pf5 : Profile := (-77660,1192857600000,[14290944,15360000,15470592],[0,0],[1,0])
    let pf6 : Profile := (-400000,6144000000000,[14290944,15360000,15470592],[2,0],[2,0])
    let pf7 : Profile := (-103805,1594444800000,[14290944,15360000,20480000],[0,0],[1,0])
    let pf8 : Profile := (-260432,4000235520000,[14290944,15360000,20480000],[2,0],[1,0])
    let pf9 : Profile := (-259948,3992801280000,[14290944,15360000,20480000],[2,0],[1,0])
    let pf10 : Profile := (0,0,[14290944,20480000],[0],[0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(520833,0,0,460800),(283811,31082643456,98304,2033664),(265775,65711308800,196608,2568192),(100000,384000000000,3840000,5941248),(-123214,1714283520000,5959680,11937792),(-77660,1192857600000,14290944,15470592),(-400000,6144000000000,14290944,15470592),(-103805,1594444800000,14290944,20480000),(-260432,4000235520000,14290944,20480000),(-259948,3992801280000,14290944,20480000),(0,0,14290944,20480000)]
    have hTest0 : error pf0 = 0 := by
      change piece pf0 0 + (piece pf0 1 + (0)) = 0
      norm_num [piece, pf0, residual, xAt, nAt, abs, max_def, min_def]
    have hTest1 : error pf1 = 0 := by
      change piece pf1 0 + (piece pf1 1 + (piece pf1 2 + (0))) = 0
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
      change piece pf7 0 + (piece pf7 1 + (0)) = 0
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
    let idx := (fun i : ℕ => (([0,1,2,3,3,3,4,5,6,7,8,9,10,10,10,10,10,10,10,10] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,20480000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
      max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 20000 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 20).map check = (List.range 20).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 20000
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 20480000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,1616926671360),(1,601985704320),(6,511325717760),(7,641419178400)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1616926671360),(1,2,601985704320),(6,7,511325717760),(7,8,641419178400)]
    let W : ℤ := 11531531531520
    let kappa : ℤ := 22147091366400000000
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
      have he : entry = (0,1616926671360) ∨ entry = (1,601985704320) ∨ entry = (6,511325717760) ∨ entry = (7,641419178400) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 1 (by norm_num) ⟨3, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 6 (by norm_num) ⟨11, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 7 (by norm_num) ⟨12, by norm_num, rfl⟩⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(3659943006720,19829209720320,-1616926671360),(244393615065600,-29460980989440,-2820898080000),(73652094996480,31157982535680,-2820898080000),(1967798536704000,-348425338060800,-2820898080000),(1221968075328000,-87106334515200,-2820898080000),(2541025575728640,-331004071157760,-2820898080000),(-397667050260480,-392263841249280,-6400178104320),(8025945945937920,-4213973672663040,-11531531531520),(3805405405401600,-3999085780060800,-11531531531520),(1383783783782400,-2776995227635200,-11531531531520),(3597837837834240,-4724014130035200,-11531531531520),(-369009009008640,-4105082741760000,-11531531531520),(21033513513492480,0,-11531531531520),(13837837837824000,0,-11531531531520),(6918918918912000,0,-11531531531520),(5535135135129600,0,-11531531531520),(7380180180172800,0,-11531531531520),(19188468468449280,0,-11531531531520),(47233153153105920,0,-11531531531520),(112178738738626560,0,-11531531531520)]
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
    let inputs : List Entry := [(3659943006720,19829209720320,-1616926671360,11531520,520833,0),(244393615065600,-29460980989440,-2820898080000,3843840,283811,0),(73652094996480,31157982535680,-2820898080000,1921920,265775,0),(1967798536704000,-348425338060800,-2820898080000,1153152,100000,0),(1221968075328000,-87106334515200,-2820898080000,768768,100000,0),(2541025575728640,-331004071157760,-2820898080000,549120,100000,0),(-397667050260480,-392263841249280,-6400178104320,411840,-123214,0),(8025945945937920,-4213973672663040,-11531531531520,320320,-77660,0),(3805405405401600,-3999085780060800,-11531531531520,256256,-400000,0),(1383783783782400,-2776995227635200,-11531531531520,384384,-103805,0),(3597837837834240,-4724014130035200,-11531531531520,274560,-260432,0),(-369009009008640,-4105082741760000,-11531531531520,205920,-259948,0),(21033513513492480,0,-11531531531520,160160,0,0),(13837837837824000,0,-11531531531520,128128,0,0),(6918918918912000,0,-11531531531520,192192,0,0),(5535135135129600,0,-11531531531520,240240,0,0),(7380180180172800,0,-11531531531520,360360,0,0),(19188468468449280,0,-11531531531520,180180,0,0),(47233153153105920,0,-11531531531520,90090,0,0),(112178738738626560,0,-11531531531520,45045,0,130617996813234458594503557120000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,3,4,5,6,7,12,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [285167852745224637576432844800000,16737718139332671505350367641600000000,-16737932081068291562919690240000000000,47918912487476904604999876608000000000,16649118510065973605896814592000000000,15638388278190461832155627520000000000,-14631961730234337086511513600000,31147865010818122826907648000000,16521161502893465749237530624000000000,-16521168960845726482277183206195200000,-1661418382144767737934643200000,-1091444045232666169678233600000,19941228394912227420253716480000000000,8396306692594622071685775360000000000,9445845029168949830646497280000000000,11807306286461187288308121600000000000,35421918859383561864924364800000000000,23024247258599315212200837120000000000,14168767543753424745969745920000000000,-122205291084130862651584020480000000000]
    have hFixed0 : Cfix 27 = -466018748728435821851570947070361600000000 := by rfl
    have hLiteral0 : inputs.map (coeff 8736) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 8736) = row0 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 7).map (discrepancy row0 G0)).sum +
        max 0 (-466018748728435821851570947070361600000000 + ((List.range 7).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 7).map (discrepancy row0 G0) = List.replicate 7 0 := by rfl
      have hs : (List.range 7).map (support row0 G0) = [32051752706325180714225500160000000,278025530252341000518209284079616000000000,96598185595402778861413318262784000000000,90733928790061059550166950871040000000000,-85158017269963841843497009152000000,316316956275467165121493598208000000,6579614848515648100761600000000000000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,3,4,5,6,7,8,10,11,12,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [59064785933999013203771323632844800000,6987241954814320773506374041600000000,-14159902120179662982941245440000000000,37540501578973595439546236928000000000,15495961742454494809735299072000000000,13402676177719227431434321920000000000,-1490347726755306895407729711513600000,-9685154457889630369112603492352000000,10638730745893143188292501504000000000,-25711978269362516326594490086195200000,-7976894148250553008457465934643200000,-3899124604477067580339769678233600000,19941228394912227420253716480000000000,8396306692594622071685775360000000000,9445845029168949830646497280000000000,11807306286461187288308121600000000000,35421918859383561864924364800000000000,23024247258599315212200837120000000000,14168767543753424745969745920000000000,-122205291084130862651584020480000000000]
    have hFixed1 : Cfix 32 = -23245791050961379110032131070361600000000 := by rfl
    have hLiteral1 : inputs.map (coeff 10976) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 10976) = row1 := by
      change (List.range 20).map (coeff 10976 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 10).map (discrepancy row1 G1)).sum +
        max 0 (-23245791050961379110032131070361600000000 + ((List.range 10).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 10).map (discrepancy row1 G1) = List.replicate 10 0 := by rfl
      have hs : (List.range 10).map (support row1 G1) = [23351456595885151947451403505500160000000,217809990161204800740247266656256000000000,89907570029720978886084205215744000000000,77762327183126957557181935779840000000000,-8673823769715886131272986921009152000000,-135166015614307681431335494339264512000000,-210362242437538571518142552653116211200000,-111325534732984717786032394583880499200000,-54416182980081955151221825629428121600000,6579614848515648100761600000000000000] := by rfl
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
      7 10 G0 G1 row0 row1 (-466018748728435821851570947070361600000000) (-23245791050961379110032131070361600000000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r3_j27
#check Frankl.Literature.long_auto_a_r3_j27
