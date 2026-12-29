import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytic_table_a_region_zero_third_trial_score_bound (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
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
          (fun q => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[q]?).getD 0)
          (fun q => ((([0,0] : List ℤ) ++ List.replicate 18 2448)[q]?).getD 0)
          (fun q => ((([420, 1470, 3750, 3750] : List ℤ) ++ List.replicate 16 16875)[q]?).getD 0) := by
      let P (q : ℕ) := (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[q]?).getD 0
      let p (q : ℕ) := (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[q]?).getD 0
      let k (q : ℕ) := (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[q]?).getD 0
      let J (q : ℕ) := (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[q]?).getD 0
      let g (q : ℕ) := (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[q]?).getD 0
      let D (q : ℕ) : ℕ := 2 ^ k q
      let l (q : ℕ) : ℤ := ((([0,0] : List ℤ) ++ List.replicate 18 2448)[q]?).getD 0
      let r (q : ℕ) : ℤ := ((([420,1470,3750,3750] : List ℤ) ++ List.replicate 16 16875)[q]?).getD 0
      intro hData hY hLift hRaw hBox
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
      let profile0 : Profile := (539511,-890880,[0,360000,430080],[0,7],[6,2])
      let profile1 : Profile := (363776,-737280,[0,1440000,1505280],[0,5],[4,1])
      let profile2 : Profile := (11982,721989120000,[2506752,3840000],[0],[3])
      let profile3 : Profile := (-58509,898693152768,[2506752,7680000,15360000,17280000],[0,0,0],[3,1,0])
      let profile4 : Profile := (0,0,[2506752,17280000],[0],[0])
      let profile5 : Profile := (-51804,795709440000,[2506752,7680000,15360000,17280000],[0,0,0],[3,1,0])
      let profile6 : Profile := (100000,-1536000000000,[2506752,15360000,17280000],[0,2],[0,1])
      let profiles : List Profile := [profile0, profile1, profile2, profile3, profile4, profile5, profile6]
      let ds : List (ℤ × ℤ × ℤ × ℤ) := [(539511,-890880,0,430080),(363776,-737280,0,1505280),(11982,721989120000,2506752,3840000),(-58509,898693152768,2506752,17280000),(0,0,2506752,17280000),(-51804,795709440000,2506752,17280000),(100000,-1536000000000,2506752,17280000)]
      have hTest0 : error profile0 = 0 := by
        change piece profile0 0 + (piece profile0 1 + (0)) = 0
        norm_num [piece, profile0, residual, xAt, nAt, abs, max_def, min_def]
      have hTest1 : error profile1 = 0 := by
        change piece profile1 0 + (piece profile1 1 + (0)) = 0
        norm_num [piece, profile1, residual, xAt, nAt, abs, max_def, min_def]
      have hTest2 : error profile2 = 0 := by
        change piece profile2 0 + (0) = 0
        norm_num [piece, profile2, residual, xAt, nAt, abs, max_def, min_def]
      have hTest3 : error profile3 = 0 := by
        change piece profile3 0 + (piece profile3 1 + (piece profile3 2 + (0))) = 0
        norm_num [piece, profile3, residual, xAt, nAt, abs, max_def, min_def]
      have hTest4 : error profile4 = 0 := by
        change piece profile4 0 + (0) = 0
        norm_num [piece, profile4, residual, xAt, nAt, abs, max_def, min_def]
      have hTest5 : error profile5 = 0 := by
        change piece profile5 0 + (piece profile5 1 + (piece profile5 2 + (0))) = 0
        norm_num [piece, profile5, residual, xAt, nAt, abs, max_def, min_def]
      have hTest6 : error profile6 = 0 := by
        change piece profile6 0 + (piece profile6 1 + (0)) = 0
        norm_num [piece, profile6, residual, xAt, nAt, abs, max_def, min_def]
      have hErrors : profiles.map error = List.replicate profiles.length 0 := by
        simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6] <;> rfl
      have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
      have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals
        profiles ds hErrors hDescriptors
      let idx (q : ℕ) : ℕ := (([0,1,2,2,3,3,3,4,3,5,3,4,6,6,6,6,6,6,6,6] : List ℕ)[q]?).getD 0
      let m (q : ℕ) : ℤ := (([539511,363776,11982,11982,-58509,-58509,-58509,0,-58509,-51804,-58509,0,100000,100000,100000,100000,100000,100000,100000,100000] : List ℤ)[q]?).getD 0
      let b (q : ℕ) : ℤ := (([-890880,-737280,721989120000,721989120000,898693152768,898693152768,898693152768,0,898693152768,795709440000,898693152768,0,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000] : List ℤ)[q]?).getD 0
      let chosen (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (ds[idx q]?).getD (0, 0, 2506752, 17280000)
      let check (q : ℕ) : ℤ × ℤ × ℤ :=
        ((chosen q).1, (chosen q).2.1,
          max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
            max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 16875 else r (q + 1)) - (chosen q).2.2.2))
      let assigned (q : ℕ) : ℤ × ℤ × ℤ := (m q, b q, 0)
      have hAssign0 : ([0, 1, 2, 3, 4] : List ℕ).map check = [0, 1, 2, 3, 4].map assigned := by
        norm_num [check, assigned, chosen, ds, idx, l, r, m, b, max_def, List.cons.injEq, Prod.mk.injEq]
      have hAssign1 : ([5, 6, 7, 8, 9] : List ℕ).map check = [5, 6, 7, 8, 9].map assigned := by
        norm_num [check, assigned, chosen, ds, idx, l, r, m, b, max_def, List.cons.injEq, Prod.mk.injEq]
      have hAssign2 : ([10, 11, 12, 13, 14] : List ℕ).map check = [10, 11, 12, 13, 14].map assigned := by
        norm_num [check, assigned, chosen, ds, idx, l, r, m, b, max_def, List.cons.injEq, Prod.mk.injEq]
      have hAssign3 : ([15, 16, 17, 18, 19] : List ℕ).map check = [15, 16, 17, 18, 19].map assigned := by
        norm_num [check, assigned, chosen, ds, idx, l, r, m, b, max_def, List.cons.injEq, Prod.mk.injEq]
      have hCheck : (List.range 20).map check = (List.range 20).map assigned := by
        have hRange : List.range 20 = [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] := by rfl
        simp only [hRange, List.map_append, hAssign0, hAssign1, hAssign2, hAssign3]
      have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
        long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 16875
          (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b
          ds idx 2506752 17280000 hBox hScalar hCheck
      let pairs : List (ℕ × ℕ) := [(0,1430392803840),(1,682608326400),(2,1150653504000),(5,125720474880),(6,647089597440)]
      let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1430392803840),(1,2,682608326400),(2,3,1150653504000),(5,6,125720474880),(6,7,647089597440)]
      let W : ℤ := 11531520000000
      let kappa : ℤ := 15165101952000000000
      have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
      have hCutData : pairs.map (fun entry => (entry.1, P entry.1, (entry.2 : ℤ))) = cuts := by rfl
      have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by
        norm_num [cuts, W]
      let A (l j : ℕ) : ℝ := ((4 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
      let Hq (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
      let cutScore (t : ℕ) : ℝ := ((4 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 20, ((A (P t) (P q) - A (P t) (P (q + 1))) * Y q -
          (if t ≤ q then (1 : ℝ) else 0) * Hq q * U q)
      have hSelected (t j : ℕ) (ht : t < 20) (hj : j ≤ 20) (he : P j = 2 * P t) :
          t < 20 ∧ S ≤ cutScore t := ⟨ht, hRaw t ht ⟨j, hj, he⟩⟩
      have hCuts : ∀ entry ∈ pairs, entry.1 < 20 ∧ S ≤ cutScore entry.1 := by
        intro entry hEntry
        have he : entry = (0,1430392803840) ∨ entry = (1,682608326400) ∨ entry = (2,1150653504000) ∨ entry = (5,125720474880) ∨ entry = (6,647089597440) := by
          simpa [pairs] using hEntry
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact hSelected 0 1 (by norm_num) (by norm_num) rfl
        · exact hSelected 1 3 (by norm_num) (by norm_num) rfl
        · exact hSelected 2 5 (by norm_num) (by norm_num) rfl
        · exact hSelected 5 10 (by norm_num) (by norm_num) rfl
        · exact hSelected 6 11 (by norm_num) (by norm_num) rfl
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
      let blocks0 : List Block := [(0,1,1,2,0,1),(1,2,2,3,1,2),(2,3,3,4,2,4),(3,4,4,5,4,5)]
      let results0 : List (ℤ × ℤ × ℤ) := [(5898326353920,20202254392320,-1430392803840),(245303659560960,-31123987614720,-2795609456640),(-173068557742080,-56646700830720,-6247569968640),(1556595603763200,-487514842214400,-6247569968640)]
      have hResults0 : blocks0.map rowTriple = results0 := by
        norm_num [blocks0, results0, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks1 : List Block := [(4,5,5,6,5,7),(5,6,6,7,7,9),(6,7,7,8,9,12),(7,8,8,9,12,13)]
      let results1 : List (ℤ × ℤ × ℤ) := [(605165405644800,-467074761753600,-6247569968640),(1487411649884160,-282256968913920,-7001892817920),(-2121799680000000,-785027135692800,-11531520000000),(8025937920000000,-2513873415905280,-11531520000000)]
      have hResults1 : blocks1.map rowTriple = results1 := by
        norm_num [blocks1, results1, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks2 : List Block := [(8,9,9,10,13,15),(9,5,10,12,15,20),(10,6,12,14,20,25),(11,7,14,16,25,32)]
      let results2 : List (ℤ × ℤ × ℤ) := [(3805401600000000,-2492072075750400,-11531520000000),(1383782400000000,-1772804091801600,-11531520000000),(3597834240000000,-2536591221964800,-11531520000000),(-369008640000000,0,-11531520000000)]
      have hResults2 : blocks2.map rowTriple = results2 := by
        norm_num [blocks2, results2, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks3 : List Block := [(12,8,16,18,32,35),(13,9,18,20,35,40),(14,5,20,24,40,52),(15,3,24,32,52,80)]
      let results3 : List (ℤ × ℤ × ℤ) := [(21033492480000000,0,-11531520000000),(13837824000000000,0,-11531520000000),(6918912000000000,0,-11531520000000),(5535129600000000,0,-11531520000000)]
      have hResults3 : blocks3.map rowTriple = results3 := by
        norm_num [blocks3, results3, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks4 : List Block := [(16,1,32,64,80,192),(17,1,64,128,192,448),(18,1,128,256,448,1024),(19,1,256,512,1024,2304)]
      let results4 : List (ℤ × ℤ × ℤ) := [(7380172800000000,0,-11531520000000),(19188449280000000,0,-11531520000000),(47233105920000000,0,-11531520000000),(112178626560000000,0,-11531520000000)]
      have hResults4 : blocks4.map rowTriple = results4 := by
        norm_num [blocks4, results4, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks : List Block := blocks0 ++ blocks1 ++ blocks2 ++ blocks3 ++ blocks4
      let results : List (ℤ × ℤ × ℤ) := results0 ++ results1 ++ results2 ++ results3 ++ results4
      have hBlockData : (List.range 20).map (fun q => (q, p q, P q, P (q + 1), g q, g (q + 1))) = blocks := by rfl
      have hResults : blocks.map rowTriple = results := by
        simp only [blocks, results, List.map_append, hResults0, hResults1, hResults2, hResults3, hResults4]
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
      let G0 (j : ℕ) : ℕ := (([0,1,2,3,4,5,7,10,12,20] : List ℕ)[j]?).getD 0
      let row0 : List ℤ := [373617557995781311756133990400000,39157648438471248592030924800000,-42773834659441237694981145310003200000,26375270906838906758509323437998080000,22854942266274302465000079360000,16038118776910544507916472496947200000,-16038028333016842023154483200000000000,11369971683109200413337845760000000000,1560455316921244984868339712000000000,-5933484565103309721113198592000000000,626580186099605374500864000000000000,-578316464285716316160000000000000000,15218290662037090467840000000000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000,4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-82355595617120289147165081600000000000]
      have hFixed0 : Cfix 24 = -114207337557461943680358690635781242880000 := by rfl
      have hRow0 : (List.range 20).map (dRow 7392) = row0 := by
        change [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4]
          ++ [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9]
          ++ [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14]
          ++ [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = row0
        have hChunk0 : [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4] = [373617557995781311756133990400000,39157648438471248592030924800000,-42773834659441237694981145310003200000,26375270906838906758509323437998080000,22854942266274302465000079360000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9] = [16038118776910544507916472496947200000,-16038028333016842023154483200000000000,11369971683109200413337845760000000000,1560455316921244984868339712000000000,-5933484565103309721113198592000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14] = [626580186099605374500864000000000000,-578316464285716316160000000000000000,15218290662037090467840000000000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = [4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-82355595617120289147165081600000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero0 : ((List.range 9).map (discrepancy row0 G0)).sum +
          max 0 (-114207337557461943680358690635781242880000 + ((List.range 9).map (support row0 G0)).sum) = 0 := by
        have hDiscrepancy : (List.range 9).map (discrepancy row0 G0) =
            List.replicate 9 0 := by rfl
        have hSupport : (List.range 9).map (support row0 G0) =
            [156919374358228150937576275968000000,57561743204552735430285459456000000,-104710347246312149877313843718887833600000,98907265900645900344409962892492800000000,385677150743378854096876339200000000,1526240706229430358569385984000000000,118073403589395414550944153600000000000000,814450305609377859502080000000000000000,4781954264062516789248000000000000000] := by rfl
        rw [hDiscrepancy, hSupport] <;> rfl
      let G1 (j : ℕ) : ℕ := (([0,2,3,12,20] : List ℕ)[j]?).getD 0
      let row1 : List ℤ := [36105778326963940727745476453990400000,-6180482124654047874776286049075200000,-45586023640416358679574020830003200000,17662421173254439804409963693998080000,-3709997263532785135266491415920640000,14894244046966655931934003376947200000,-17827566594164640513943142400000000000,7903315384751931227457454080000000000,-638963585290887540793933824000000000,-9453873261553859454792892416000000000,-1943367519857575365653299200000000000,-578316464285716316160000000000000000,15218290662037090467840000000000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000,4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-82355595617120289147165081600000000000]
      have hFixed1 : Cfix 27 = 74247620340361374227375837364218757120000 := by rfl
      have hRow1 : (List.range 20).map (dRow 8736) = row1 := by
        change [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4]
          ++ [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9]
          ++ [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14]
          ++ [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = row1
        have hChunk0 : [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4] = [36105778326963940727745476453990400000,-6180482124654047874776286049075200000,-45586023640416358679574020830003200000,17662421173254439804409963693998080000,-3709997263532785135266491415920640000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9] = [14894244046966655931934003376947200000,-17827566594164640513943142400000000000,7903315384751931227457454080000000000,-638963585290887540793933824000000000,-9453873261553859454792892416000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14] = [-1943367519857575365653299200000000000,-578316464285716316160000000000000000,15218290662037090467840000000000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = [4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-82355595617120289147165081600000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero1 : ((List.range 4).map (discrepancy row1 G1)).sum +
          max 0 (74247620340361374227375837364218757120000 + ((List.range 4).map (support row1 G1)).sum) = 0 := by
        have hDiscrepancy : (List.range 4).map (discrepancy row1 G1) =
            List.replicate 4 0 := by rfl
        have hSupport : (List.range 4).map (support row1 G1) =
            [12568624404970154998247059970064384000000,-111594585871739246047597202991847833600000,23654609686078359889468732106342400000000,4781954264062516789248000000000000000] := by rfl
        rw [hDiscrepancy, hSupport] <;> rfl
      let theta : ℝ := 32 * (h - 1 / 4)
      have hTheta0 : 0 ≤ theta := by
        dsimp only [theta]
        linarith only [hh0]
      have hTheta1 : theta ≤ 1 := by
        dsimp only [theta]
        linarith only [hh1]
      have hhInterp : h = (1 - theta) * (((24 : ℤ) : ℝ) / 96) +
          theta * (((27 : ℤ) : ℝ) / 96) := by
        norm_num [theta] <;> ring
      have hcInterp : c = (1 - theta) * (((7392 : ℤ) : ℝ) / 11088) +
          theta * (((8736 : ℤ) : ℝ) / 11088) := by
        rw [hc]
        norm_num [theta] <;> ring
      have hBound := long_analytical_mixed_aligned_score_of_grouped_endpoints
        4 20 (by norm_num) P p D g id J hFirst hLast hMono hBlocks hG hScale
        pairs hPositive Y U S h c theta hY ((hData 19 (by norm_num)).2.1)
        m b l r hU hBox W 67 kappa 24 7392 27 8736 (by norm_num [kappa])
        hTheta0 hTheta1 hhInterp hcInterp cuts blocks results hCutData hBlockData
        9 4 G0 G1 row0 row1 (-114207337557461943680358690635781242880000) 74247620340361374227375837364218757120000
        rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
      simpa only [Int.cast_ofNat] using hBound
theorem long_analytical_table_b_fifth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower16 : 8676 / 60000 ≤ Y 16) (hUpper5 : Y 5 ≤ 2940 / 60000) (hUpper7 : Y 7 ≤ 3960 / 60000) (hUpper9 : Y 9 ≤ 4050 / 60000) (hUpper13 : Y 13 ≤ 5874 / 60000) :
        (fun (P K : ℕ → ℕ) (c : ℝ) =>
        (∀ q < 31, ∀ lo hi s b : ℝ,
          ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
            ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
              (if q + 1 = 31 then h ≤ hi else Y (q + 1) ≤ hi))) →
          (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
            lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
            s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
              (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
          s * Y q + b ≤ U q) →
        (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
            (∀ t < 24, S ≤ ((1 : ℝ) / 3 + 7) * h / 512 + ∑ q ∈ Finset.range 31,
              ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
                (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) →
            S ≤ (1 : ℝ) / 100)
            (fun l j => ((1 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
              (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
            (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
          (fun q => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 
            64, 96, 128, 256, 512] : List ℕ)[q]?.getD 0)
          (fun q => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[q]?.getD 0)
          (2 / 3 + (128 / 33) * (h - 1 / 4)) := by
    let P (i : ℕ) : ℕ := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64, 
      96, 128, 256, 512] : List ℕ)[i]?.getD 0
    let p (i : ℕ) : ℕ := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 2, 3, 1, 1] : List ℕ)[i]?.getD 0
    let D (i : ℕ) : ℕ := ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 32, 32, 128, 256] : List ℕ)[i]?.getD 0
    let j (i : ℕ) : ℕ := ([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 209664, 174720, 147840, 
      126720, 109824, 96096, 160160, 128128, 104832, 87360, 73920, 63360, 54912, 48048, 144144, 96096, 68640, 
      51480, 120120, 60060, 90090, 45045] : List ℕ)[i]?.getD 0
    let K (i : ℕ) : ℕ := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?.getD 0
    let g (i : ℕ) : ℕ := ([0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32, 35, 40, 45, 52, 57, 64, 71, 80, 100, 128, 156, 
      192, 304, 448, 1024, 2304] : List ℕ)[i]?.getD 0
    let N (q : ℕ) : ℕ := p q * P (q + 1)
    let c : ℝ := 2 / 3 + (128 / 33) * (h - 1 / 4)
    let A (l j : ℕ) : ℝ := ((1 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
      (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    intro hLift hCuts
    obtain ⟨hFirst, hLast, hMono, hBlock, hCut⟩ := long_table_b_g_shared_aligned_knots_scales_and_doubles
    change P 0 = 1 at hFirst
    change P 31 = 512 at hLast
    change StrictMonoOn P (Set.Icc 0 31) at hMono
    have hBlocks (q : ℕ) (hq : q < 31) :
        1 ≤ p q ∧ 1 ≤ D q ∧ P q = p q * D q ∧ P (q + 1) = (p q + 1) * D q := by
      obtain ⟨hp, _, hd, _, _, hStart, hEnd, _⟩ := hBlock q hq
      exact ⟨hp, hd, hStart, hEnd⟩
    have hNj (q : ℕ) (hq : q < 31) : N q * j q = 23063040 := by
      obtain ⟨_, _, _, _, _, _, _, hScale⟩ := hBlock q hq
      exact hScale
    have hG : ∀ i ≤ 31, g i = LongAudit.F (P i) (P i) :=
      long_table_b_g_shared_knot_popcount_prefixes
    let pairs : List (ℕ × ℕ) := [(0, 9167558400), (1, 28626998400), (3, 19517097600), (7, 15786650880), (15, 2270988720),
      (16, 42302227968)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 7, 15, 16] at hIndex
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hIndex
      have ht : entry.1 < 24 := by omega
      exact ⟨(hCut entry.1 ht).1, hCuts entry.1 ht⟩
    let block (q : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
      (q, p q, P q, P (q + 1), g q, g (q + 1))
    let rowV (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (k ell : ℕ) : ℤ :=
      let (q, p, _, right, g, gNext) := row
      let N := p * right
      (ell : ℤ) * (N : ℤ) + 6 * (ell : ℤ) *
        (((p : ℤ) + 1) ^ 2 * (g : ℤ) - (p : ℤ) ^ 2 * (gNext : ℤ) -
          (N : ℤ) * (if k ≤ q then (1 : ℤ) else 0))
    let rowT (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (k ell : ℕ) : ℤ :=
      let (_, p, left, right, g, gNext) := row
      2 * ((p : ℤ) ^ 2 * (gNext : ℤ) * ((min ell (2 * ell - right) : ℕ) : ℤ) -
        ((p : ℤ) + 1) ^ 2 * (g : ℤ) * ((min ell (2 * ell - left) : ℕ) : ℤ))
    let rowQ (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (k ell : ℕ) : ℤ :=
      -(ell : ℤ) * (if k ≤ row.1 then (1 : ℤ) else 0)
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 9167558400), (1, 2, 28626998400), (3, 4, 19517097600), (7, 8, 15786650880), (15, 16, 2270988720),
      (17, 20, 42302227968)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153163531520
    let kappa : ℤ := 795798153101952000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-4722664826880, 2287991946240, -9167558400), (11446786391040, -2746023920640, -66421555200),
      (-18620314352640, 6861807912960, -66421555200), (144104100940800, -46592414668800, -144489945600)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(43181621683200, -17503232947200, -144489945600), (143482044625920, -52459974927360, -144489945600),
      (-66999238225920, 1724469626880, -144489945600), (934706818805760, -308697591121920, -270783152640)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(545675216486400, -207152340595200, -270783152640), (743813944473600, -278407678348800, -270783152640),
      (131488802565120, -130240953722880, -270783152640), (1393264492139520, -500927660513280, -270783152640)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(516131923507200, -295172017620480, -270783152640), (848877992202240, -423697588554240, -270783152640),
      (-334575890288640, -169845082767360, -270783152640), (2336186135162880, -641543845662720, -307118972160)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1674816054912000, -485907982560000, -307118972160),
      (1083973719628800, -1396159468704000, -1153163531520),
      (-221407398051840, -1416659114078208, -1153163531520),
      (2214073980518400, -2269631976708096, -1153163531520)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(364399675960320, -2359785918986496, -1153163531520),
      (927143479342080, -2981299482120960, -1153163531520),
      (-1549851786362880, -3359774220042240, -1153163531520),
      (1845061650432000, -1353671294976000, -1153163531520)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(1383796237824000, 0, -1153163531520), (2601536927109120, 0, -1153163531520),
      (1402246854328320, 0, -1153163531520), (2435481378570240, 0, -1153163531520)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(3542518368829440, 0, -1153163531520), (3837728232898560, 0, -1153163531520),
      (9446715650211840, 0, -1153163531520)]
    let blocks := block0 ++ block4 ++ block8 ++ block12 ++ block16 ++ block20 ++ block24 ++ block28
    let results := result0 ++ result4 ++ result8 ++ result12 ++ result16 ++ result20 ++ result24 ++ result28
    have hBlockData : (List.range 31).map block = blocks := by rfl
    have hResult0 : block0.map rowTriple = result0 := by
      norm_num [block0, result0, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult4 : block4.map rowTriple = result4 := by
      norm_num [block4, result4, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult8 : block8.map rowTriple = result8 := by
      norm_num [block8, result8, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult12 : block12.map rowTriple = result12 := by
      norm_num [block12, result12, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult16 : block16.map rowTriple = result16 := by
      norm_num [block16, result16, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult20 : block20.map rowTriple = result20 := by
      norm_num [block20, result20, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult24 : block24.map rowTriple = result24 := by
      norm_num [block24, result24, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResult28 : block28.map rowTriple = result28 := by
      norm_num [block28, result28, rowTriple, mixRows, cuts, rowV, rowT, rowQ, pow_two,
        min_def, List.cons.injEq, Prod.mk.injEq]
    have hResults : blocks.map rowTriple = results := by
      simp only [blocks, results, List.map_append, hResult0, hResult4, hResult8, hResult12, hResult16, hResult20, hResult24, hResult28]
    let V (q : ℕ) : ℤ := ((results[q]?).getD (0, 0, 0)).1
    let T (q : ℕ) : ℤ := ((results[q]?).getD (0, 0, 0)).2.1
    let Q (q : ℕ) : ℤ := ((results[q]?).getD (0, 0, 0)).2.2
    let l (q : ℕ) : ℤ := if q ≤ 15 then 0 else 8676
    let r (q : ℕ) : ℤ := if q ≤ 5 then 2940 else if q ≤ 7 then 3960 else if q ≤ 9 then 4050 else if q ≤ 13 then 5874 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · by_cases hl0 : q ≤ 15
        · simpa [l, ite_eq_left hl0] using (hBounds q hq).1
        · have hb := hLower16.trans (hOrder 16 q (by omega) hq)
          simpa [l, ite_eq_right hl0] using hb
      · by_cases hr0 : q ≤ 5
        · have hb := (hOrder q 5 (by omega) (by omega)).trans hUpper5
          simpa [r, ite_eq_left hr0] using hb
        · by_cases hr1 : q ≤ 7
          · have hb := (hOrder q 7 (by omega) (by omega)).trans hUpper7
            simpa [r, ite_eq_right hr0, ite_eq_left hr1] using hb
          · by_cases hr2 : q ≤ 9
            · have hb := (hOrder q 9 (by omega) (by omega)).trans hUpper9
              simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_left hr2] using hb
            · by_cases hr3 : q ≤ 13
              · have hb := (hOrder q 13 (by omega) (by omega)).trans hUpper13
                simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_left hr3] using hb
              · simp only [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3]
                linarith only [(hBounds q hq).2.1, hHigh]
    have hSingleton (q : ℕ) (_ : q < 31) (hq : q < 15) : P (q + 1) = P q + 1 := by
      have hTable : (List.range 15).map (fun q => P (q + 1)) =
          (List.range 15).map (fun q => P q + 1) := by rfl
      simpa [List.getElem?_map, List.getElem?_range, hq] using
        congrArg (fun values : List ℕ => (values[q]?).getD 0) hTable
    let pieceResidual (X : ℕ → ℤ) (K I : ℕ → ℕ) (slope intercept : ℤ) (t : ℕ) : ℤ :=
      let D := (2 : ℤ) ^ K t
      let J := (2 : ℤ) ^ I t
      let w (u : ℤ) := if K t = 0 then u else |D * u - 61440000|
      let line (u : ℤ) := if K t = 0 then slope * u + intercept else
        D * (slope * u + intercept) - 100000 * (((K t : ℤ) - 2) * D * u + 2 * max 0 (61440000 - D * u))
      let tests (u : ℤ) := max 0 (J * w u - 61440000) +
        max 0 (J * line u - 100000 * min (J * (I t : ℤ) * w u) (61440000 + J * ((I t : ℤ) - 3) * w u))
      let DL := D * X t
      let DR := D * X (t + 1)
      let side := if K t = 0 then 0 else
        min (max 0 (2 * 61440000 - 3 * DL) + max 0 (DR - 61440000))
          (max 0 (61440000 - DL) + max 0 (3 * DR - 4 * 61440000))
      tests (X t) + tests (X (t + 1)) + side
    let Profile := ℤ × ℤ × List ℤ × List ℕ × List ℕ
    let pieces (ks : List ℕ) := (ks.length - 1) + 1
    let profilePiece (profile : Profile) (q : ℕ) : ℤ :=
      let (m, b, X, k, i) := profile
      pieceResidual (fun j => (X[j]?).getD 0) (fun j => (k[j]?).getD 0) (fun j => (i[j]?).getD 0) m b q
    let profileError (profile : Profile) : ℤ :=
      ((List.range (pieces profile.2.2.2.1)).map (profilePiece profile)).sum
    let profile0 : Profile := (0, 0, [0, 20480000], [0], [0])
    have hPiece0at0 : profilePiece profile0 0 = 0 := by
      norm_num [profilePiece, profile0, pieceResidual, abs, max_def, min_def]
    have hProf0 : profileError profile0 = 0 := by
      change profilePiece profile0 0 + (0) = 0
      simp only [hPiece0at0, add_zero]
    let profile2 : Profile := (263800, -73728000, [0, 2560000, 3010560], [0, 4], [3, 1])
    have hPiece2at0 : profilePiece profile2 0 = 0 := by
      norm_num [profilePiece, profile2, pieceResidual, abs, max_def, min_def]
    have hPiece2at1 : profilePiece profile2 1 = 0 := by
      norm_num [profilePiece, profile2, pieceResidual, abs, max_def, min_def]
    have hProf2 : profileError profile2 = 0 := by
      change profilePiece profile2 0 + (profilePiece profile2 1 + (0)) = 0
      simp only [hPiece2at0, hPiece2at1, add_zero]
    let profile4 : Profile := (200000, 0, [0, 4147200], [0], [2])
    have hPiece4at0 : profilePiece profile4 0 = 0 := by
      norm_num [profilePiece, profile4, pieceResidual, abs, max_def, min_def]
    have hProf4 : profileError profile4 = 0 := by
      change profilePiece profile4 0 + (0) = 0
      simp only [hPiece4at0, add_zero]
    let profile8 : Profile := (163800, 0, [0, 5822592, 6014976], [0, 3], [2, 1])
    have hPiece8at0 : profilePiece profile8 0 = 0 := by
      norm_num [profilePiece, profile8, pieceResidual, abs, max_def, min_def]
    have hPiece8at1 : profilePiece profile8 1 = 0 := by
      norm_num [profilePiece, profile8, pieceResidual, abs, max_def, min_def]
    have hProf8 : profileError profile8 = 0 := by
      change profilePiece profile8 0 + (profilePiece profile8 1 + (0)) = 0
      simp only [hPiece8at0, hPiece8at1, add_zero]
    let profile9 : Profile := (-155800, 2393006899200, [8884224, 10240000, 15361834, 20480000], [3, 0, 0], [1, 1, 0])
    have hPiece9at0 : profilePiece profile9 0 = 0 := by
      norm_num [profilePiece, profile9, pieceResidual, abs, max_def, min_def]
    have hPiece9at1 : profilePiece profile9 1 = 0 := by
      norm_num [profilePiece, profile9, pieceResidual, abs, max_def, min_def]
    have hPiece9at2 : profilePiece profile9 2 = 0 := by
      norm_num [profilePiece, profile9, pieceResidual, abs, max_def, min_def]
    have hProf9 : profileError profile9 = 0 := by
      change profilePiece profile9 0 + (profilePiece profile9 1 + (profilePiece profile9 2 + (0))) = 0
      simp only [hPiece9at0, hPiece9at1, hPiece9at2, add_zero]
    let profiles : List Profile := [profile0, profile2, profile4, profile8, profile9]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (263800, -73728000, 0, 3010560), (200000, 0, 0, 4147200), (163800, 0, 0, 6014976),
      (-155800, 2393006899200, 8884224, 20480000)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf2, hProf4, hProf8, hProf9]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
    let assigned (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (descriptors[assignment q]?).getD (0, 0, 0, 0)
    have hAssignedMem (q : ℕ) (hq : q < 31) : assigned q ∈ descriptors := by
      let bad (q : ℕ) : ℕ := assignment q + 1 - descriptors.length
      have hTable : (List.range 31).map bad = List.replicate 31 0 := by rfl
      have hBad : bad q ∈ (List.range 31).map bad :=
        List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩
      rw [hTable] at hBad
      have hz : bad q = 0 := (List.mem_replicate.mp hBad).2
      change assignment q + 1 - descriptors.length = 0 at hz
      have hIndex : assignment q < descriptors.length := by omega
      simpa only [assigned, List.getElem?_eq_getElem hIndex, Option.getD_some] using
        (List.getElem_mem hIndex)
    let m (q : ℕ) : ℤ := (assigned q).1
    let b (q : ℕ) : ℤ := (assigned q).2.1
    let badInterval (q : ℕ) : ℤ :=
      max 0 ((assigned q).2.2.1 - 1024 * l (if q < 15 then q else q - 1)) +
        max 0 (1024 * (if q < 15 then r q else if q + 1 = 31 then 20000 else r (q + 1)) - (assigned q).2.2.2)
    have hInterval : (List.range 31).map badInterval = List.replicate 31 0 := by rfl
    have hU := long_averaged_defect_of_signed_profile_assignments
      d 31 15 (by omega) P hSingleton h 20000 hHigh (by linarith only [hHigh])
      Y U hLift l r m b assigned hBox
      (fun q hq a ha => hProfiles (assigned q) (hAssignedMem q hq) d a ha) rfl hInterval
    let Cfix (H : ℤ) : ℤ :=
      W * (23998004110080000000000000 * (1 + 21) * H - 1769324847027978240000000000 * 20) +
      3686093431308288000000 * kappa * H +
      24972948000 * ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum
    let drow (C : ℤ) (i : ℕ) : ℤ :=
      10000000 * (3696 * V i + C * T i) * (j i : ℤ) ^ 2 +
      25572298752000 * (j i : ℤ) * Q i * m i -
      (if i = 31 - 1 then 5897749490093260800 * kappa else 0)
    let endpointInput (i : ℕ) : ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ :=
      (i, V i, T i, Q i, m i, b i, j i)
    let variableTerm (C : ℤ) (row : ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) : ℤ :=
      let (i, V, T, Q, m, _, j) := row
      10000000 * (3696 * V + C * T) * (j : ℤ) ^ 2 + 25572298752000 * (j : ℤ) * Q * m -
        (if i = 31 - 1 then 5897749490093260800 * kappa else 0)
    let constantTerm (row : ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) : ℤ :=
      let (_, _, _, Q, _, b, j) := row
      Q * (j : ℤ) * b
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -4722664826880, 2287991946240, -9167558400, 263800, -73728000, 11531520),
      (1, 11446786391040, -2746023920640, -66421555200, 263800, -73728000, 3843840),
      (2, -18620314352640, 6861807912960, -66421555200, 263800, -73728000, 1921920),
      (3, 144104100940800, -46592414668800, -144489945600, 263800, -73728000, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 43181621683200, -17503232947200, -144489945600, 263800, -73728000, 768768),
      (5, 143482044625920, -52459974927360, -144489945600, 263800, -73728000, 549120),
      (6, -66999238225920, 1724469626880, -144489945600, 200000, 0, 411840),
      (7, 934706818805760, -308697591121920, -270783152640, 200000, 0, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 545675216486400, -207152340595200, -270783152640, 200000, 0, 256256),
      (9, 743813944473600, -278407678348800, -270783152640, 200000, 0, 209664),
      (10, 131488802565120, -130240953722880, -270783152640, 163800, 0, 174720),
      (11, 1393264492139520, -500927660513280, -270783152640, 163800, 0, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 516131923507200, -295172017620480, -270783152640, 163800, 0, 126720),
      (13, 848877992202240, -423697588554240, -270783152640, 163800, 0, 109824),
      (14, -334575890288640, -169845082767360, -270783152640, 0, 0, 96096),
      (15, 2336186135162880, -641543845662720, -307118972160, 0, 0, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1674816054912000, -485907982560000, -307118972160, 0, 0, 128128),
      (17, 1083973719628800, -1396159468704000, -1153163531520, -155800, 2393006899200, 104832),
      (18, -221407398051840, -1416659114078208, -1153163531520, -155800, 2393006899200, 87360),
      (19, 2214073980518400, -2269631976708096, -1153163531520, -155800, 2393006899200, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 364399675960320, -2359785918986496, -1153163531520, -155800, 2393006899200, 63360),
      (21, 927143479342080, -2981299482120960, -1153163531520, -155800, 2393006899200, 54912),
      (22, -1549851786362880, -3359774220042240, -1153163531520, -155800, 2393006899200, 48048),
      (23, 1845061650432000, -1353671294976000, -1153163531520, -155800, 2393006899200, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 1383796237824000, 0, -1153163531520, 0, 0, 96096),
      (25, 2601536927109120, 0, -1153163531520, 0, 0, 68640),
      (26, 1402246854328320, 0, -1153163531520, 0, 0, 51480),
      (27, 2435481378570240, 0, -1153163531520, 0, 0, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 3542518368829440, 0, -1153163531520, 0, 0, 60060),
      (29, 3837728232898560, 0, -1153163531520, 0, 0, 90090),
      (30, 9446715650211840, 0, -1153163531520, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -1591015427744138561096515584000 := by
      rw [hConstantMap]
      norm_num [endInputs, endInput0, endInput4, endInput8, endInput12, endInput16, endInput20, endInput24, endInput28, constantTerm]
    let sumPrefix (p : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range p).map f).sum
    have hTakeSum (row : List ℤ) (i : ℕ) :
        sumPrefix i (fun q => (row[q]?).getD 0) = (row.take i).sum := by
      induction i with
      | zero => rfl
      | succ i ih =>
        change ((List.range (i + 1)).map (fun q => (row[q]?).getD 0)).sum = (row.take (i + 1)).sum
        rw [List.range_succ, List.map_append, List.sum_append, List.take_add_one, List.sum_append]
        change sumPrefix i (fun q => (row[q]?).getD 0) + [(row[i]?).getD 0].sum =
          (row.take i).sum + (row[i]?).toList.sum
        rw [ih]
        cases he : row[i]? <;> simp
    have hPrefix (row : List ℤ) (i : ℕ) :
        sumPrefix i (fun q => (row[q]?).getD 0) =
          ((row.scanl (· + ·) 0)[min i row.length]?).getD 0 := by
      rw [List.getElem?_scanl, ite_eq_left (Nat.min_le_right i row.length), hTakeSum]
      change (row.take i).sum = (row.take (min i row.length)).foldl (· + ·) 0
      rw [← List.sum_eq_foldl]
      by_cases hi : i ≤ row.length
      · rw [min_eq_left hi]
      · rw [min_eq_right (by omega : row.length ≤ i), List.take_of_length_le (by omega : row.length ≤ i),
          List.take_of_length_le (le_refl row.length)]
    let groupSum (pre : ℕ → ℤ) (G : ℕ → ℕ) (q : ℕ) := pre (G (q + 1)) - pre (G q)
    let groupSupport (pre : ℕ → ℤ) (G : ℕ → ℕ) (q : ℕ) :=
      max 0 (groupSum pre G q) * r (G q) + min 0 (groupSum pre G q) * l (G (q + 1) - 1)
    let groupError (pre : ℕ → ℤ) (G : ℕ → ℕ) (q : ℕ) :=
      max 0 ((G q : ℤ) + 1 - (G (q + 1) : ℤ)) +
        sumPrefix (G (q + 1) - G q - 1) (fun u =>
          max 0 (max 0 (groupSum pre G q) - (pre (G q + 1 + u) - pre (G q))))
    let coeff0at0 : List ℤ := [-1434062602094015034935790796800000000, 1529470705209134258798670643200000000,
      -1529677002258274259522971238400000000, 1378569602675570840102114426880000000]
    let coeff0at4 : List ℤ := [-570763380867069115038255022080000000, -105479993259143544939164467200000000,
      -702733155146288181553397760000000000, 759719459977681679689973760000000000]
    let coeff0at8 : List ℤ := [-36047547598879138907160576000000000, 13455491304274427406974976000000000,
      -343715017534789667742893998080000000, 148502904516684267607283466240000000]
    let coeff0at12 : List ℤ := [-187776055347520818192140206080000000, -123905855342881666774478094336000000,
      -230130340678206919089428889600000000, 998410302559199493032509440000000000]
    let coeff0at16 : List ℤ := [426555393117930509964410880000000000, -212258144483984482419842482176000000,
      -460280927138853467726523924480000000, -129967597674597872155817410560000000]
    let coeff0at20 : List ℤ := [-355100274668048299151830548480000000, -308896660037095538491933065216000000,
      -484845417137919766161537368064000000, 77466242202475271980843008000000]
    let coeff0at24 : List ℤ := [472296502084459991547248640000000000, 453019093836114685769809920000000000,
      137351533769460303664250880000000000, 1298815380732264976754933760000000000]
    let coeff0at28 : List ℤ := [472296502084459991547248640000000000, 1151222723830871229396418560000000000,
      -3984973398547506111080417565081600000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 3, 7, 15, 22, 23, 24, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = 4474181984001449603771973519802368000000 := by
      norm_num [Cfix, W, kappa, hConstantSum]
    have hCoeff0at0 : endInput0.map (variableTerm 7392) = coeff0at0 := by
      norm_num [endInput0, coeff0at0, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at4 : endInput4.map (variableTerm 7392) = coeff0at4 := by
      norm_num [endInput4, coeff0at4, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at8 : endInput8.map (variableTerm 7392) = coeff0at8 := by
      norm_num [endInput8, coeff0at8, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at12 : endInput12.map (variableTerm 7392) = coeff0at12 := by
      norm_num [endInput12, coeff0at12, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at16 : endInput16.map (variableTerm 7392) = coeff0at16 := by
      norm_num [endInput16, coeff0at16, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at20 : endInput20.map (variableTerm 7392) = coeff0at20 := by
      norm_num [endInput20, coeff0at20, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at24 : endInput24.map (variableTerm 7392) = coeff0at24 := by
      norm_num [endInput24, coeff0at24, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff0at28 : endInput28.map (variableTerm 7392) = coeff0at28 := by
      norm_num [endInput28, coeff0at28, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoefficients0 : (List.range 31).map (drow 7392) = row0 := by
      rw [hEndpointMap]
      simp only [endInputs, row0, List.map_append, hCoeff0at0, hCoeff0at4, hCoeff0at8, hCoeff0at12, hCoeff0at16, hCoeff0at20, hCoeff0at24, hCoeff0at28]
    let D0 (i : ℕ) : ℤ := (row0[i]?).getD 0
    let prefixValues0 : List ℤ := [0, -1434062602094015034935790796800000000, 95408103115119223862879846400000000,
      -1434268899143155035660091392000000000, -55699296467584195557976965120000000,
      -626462677334653310596231987200000000, -731942670593796855535396454400000000,
      -1434675825740085037088794214400000000, -674956365762403357398820454400000000,
      -711003913361282496305981030400000000, -697548422057008068899006054400000000,
      -1041263439591797736641900052480000000, -892760535075113469034616586240000000,
      -1080536590422634287226756792320000000, -1204442445765515954001234886656000000,
      -1434572786443722873090663776256000000, -436162483884523380058154336256000000,
      -9607090766592870093743456256000000, -221865235250577352513585938432000000,
      -682146162389430820240109862912000000, -812113760064028692395927273472000000,
      -1167214034732076991547757821952000000, -1476110694769172530039690887168000000,
      -1960956111907092296201228255232000000, -1960878645664889820929247412224000000,
      -1488582143580429829381998772224000000, -1035563049744315143612188852224000000,
      -898211515974854839947937972224000000, 400603864757410136806995787776000000,
      872900366841870128354244427776000000, 2024123090672741357750662987776000000,
      -1960850307874764753329754577305600000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 8).map (groupError prefix0 G0) = List.replicate 8 0 := by rfl
    have hSupport0 : (List.range 8).map (groupSupport prefix0 G0) =
        [0, 0, 0, 408035613594169432596535050240000000, -360382892631601223689759214272512000000,
        -4206518839088591891217498205323264000000, 1549324844049505439616860160000000000,
        566755802501351989856698368000000000] := by rfl
    have hZeroFast0 : sumPrefix 8 (groupError prefix0 G0) +
        max 0 (4474181984001449603771973519802368000000 + sumPrefix 8 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 8).map (groupError prefix0 G0)).sum +
        max 0 (4474181984001449603771973519802368000000 + ((List.range 8).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 8 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (4474181984001449603771973519802368000000 + sumPrefix 8 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [9470182516511599007003521843200000000, 75341755468307604589196083200000000,
      -621276909782904066799986278400000000, -841958800194158168204503941120000000]
    let coeff1at4 : List ℤ := [-941509717798453581696812974080000000, -672411513226422110689375027200000000,
      -692250275469301131761418240000000000, -375472621723479058635816960000000000]
    let coeff1at8 : List ℤ := [-523582696068051370638311424000000000, -425173106881132371803897856000000000,
      -486210406392768073817999278080000000, -243895219307462150231697653760000000]
    let coeff1at12 : List ℤ := [-357652637023328274428807086080000000, -307060741114851756673320615936000000,
      -286342672344090483452018688000000000, 408613431280084814722498560000000000]
    let coeff1at16 : List ℤ := [140658043685284537989857280000000000, -762167071415307224547827122176000000,
      -847769243159051861880188436480000000, -574442618538381426194707906560000000]
    let coeff1at20 : List ℤ := [-694624637983166968602537492480000000, -631083746328475447936539426816000000,
      -762835129442670102441533374464000000, -1007954628416710154797021396992000000]
    let coeff1at24 : List ℤ := [472296502084459991547248640000000000, 453019093836114685769809920000000000,
      137351533769460303664250880000000000, 1298815380732264976754933760000000000]
    let coeff1at28 : List ℤ := [472296502084459991547248640000000000, 1151222723830871229396418560000000000,
      -3984973398547506111080417565081600000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 15, 18, 19, 20, 21, 22, 23, 24, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 32811830420118423758609427745210368000000 := by
      norm_num [Cfix, W, kappa, hConstantSum]
    have hCoeff1at0 : endInput0.map (variableTerm 10976) = coeff1at0 := by
      norm_num [endInput0, coeff1at0, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at4 : endInput4.map (variableTerm 10976) = coeff1at4 := by
      norm_num [endInput4, coeff1at4, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at8 : endInput8.map (variableTerm 10976) = coeff1at8 := by
      norm_num [endInput8, coeff1at8, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at12 : endInput12.map (variableTerm 10976) = coeff1at12 := by
      norm_num [endInput12, coeff1at12, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at16 : endInput16.map (variableTerm 10976) = coeff1at16 := by
      norm_num [endInput16, coeff1at16, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at20 : endInput20.map (variableTerm 10976) = coeff1at20 := by
      norm_num [endInput20, coeff1at20, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at24 : endInput24.map (variableTerm 10976) = coeff1at24 := by
      norm_num [endInput24, coeff1at24, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoeff1at28 : endInput28.map (variableTerm 10976) = coeff1at28 := by
      norm_num [endInput28, coeff1at28, variableTerm, kappa, pow_two, List.cons.injEq]
    have hCoefficients1 : (List.range 31).map (drow 10976) = row1 := by
      rw [hEndpointMap]
      simp only [endInputs, row1, List.map_append, hCoeff1at0, hCoeff1at4, hCoeff1at8, hCoeff1at12, hCoeff1at16, hCoeff1at20, hCoeff1at24, hCoeff1at28]
    let D1 (i : ℕ) : ℤ := (row1[i]?).getD 0
    let prefixValues1 : List ℤ := [0, 9470182516511599007003521843200000000, 9545524271979906611592717926400000000,
      8924247362197002544792731648000000000, 8082288562002844376588227706880000000,
      7140778844204390794891414732800000000, 6468367330977968684202039705600000000,
      5776117055508667552440621465600000000, 5400644433785188493804804505600000000,
      4877061737717137123166493081600000000, 4451888630836004751362595225600000000,
      3965678224443236677544595947520000000, 3721783005135774527312898293760000000,
      3364130368112446252884091207680000000, 3057069626997594496210770591744000000,
      2770726954653504012758751903744000000, 3179340385933588827481250463744000000,
      3319998429618873365471107743744000000, 2557831358203566140923280621568000000,
      1710062115044514279043092185088000000, 1135619496506132852848384278528000000,
      440994858522965884245846786048000000, -190088887805509563690692640768000000,
      -952924017248179666132226015232000000, -1960878645664889820929247412224000000,
      -1488582143580429829381998772224000000, -1035563049744315143612188852224000000,
      -898211515974854839947937972224000000, 400603864757410136806995787776000000,
      872900366841870128354244427776000000, 2024123090672741357750662987776000000,
      -1960850307874764753329754577305600000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 9).map (groupError prefix1 G1) = List.replicate 9 0 := by rfl
    have hSupport1 : (List.range 9).map (groupSupport prefix1 G1) =
        [8145937246681301797510730597007360000000, -1847082194799660976044548844158976000000,
        -7355245953647933953672514874900480000000, -4983864158438997253665285797314560000000,
        -6026563359141956619595615284756480000000, -5475282583145852986297416067055616000000,
        -6618357583044605808782743556849664000000, -8745014356143377303018957640302592000000,
        566755802501351989856698368000000000] := by rfl
    have hZeroFast1 : sumPrefix 9 (groupError prefix1 G1) +
        max 0 (32811830420118423758609427745210368000000 + sumPrefix 9 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 9).map (groupError prefix1 G1)).sum +
        max 0 (32811830420118423758609427745210368000000 + ((List.range 9).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 9 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (32811830420118423758609427745210368000000 + sumPrefix 9 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
      simpa only [hPreEq1] using hZeroFast1
    let theta : ℝ := 12 * (h - 1 / 4)
    have hTheta0 : 0 ≤ theta := by
      dsimp [theta]
      linarith only [hLow]
    have hTheta1 : theta ≤ 1 := by
      dsimp [theta]
      linarith only [hHigh]
    have hh : h = (1 - theta) * (((24 : ℤ) : ℝ) / 96) + theta * (((32 : ℤ) : ℝ) / 96) := by
      norm_num [theta] <;> ring
    have hc : c = (1 - theta) * (((7392 : ℤ) : ℝ) / 11088) +
        theta * (((10976 : ℤ) : ℝ) / 11088) := by
      norm_num [c, theta] <;> ring
    have hScore := long_analytical_mixed_aligned_score_of_grouped_endpoints
      1 31 (by norm_num) P p D g K j hFirst hLast hMono hBlocks hG hNj
      pairs hPositive Y U S h c theta hY ((hBounds 30 (by omega)).2.1) m b l r hU hBox
      W 20 kappa 24 7392 32 10976 (by norm_num [kappa]) hTheta0 hTheta1 hh hc
      cuts blocks results hCutData hBlockData 8 9 G0 G1 row0 row1
      4474181984001449603771973519802368000000 32811830420118423758609427745210368000000 (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
theorem long_analytical_table_g_trial_3_score_bound (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ) (hMono : ∀ i : ℕ, i + 1 < 31 → Y i ≤ Y (i + 1)) :
      (fun (P K : ℕ → ℕ) (l r m b : ℕ → ℤ) =>
        (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
          (∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000) → (∀ q < 31, ∀ lo hi s b : ℝ,
          ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
            ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
              (if q + 1 = 31 then (7 : ℝ) / 24 ≤ hi else Y (q + 1) ≤ hi))) →
          (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ 7 / 24 →
            lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
            s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
              (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
          s * Y q + b ≤ U q) → (∀ t < 24, S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
          ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
            (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) → S ≤ (11 : ℝ) / 400)
          (fun l j => ((4 : ℝ) / 3 + (1 - 101 / 112 * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
          (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
          (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
        (fun i => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64,
          96, 128, 256, 512] : List ℕ)[i]?).getD 0)
        (fun i => (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0)
        (fun i => (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[i]?).getD 0)
        (fun i => (([1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500] : List ℤ)[i]?).getD 0)
        (fun i => (([314813, 314813, 314813, 314813, 314813, 314813, 314813, 314813, 314813, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 10351, 0, 100000, 100000, 100000, 100000, 100000, 100000] : List ℤ)[i]?).getD 0)
        (fun i => (([-165888, -165888, -165888, -165888, -165888, -165888, -165888, -165888, -165888, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, -158991360000, 0, -1536000000000, -1536000000000, -1536000000000,
          -1536000000000, -1536000000000, -1536000000000] : List ℤ)[i]?).getD 0) := by
    let P (i : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64,
        96, 128, 256, 512] : List ℕ)[i]?).getD 0
    let p (i : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 2, 3, 1,
        1] : List ℕ)[i]?).getD 0
    let D (i : ℕ) : ℕ := (([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 32, 32, 128, 256] : List ℕ)[i]?).getD 0
    let K (i : ℕ) : ℕ := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0
    let g (i : ℕ) : ℕ := (([0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32, 35, 40, 45, 52, 57, 64, 71, 80, 100, 128,
        156, 192, 304, 448, 1024, 2304] : List ℕ)[i]?).getD 0
    let J (i : ℕ) : ℕ := (([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 209664, 174720, 147840,
        126720, 109824, 96096, 160160, 128128, 104832, 87360, 73920, 63360, 54912, 48048, 144144, 96096,
        68640, 51480, 120120, 60060, 90090, 45045] : List ℕ)[i]?).getD 0
    let l (i : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[i]?).getD 0
    let r (i : ℕ) : ℤ := (([1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
        17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
        17500, 17500] : List ℤ)[i]?).getD 0
    let m (i : ℕ) : ℤ := (([314813, 314813, 314813, 314813, 314813, 314813, 314813, 314813, 314813, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 10351, 0, 100000, 100000, 100000, 100000, 100000, 100000] : List ℤ)[i]?).getD 0
    let b (i : ℕ) : ℤ := (([-165888, -165888, -165888, -165888, -165888, -165888, -165888, -165888, -165888, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, -158991360000, 0, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000] : List ℤ)[i]?).getD 0
    let A (l j : ℕ) : ℝ := ((4 : ℝ) / 3 + (1 - 101 / 112 * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    change (∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000) → (∀ q < 31, ∀ lo hi s b : ℝ,
        ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
          ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
            (if q + 1 = 31 then (7 : ℝ) / 24 ≤ hi else Y (q + 1) ≤ hi))) →
        (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ 7 / 24 →
          lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
          s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
            (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
        s * Y q + b ≤ U q) → (∀ t < 24, S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
        ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
          (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) → S ≤ (11 : ℝ) / 400
    intro hBox hLift hCut
    have hFirst : P 0 = 1 := long_table_b_g_shared_aligned_knots_scales_and_doubles.1
    have hLast : P 31 = 512 := long_table_b_g_shared_aligned_knots_scales_and_doubles.2.1
    have hStrict : StrictMonoOn P (Set.Icc 0 31) := long_table_b_g_shared_aligned_knots_scales_and_doubles.2.2.1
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
    have hYLast : Y (31 - 1) ≤ (7 : ℝ) / 24 := by
      have hb := (hBox 30 (by omega)).2
      have hr : (r 30 : ℝ) / 60000 = 7 / 24 := by norm_num [r]
      exact hb.trans_eq hr
    let ds0 : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 17920000),
        (-65492, 1005957120000, 3065856, 17920000),
        (100000, -1536000000000, 0, 17920000),
        (262625, 0, 0, 3065856),
        (-164103, 2520619468800, 9369600, 17920000),
        (67464, -1036247040000, 9369600, 17920000),
        (47619, -731427840000, 9369600, 17920000)]
    let ds1 : List (ℤ × ℤ × ℤ × ℤ) := [(314813, -165888, 0, 1867776),
        (10351, -158991360000, 0, 17920000),
        (-92056, 1121495040000, 3182592, 9369600),
        (0, 768000000000, 2666496, 9873408),
        (-66667, 1024001280000, 3158016, 17920000),
        (-43392, 666501120000, 3182592, 17920000)]
    let descriptors := ds0 ++ ds1
    let idx (q : ℕ) : ℕ := (([7, 7, 7, 7, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 2, 2, 2, 2, 2, 2] : List ℕ)[q]?).getD 0
    let descriptor (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (descriptors[idx q]?).getD (0, 0, 0, 17920000)
    let Enclosure := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
    let enclosure (q : ℕ) : Enclosure :=
      let (a, b, low, high) := descriptor q
      (a, b, low, high, l (if q < 15 then q else q - 1), if q < 15 then r q else if q + 1 = 31 then 17500 else r (q + 1))
    let enclosures : List Enclosure := [(314813, -165888, 0, 1867776, 0, 1824),
        (314813, -165888, 0, 1867776, 0, 1824),
        (314813, -165888, 0, 1867776, 0, 1824),
        (314813, -165888, 0, 1867776, 0, 1824),
        (314813, -165888, 0, 1867776, 0, 1824),
        (314813, -165888, 0, 1867776, 0, 1824),
        (314813, -165888, 0, 1867776, 0, 1824),
        (314813, -165888, 0, 1867776, 0, 1824),
        (314813, -165888, 0, 1867776, 0, 1824),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (10351, -158991360000, 0, 17920000, 0, 17500),
        (0, 0, 0, 17920000, 0, 17500),
        (100000, -1536000000000, 0, 17920000, 0, 17500),
        (100000, -1536000000000, 0, 17920000, 0, 17500),
        (100000, -1536000000000, 0, 17920000, 0, 17500),
        (100000, -1536000000000, 0, 17920000, 0, 17500),
        (100000, -1536000000000, 0, 17920000, 0, 17500),
        (100000, -1536000000000, 0, 17920000, 0, 17500)]
    let enclosureResult (u : Enclosure) : ℤ × ℤ × ℤ :=
      let (a, b, low, high, lq, rq) := u
      (a, b, max 0 (low - 1024 * lq) + max 0 (1024 * rq - high))
    have hEnclosures : (List.range 31).map enclosure = enclosures := by rfl
    have hAssignment : (List.range 31).map (fun q => enclosureResult (enclosure q)) =
        (List.range 31).map (fun q => (m q, b q, (0 : ℤ))) := by
      change (List.range 31).map (enclosureResult ∘ enclosure) = _
      rw [← List.map_map, hEnclosures]
      rfl
    have hSingleton : ∀ q < 31, q < 15 → P (q + 1) = P q + 1 := by
      have hSteps : (List.range 15).map (fun q => P (q + 1)) = (List.range 15).map (fun q => P q + 1) := by rfl
      intro q _ hq
      simpa [List.getElem?_map, List.getElem?_range, hq] using
        congrArg (fun xs : List ℕ => (xs[q]?).getD 0) hSteps
    have hU : ∀ q < 31, (m q : ℝ) / 100000 * Y q + (b q : ℝ) / 6144000000000 ≤ U q := by
      refine long_averaged_defect_of_signed_profile_lookup d 31 15 (by norm_num) P hSingleton
        (7 / 24) 17500 (by norm_num) (by norm_num) Y U hLift l r m b descriptors idx 0 17920000 hBox ?_ hAssignment
      intro a ha
      change a ∈ ds0 ++ ds1 at ha
      rcases List.mem_append.mp ha with hHere | hRest
      · exact long_first_two_g_trials_scalar_profile_bounds a hHere
      · exact long_g_scalar_profile_bounds_7_through_12 a hRest
    let pairs : List (ℕ × ℕ) := [(0, 215587680), (1, 21442608), (10, 28680288), (15, 3365406), (17, 10217768), (19, 5717811)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 215587680), (1, 2, 21442608), (10, 11, 28680288), (15, 16, 3365406), (19, 24, 10217768), (23,
        32, 5717811)]
    let Block := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
    let blocks : List Block := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5), (4, 5, 5, 6, 5, 7),
        (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13), (8, 9, 9, 10, 13, 15), (9, 10,
        10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22), (12, 13, 13, 14, 22, 25),
        (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35), (16, 9, 18, 20, 35,
        40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57), (20, 13, 26,
        28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100), (24,
        5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192), (27, 2, 64, 96, 192,
        304), (28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let results : List (ℤ × ℤ × ℤ) := [(-475054272, 1680822528, -215587680), (22374944064, -2023904256, -258472896), (6733926144, 5007881472,
        -258472896), (180183041280, -31901041920, -258472896), (111874720320, -7975260480, -258472896),
        (232656532416, -30305989824, -258472896), (73664946432, 19140625152, -258472896),
        (1079506517760, -223307293440, -258472896), (779143717440, -135579428160, -258472896),
        (1022686695360, -183430991040, -258472896), (280402062336, -183474052608, -573956064),
        (1464951121920, -507708907008, -573956064), (693238658112, -371137225728, -573956064),
        (1031885604288, -509741781504, -573956064), (-15489543168, -369296633856, -573956064),
        (2296103749632, -747633142272, -627802560), (1729650827520, -722129468640, -627802560),
        (2254817537280, -934462937760, -627802560), (1311862438656, -258356305152, -627802560),
        (3358452734208, -973901541888, -873028992), (1886452888320, -892365178144, -873028992),
        (2640666099456, -1144055551584, -873028992), (628329360384, -1109502974976, -873028992),
        (2196477803520, -685114214400, -1055998944), (2027517972480, -991077331200, -1055998944),
        (3446780553216, -633807913728, -1055998944), (2703357296640, -913386000384, -1055998944),
        (2838525161472, 0, -1055998944), (4460539539456, 0, -1055998944), (4325371674624, 0,
        -1055998944), (10272757727232, 0, -1055998944)]
    let mix (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun entry => entry.2.2 * f entry.1 entry.2.1)).sum
    let cols (u : Block) : ℤ × ℤ × ℤ :=
      let (q, p, left, right, g, gNext) := u
      let N : ℤ := ((p * right : ℕ) : ℤ)
      (mix (fun k ell => (4 : ℤ) * (ell : ℤ) * N + 6 * (ell : ℤ) *
        (((p : ℤ) + 1) ^ 2 * (g : ℤ) - (p : ℤ) ^ 2 * (gNext : ℤ) - N * (if k ≤ q then 1 else 0))),
       mix (fun _ ell => 2 * ((p : ℤ) ^ 2 * (gNext : ℤ) * ((min ell (2 * ell - right) : ℕ) : ℤ) -
         ((p : ℤ) + 1) ^ 2 * (g : ℤ) * ((min ell (2 * ell - left) : ℕ) : ℤ))),
       mix (fun k ell => -(ell : ℤ) * (if k ≤ q then 1 else 0)))
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    have hBlockData : (List.range 31).map (fun q => (q, p q, P q, P (q + 1), g q, g (q + 1))) = blocks := by rfl
    have hResult : blocks.map cols = results := by rfl
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = 1055998944 := by norm_num [cuts]
    let rowAt (q : ℕ) : ℤ × ℤ × ℤ := (results[q]?).getD (0, 0, 0)
    let signed (q : ℕ) : ℤ :=
      10000000 * (3696 * (rowAt q).1 + 9999 * (rowAt q).2.1) * (J q : ℤ) ^ 2 +
        25572298752000 * (J q : ℤ) * (rowAt q).2.2 * m q - (if q = 31 - 1 then 5897749490093260800 * 0 else 0)
    let Cfix : ℤ := 1055998944 * (23998004110080000000000000 * ((4 : ℤ) + 21) * 28 - 1769324847027978240000000000 * 55) +
      3686093431308288000000 * 0 * 28 + 24972948000 * ((List.range 31).map (fun q => (rowAt q).2.2 * (J q : ℤ) * b q)).sum
    let EndpointInput := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
    let input (q : ℕ) : EndpointInput := ((rowAt q).1, (rowAt q).2.1, (rowAt q).2.2, J q, m q, b q)
    let inputs : List EndpointInput := [(-475054272, 1680822528, -215587680, 11531520, 314813, -165888), (22374944064, -2023904256,
        -258472896, 3843840, 314813, -165888), (6733926144, 5007881472, -258472896, 1921920, 314813,
        -165888), (180183041280, -31901041920, -258472896, 1153152, 314813, -165888), (111874720320,
        -7975260480, -258472896, 768768, 314813, -165888), (232656532416, -30305989824, -258472896,
        549120, 314813, -165888), (73664946432, 19140625152, -258472896, 411840, 314813, -165888),
        (1079506517760, -223307293440, -258472896, 320320, 314813, -165888), (779143717440,
        -135579428160, -258472896, 256256, 314813, -165888), (1022686695360, -183430991040, -258472896,
        209664, 0, 0), (280402062336, -183474052608, -573956064, 174720, 0, 0), (1464951121920,
        -507708907008, -573956064, 147840, 0, 0), (693238658112, -371137225728, -573956064, 126720, 0,
        0), (1031885604288, -509741781504, -573956064, 109824, 0, 0), (-15489543168, -369296633856,
        -573956064, 96096, 0, 0), (2296103749632, -747633142272, -627802560, 160160, 0, 0),
        (1729650827520, -722129468640, -627802560, 128128, 0, 0), (2254817537280, -934462937760,
        -627802560, 104832, 0, 0), (1311862438656, -258356305152, -627802560, 87360, 0, 0),
        (3358452734208, -973901541888, -873028992, 73920, 0, 0), (1886452888320, -892365178144,
        -873028992, 63360, 0, 0), (2640666099456, -1144055551584, -873028992, 54912, 0, 0),
        (628329360384, -1109502974976, -873028992, 48048, 0, 0), (2196477803520, -685114214400,
        -1055998944, 144144, 10351, -158991360000), (2027517972480, -991077331200, -1055998944, 96096,
        0, 0), (3446780553216, -633807913728, -1055998944, 68640, 100000, -1536000000000),
        (2703357296640, -913386000384, -1055998944, 51480, 100000, -1536000000000), (2838525161472, 0,
        -1055998944, 120120, 100000, -1536000000000), (4460539539456, 0, -1055998944, 60060, 100000,
        -1536000000000), (4325371674624, 0, -1055998944, 90090, 100000, -1536000000000),
        (10272757727232, 0, -1055998944, 45045, 100000, -1536000000000)]
    let coeff (a : EndpointInput) : ℤ :=
      let (v, t, q, j, m, _b) := a
      10000000 * (3696 * v + 9999 * t) * j ^ 2 + 25572298752000 * j * q * m
    let fixedPart (a : EndpointInput) : ℤ :=
      let (_v, _t, q, j, _m, b) := a
      q * j * b
    let row : List ℤ := [-85017191267596452338073600000, 1230252644537574710698164879360000,
        -1230253062838321916743589560320000, 2214455178468381685302121463808000,
        372764578215304993254640975872000, 536514831157123843413749268480000,
        -70559108387992601845448048640000, 1136242017898109937068047073280000,
        467578064679708164209061658624000, 855320475643980190580736000000000,
        -243664401397996767412224000000000, 73848861414364878471168000000000,
        -184472387253508641914880000000000, -154753721499071967374868480000000,
        -346277360895751583453675520000000, 259286607671279961636864000000000,
        -135895366434385641052569600000000, -110984291067725963093606400000000,
        172885443832590755954688000000000, 146155511299267726147584000000000,
        -78299791080022687481856000000000, -50642717626277563701657600000000,
        -202502406119784245585510400000000, 223110076673742781166993276928000,
        -223111100259099078701875200000000, 116262544078909123264512000000000,
        -116262065237819570454528000000000, 1189378291122660425859072000000000,
        432501196771876518494208000000000, 1054221667131449013829632000000000,
        648751795157814777741312000000000]
    have hInputs : (List.range 31).map input = inputs := by rfl
    have hLiteralRow : inputs.map coeff = row := by rfl
    have hRow : (List.range 31).map signed = row := by
      calc
        _ = (List.range 31).map (coeff ∘ input) := by
          apply List.map_congr_left
          intro q _
          simp only [signed, coeff, input, Function.comp_apply, mul_zero, ite_self, sub_zero]
        _ = inputs.map coeff := by rw [← List.map_map, hInputs]
        _ = row := hLiteralRow
    have hFixedMap : (List.range 31).map (fun q => (rowAt q).2.2 * (J q : ℤ) * b q) = inputs.map fixedPart := by
      change (List.range 31).map (fixedPart ∘ input) = _
      rw [← List.map_map, hInputs]
    have hFixed : Cfix = -66780647161275582721274107643559936000 := by
      dsimp only [Cfix]
      rw [hFixedMap]
      rfl
    let G (q : ℕ) : ℕ := (([0, 1, 3, 4, 5, 7, 8, 9, 15, 25, 27, 28, 29, 30, 31] : List ℕ)[q]?).getD 0
    let sumPrefix (p : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range p).map f).sum
    let prefixValue (q : ℕ) : ℤ := sumPrefix q (fun i => (row[i]?).getD 0)
    let groupSum (q : ℕ) : ℤ := prefixValue (G (q + 1)) - prefixValue (G q)
    let support (q : ℕ) : ℤ := max 0 (groupSum q) * r (G q) + min 0 (groupSum q) * l (G (q + 1) - 1)
    let discrepancy (q : ℕ) : ℤ := max 0 ((G q : ℤ) + 1 - (G (q + 1) : ℤ)) +
      sumPrefix (G (q + 1) - G q - 1) (fun u =>
        max 0 (max 0 (groupSum q) - (prefixValue (G q + 1 + u) - prefixValue (G q))))
    have hZero : sumPrefix 14 discrepancy + max 0 (-66780647161275582721274107643559936000 + sumPrefix 14 support) = 0 := by
      change ((List.range 14).map discrepancy).sum + max 0 (-66780647161275582721274107643559936000 + ((List.range 14).map support).sum) = 0
      have hDiscrepancy : (List.range 14).map discrepancy = List.replicate 14 0 := by rfl
      have hSupport : (List.range 14).map support = [0, 0, 4039166245526328193991069549985792000, 679922590664716307696465139990528000,
        849903238330895384620581424988160000, 2072505440646152525212117861662720000,
        852862389975787691517328465330176000, 25655210281905684480000000000000,
        34420567755792558446346240000000, 8379719067174174720000000000000,
        20814120094646557452533760000000000000, 7568770943507839073648640000000000000,
        18448879174800357742018560000000000000, 11353156415261758610472960000000000000] := by rfl
      rw [hDiscrepancy, hSupport]
      rfl
    have hRaw : ∀ entry ∈ pairs, K entry.1 < 31 ∧
        S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
          ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
            (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have ht : entry.1 < 24 := by
        simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hEntry
        rcases hEntry with h | h | h | h | h | h <;> rw [h] <;> norm_num
      exact ⟨hIndex _ ht, hCut _ ht⟩
    have hScore := long_analytical_mixed_aligned_score_of_grouped_endpoints
      4 31 (by norm_num) P p D g K J hFirst hLast hStrict hBlocks hG hScale
      pairs (by norm_num [pairs]) Y U S (7 / 24) (101 / 112) 0 hMono hYLast m b l r hU hBox
      1055998944 55 0 28 9999 28 9999 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      cuts blocks results hCutData hBlockData 14 14 G G row row (-66780647161275582721274107643559936000) (-66780647161275582721274107643559936000)
      (by rfl) (by rfl) (by rfl) (by rfl) hWData
      (by simpa only [Nat.cast_ofNat] using hRaw) hResult hRow hFixed hZero hRow hFixed hZero
    linarith only [hScore]
theorem long_analytical_table_g_trials_5_and_6_score_bounds (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ) (hMono : ∀ i : ℕ, i + 1 < 31 → Y i ≤ Y (i + 1)) :
      (fun P K : ℕ → ℕ =>
        (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
          (∀ q < 31, ∀ lo hi s b : ℝ,
          ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
            ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
              (if q + 1 = 31 then (7 : ℝ) / 24 ≤ hi else Y (q + 1) ≤ hi))) →
          (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ 7 / 24 →
            lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
            s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
              (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
          s * Y q + b ≤ U q) → (∀ t < 24, S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
          ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
            (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) →
          ((fun l r : ℕ → ℤ => ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000)
            (fun i => (([0, 0, 0, 0, 0, 0, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220,
          11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220] : List ℤ)[i]?).getD 0)
            (fun i => (([2994, 2994, 3108, 9150, 9150, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500, 17500] : List ℤ)[i]?).getD 0) → S ≤ (11 : ℝ) / 400) ∧
          ((fun l r : ℕ → ℤ => ∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000)
            (fun i => (([0, 0, 0, 0, 0, 0, 0, 0, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824,
          1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824] : List ℤ)[i]?).getD 0)
            (fun i => (([690, 690, 690, 690, 690, 690, 11220, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500] : List ℤ)[i]?).getD 0) → S ≤ (11 : ℝ) / 400))
          (fun l j => ((4 : ℝ) / 3 + (1 - 101 / 112 * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
          (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
          (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
        (fun i => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64,
          96, 128, 256, 512] : List ℕ)[i]?).getD 0)
        (fun i => (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0) := by
    let P (i : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64,
        96, 128, 256, 512] : List ℕ)[i]?).getD 0
    let p (i : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 2, 3, 1,
        1] : List ℕ)[i]?).getD 0
    let D (i : ℕ) : ℕ := (([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 32, 32, 128, 256] : List ℕ)[i]?).getD 0
    let K (i : ℕ) : ℕ := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0
    let g (i : ℕ) : ℕ := (([0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32, 35, 40, 45, 52, 57, 64, 71, 80, 100, 128,
        156, 192, 304, 448, 1024, 2304] : List ℕ)[i]?).getD 0
    let J (i : ℕ) : ℕ := (([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 209664, 174720, 147840,
        126720, 109824, 96096, 160160, 128128, 104832, 87360, 73920, 63360, 54912, 48048, 144144, 96096,
        68640, 51480, 120120, 60060, 90090, 45045] : List ℕ)[i]?).getD 0
    let A (l j : ℕ) : ℝ := ((4 : ℝ) / 3 + (1 - 101 / 112 * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    let l5 (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220,
        11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220, 11220] : List ℤ)[q]?).getD 0
    let r5 (q : ℕ) : ℤ := (([2994, 2994, 3108, 9150, 9150, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
        17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
        17500, 17500, 17500] : List ℤ)[q]?).getD 0
    let l6 (q : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 0, 0, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824,
        1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824, 1824] : List ℤ)[q]?).getD 0
    let r6 (q : ℕ) : ℤ := (([690, 690, 690, 690, 690, 690, 11220, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
        17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
        17500, 17500] : List ℤ)[q]?).getD 0
    change (∀ q < 31, ∀ lo hi s b : ℝ,
        ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
          ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
            (if q + 1 = 31 then (7 : ℝ) / 24 ≤ hi else Y (q + 1) ≤ hi))) →
        (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ 7 / 24 →
          lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
          s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
            (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
        s * Y q + b ≤ U q) → (∀ t < 24, S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
        ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
          (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) →
      ((∀ q < 31, (l5 q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r5 q : ℝ) / 60000) → S ≤ (11 : ℝ) / 400) ∧
      ((∀ q < 31, (l6 q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r6 q : ℝ) / 60000) → S ≤ (11 : ℝ) / 400)
    intro hLift hCut
    have hFirst : P 0 = 1 := long_table_b_g_shared_aligned_knots_scales_and_doubles.1
    have hLast : P 31 = 512 := long_table_b_g_shared_aligned_knots_scales_and_doubles.2.1
    have hStrict : StrictMonoOn P (Set.Icc 0 31) := long_table_b_g_shared_aligned_knots_scales_and_doubles.2.2.1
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
    let ds0 : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 17920000),
        (-65492, 1005957120000, 3065856, 17920000),
        (100000, -1536000000000, 0, 17920000),
        (262625, 0, 0, 3065856),
        (-164103, 2520619468800, 9369600, 17920000),
        (67464, -1036247040000, 9369600, 17920000),
        (47619, -731427840000, 9369600, 17920000)]
    let ds1 : List (ℤ × ℤ × ℤ × ℤ) := [(314813, -165888, 0, 1867776),
        (10351, -158991360000, 0, 17920000),
        (-92056, 1121495040000, 3182592, 9369600),
        (0, 768000000000, 2666496, 9873408),
        (-66667, 1024001280000, 3158016, 17920000),
        (-43392, 666501120000, 3182592, 17920000)]
    let ds2 : List (ℤ × ℤ × ℤ × ℤ) := [(260328, 0, 0, 3182592),
        (100000, 0, 0, 9873408),
        (-200000, 3072000000000, 11489280, 17920000),
        (-21508, 330362880000, 11489280, 17920000),
        (-17857, 274283520000, 11489280, 17920000),
        (471739, 0, 0, 706560),
        (67380, -3686400, 0, 11489280),
        (-42857, 658283520000, 1867776, 17920000)]
    let descriptors := ds0 ++ (ds1 ++ ds2)
    have hSingleton : ∀ q < 31, q < 15 → P (q + 1) = P q + 1 := by
      have hSteps : (List.range 15).map (fun q => P (q + 1)) = (List.range 15).map (fun q => P q + 1) := by rfl
      intro q _ hq
      simpa [List.getElem?_map, List.getElem?_range, hq] using
        congrArg (fun xs : List ℕ => (xs[q]?).getD 0) hSteps
    have hScalar : ∀ a ∈ descriptors, ∀ e k : ℕ, 3 * k ≤ 2 ^ e →
        (fun z : ℝ =>
          (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
          (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
            (LongAudit.B e k : ℝ) / (2 : ℝ) ^ e - 2 * z) ((k : ℝ) / (2 : ℝ) ^ e) := by
      intro a ha
      change a ∈ ds0 ++ (ds1 ++ ds2) at ha
      rcases List.mem_append.mp ha with hHere | hRest
      · exact long_first_two_g_trials_scalar_profile_bounds a hHere
      · rcases List.mem_append.mp hRest with hHere | hRest
        · exact long_g_scalar_profile_bounds_7_through_12 a hHere
        · exact long_g_scalar_profile_bounds_13_through_20 a hRest
    constructor
    · intro hBox
      let l := l5
      let r := r5
      let m (i : ℕ) : ℤ := (([262625, 262625, 260328, 100000, 100000, 0, -200000, -200000, -200000, -200000, -21508, 0, 0, -17857,
          0, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000,
          100000, 100000, 100000, 100000, 100000] : List ℤ)[i]?).getD 0
      let b (i : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, 3072000000000, 3072000000000, 3072000000000, 3072000000000, 330362880000, 0, 0,
          274283520000, 0, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
          -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
          -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000] : List ℤ)[i]?).getD 0
      have hYLast : Y (31 - 1) ≤ (7 : ℝ) / 24 := by
        have hb := (hBox 30 (by omega)).2
        have hr : (r 30 : ℝ) / 60000 = 7 / 24 := by norm_num [r, r5]
        exact hb.trans_eq hr
      let idx (q : ℕ) : ℕ := (([3, 3, 13, 14, 14, 0, 15, 15, 15, 15, 16, 0, 0, 17, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] : List ℕ)[q]?).getD 0
      let descriptor (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (descriptors[idx q]?).getD (0, 0, 0, 17920000)
      let Enclosure := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
      let enclosure (q : ℕ) : Enclosure :=
        let (a, b, low, high) := descriptor q
        (a, b, low, high, l (if q < 15 then q else q - 1), if q < 15 then r q else if q + 1 = 31 then 17500 else r (q + 1))
      let enclosures : List Enclosure := [(262625, 0, 0, 3065856, 0, 2994),
          (262625, 0, 0, 3065856, 0, 2994),
          (260328, 0, 0, 3182592, 0, 3108),
          (100000, 0, 0, 9873408, 0, 9150),
          (100000, 0, 0, 9873408, 0, 9150),
          (0, 0, 0, 17920000, 0, 17500),
          (-200000, 3072000000000, 11489280, 17920000, 11220, 17500),
          (-200000, 3072000000000, 11489280, 17920000, 11220, 17500),
          (-200000, 3072000000000, 11489280, 17920000, 11220, 17500),
          (-200000, 3072000000000, 11489280, 17920000, 11220, 17500),
          (-21508, 330362880000, 11489280, 17920000, 11220, 17500),
          (0, 0, 0, 17920000, 11220, 17500),
          (0, 0, 0, 17920000, 11220, 17500),
          (-17857, 274283520000, 11489280, 17920000, 11220, 17500),
          (0, 0, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500),
          (100000, -1536000000000, 0, 17920000, 11220, 17500)]
      let enclosureResult (u : Enclosure) : ℤ × ℤ × ℤ :=
        let (a, b, low, high, lq, rq) := u
        (a, b, max 0 (low - 1024 * lq) + max 0 (1024 * rq - high))
      have hEnclosures : (List.range 31).map enclosure = enclosures := by rfl
      have hAssignment : (List.range 31).map (fun q => enclosureResult (enclosure q)) =
          (List.range 31).map (fun q => (m q, b q, (0 : ℤ))) := by
        change (List.range 31).map (enclosureResult ∘ enclosure) = _
        rw [← List.map_map, hEnclosures]
        rfl
      have hU : ∀ q < 31, (m q : ℝ) / 100000 * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
        long_averaged_defect_of_signed_profile_lookup d 31 15 (by norm_num) P hSingleton
          (7 / 24) 17500 (by norm_num) (by norm_num) Y U hLift l r m b descriptors idx 0 17920000 hBox hScalar hAssignment
      let pairs : List (ℕ × ℕ) := [(0, 15639960), (1, 1642655), (3, 3002230), (4, 703738), (6, 5078160)]
      let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 15639960), (1, 2, 1642655), (3, 4, 3002230), (4, 5, 703738), (6, 7, 5078160)]
      let Block := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
      let blocks : List Block := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5), (4, 5, 5, 6, 5, 7),
          (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13), (8, 9, 9, 10, 13, 15), (9, 10,
          10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22), (12, 13, 13, 14, 22, 25),
          (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35), (16, 9, 18, 20, 35,
          40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57), (20, 13, 26,
          28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100), (24,
          5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192), (27, 2, 64, 96, 192,
          304), (28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
      let results : List (ℤ × ℤ × ℤ) := [(-47679520, 108720080, -15639960), (1418690280, -135002560, -18925270), (317380560, 303467920,
          -18925270), (10287897200, -2523346000, -30934190), (4298481600, -1777813800, -34452880),
          (11057874240, -4087395480, -34452880), (-12880000000, -9354280992, -70000000), (48720000000,
          -18546480352, -70000000), (23100000000, -18486083600, -70000000), (32900000000, -21937651200,
          -70000000), (-6720000000, -25431425280, -70000000), (67200000000, -36481501440, -70000000),
          (11060000000, -43794051840, -70000000), (28140000000, 0, -70000000), (-47040000000, 0,
          -70000000), (127680000000, 0, -70000000), (84000000000, 0, -70000000), (112000000000, 0,
          -70000000), (42000000000, 0, -70000000), (199920000000, 0, -70000000), (98560000000, 0,
          -70000000), (144480000000, 0, -70000000), (6720000000, 0, -70000000), (145600000000, 0,
          -70000000), (134400000000, 0, -70000000), (228480000000, 0, -70000000), (179200000000, 0,
          -70000000), (188160000000, 0, -70000000), (295680000000, 0, -70000000), (286720000000, 0,
          -70000000), (680960000000, 0, -70000000)]
      let mix (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun entry => entry.2.2 * f entry.1 entry.2.1)).sum
      let cols (u : Block) : ℤ × ℤ × ℤ :=
        let (q, p, left, right, g, gNext) := u
        let N : ℤ := ((p * right : ℕ) : ℤ)
        (mix (fun k ell => (4 : ℤ) * (ell : ℤ) * N + 6 * (ell : ℤ) *
          (((p : ℤ) + 1) ^ 2 * (g : ℤ) - (p : ℤ) ^ 2 * (gNext : ℤ) - N * (if k ≤ q then 1 else 0))),
         mix (fun _ ell => 2 * ((p : ℤ) ^ 2 * (gNext : ℤ) * ((min ell (2 * ell - right) : ℕ) : ℤ) -
           ((p : ℤ) + 1) ^ 2 * (g : ℤ) * ((min ell (2 * ell - left) : ℕ) : ℤ))),
         mix (fun k ell => -(ell : ℤ) * (if k ≤ q then 1 else 0)))
      have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
      have hBlockData : (List.range 31).map (fun q => (q, p q, P q, P (q + 1), g q, g (q + 1))) = blocks := by rfl
      have hResult : blocks.map cols = results := by rfl
      have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = 70000000 := by norm_num [cuts]
      let rowAt (q : ℕ) : ℤ × ℤ × ℤ := (results[q]?).getD (0, 0, 0)
      let signed (q : ℕ) : ℤ :=
        10000000 * (3696 * (rowAt q).1 + 9999 * (rowAt q).2.1) * (J q : ℤ) ^ 2 +
          25572298752000 * (J q : ℤ) * (rowAt q).2.2 * m q - (if q = 31 - 1 then 5897749490093260800 * 0 else 0)
      let Cfix : ℤ := 70000000 * (23998004110080000000000000 * ((4 : ℤ) + 21) * 28 - 1769324847027978240000000000 * 55) +
        3686093431308288000000 * 0 * 28 + 24972948000 * ((List.range 31).map (fun q => (rowAt q).2.2 * (J q : ℤ) * b q)).sum
      let EndpointInput := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
      let input (q : ℕ) : EndpointInput := ((rowAt q).1, (rowAt q).2.1, (rowAt q).2.2, J q, m q, b q)
      let inputs : List EndpointInput := [(-47679520, 108720080, -15639960, 11531520, 262625, 0), (1418690280, -135002560, -18925270, 3843840,
          262625, 0), (317380560, 303467920, -18925270, 1921920, 260328, 0), (10287897200, -2523346000,
          -30934190, 1153152, 100000, 0), (4298481600, -1777813800, -34452880, 768768, 100000, 0),
          (11057874240, -4087395480, -34452880, 549120, 0, 0), (-12880000000, -9354280992, -70000000,
          411840, -200000, 3072000000000), (48720000000, -18546480352, -70000000, 320320, -200000,
          3072000000000), (23100000000, -18486083600, -70000000, 256256, -200000, 3072000000000),
          (32900000000, -21937651200, -70000000, 209664, -200000, 3072000000000), (-6720000000,
          -25431425280, -70000000, 174720, -21508, 330362880000), (67200000000, -36481501440, -70000000,
          147840, 0, 0), (11060000000, -43794051840, -70000000, 126720, 0, 0), (28140000000, 0, -70000000,
          109824, -17857, 274283520000), (-47040000000, 0, -70000000, 96096, 0, 0), (127680000000, 0,
          -70000000, 160160, 100000, -1536000000000), (84000000000, 0, -70000000, 128128, 100000,
          -1536000000000), (112000000000, 0, -70000000, 104832, 100000, -1536000000000), (42000000000, 0,
          -70000000, 87360, 100000, -1536000000000), (199920000000, 0, -70000000, 73920, 100000,
          -1536000000000), (98560000000, 0, -70000000, 63360, 100000, -1536000000000), (144480000000, 0,
          -70000000, 54912, 100000, -1536000000000), (6720000000, 0, -70000000, 48048, 100000,
          -1536000000000), (145600000000, 0, -70000000, 144144, 100000, -1536000000000), (134400000000, 0,
          -70000000, 96096, 100000, -1536000000000), (228480000000, 0, -70000000, 68640, 100000,
          -1536000000000), (179200000000, 0, -70000000, 51480, 100000, -1536000000000), (188160000000, 0,
          -70000000, 120120, 100000, -1536000000000), (295680000000, 0, -70000000, 60060, 100000,
          -1536000000000), (286720000000, 0, -70000000, 90090, 100000, -1536000000000), (680960000000, 0,
          -70000000, 45045, 100000, -1536000000000)]
      let coeff (a : EndpointInput) : ℤ :=
        let (v, t, q, j, m, _b) := a
        10000000 * (3696 * v + 9999 * t) * j ^ 2 + 25572298752000 * j * q * m
      let fixedPart (a : EndpointInput) : ℤ :=
        let (_v, _t, q, j, _m, b) := a
        q * j * b
      let row : List ℤ := [2237704452366218035200000000, 86727123770386101062860800000000, -86728358909521938589050470400000,
          78896832943176556019712000000000, -78896572868806680379392000000000,
          107908086617210880000000000, -91943400095711274958848000000000,
          109161256095923880296448000000000, 26427115718454334980096000000000,
          32089636500160225738752000000000, -78482164865543653294080000000000,
          -25442761485517046415360000000000, -63753140135138363965440000000000,
          16054956638510273003520000000000, -16054984723031654400000000000000,
          92379872414269440000000000000000, 28032513008467968000000000000000,
          26726716008824832000000000000000, -3791023547351040000000000000000,
          27142831315353600000000000000000, 3282066847825920000000000000000,
          6272209775178547200000000000000, -8027492361515827200000000000000,
          86008846730526720000000000000000, 28669615576842240000000000000000,
          27499427185950720000000000000000, 8337592285102080000000000000000,
          78841442836316160000000000000000, 28669615576842240000000000000000,
          69882187968552960000000000000000, 43004423365263360000000000000000]
      have hInputs : (List.range 31).map input = inputs := by rfl
      have hLiteralRow : inputs.map coeff = row := by rfl
      have hRow : (List.range 31).map signed = row := by
        calc
          _ = (List.range 31).map (coeff ∘ input) := by
            apply List.map_congr_left
            intro q _
            simp only [signed, coeff, input, Function.comp_apply, mul_zero, ite_self, sub_zero]
          _ = inputs.map coeff := by rw [← List.map_map, hInputs]
          _ = row := hLiteralRow
      have hFixedMap : (List.range 31).map (fun q => (rowAt q).2.2 * (J q : ℤ) * b q) = inputs.map fixedPart := by
        change (List.range 31).map (fixedPart ∘ input) = _
        rw [← List.map_map, hInputs]
      have hFixed : Cfix = -8474019339864215686348800000000000000 := by
        dsimp only [Cfix]
        rw [hFixedMap]
        rfl
      let G (q : ℕ) : ℕ := (([0, 7, 13, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ)[q]?).getD 0
      let sumPrefix (p : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range p).map f).sum
      let prefixValue (q : ℕ) : ℤ := sumPrefix q (fun i => (row[i]?).getD 0)
      let groupSum (q : ℕ) : ℤ := prefixValue (G (q + 1)) - prefixValue (G q)
      let support (q : ℕ) : ℤ := max 0 (groupSum q) * r (G q) + min 0 (groupSum q) * l (G (q + 1) - 1)
      let discrepancy (q : ℕ) : ℤ := max 0 ((G q : ℤ) + 1 - (G (q + 1) : ℤ)) +
        sumPrefix (G (q + 1) - G q - 1) (fun u =>
          max 0 (max 0 (groupSum q) - (prefixValue (G q + 1 + u) - prefixValue (G q))))
      have hZero : sumPrefix 16 discrepancy + max 0 (-8474019339864215686348800000000000000 + sumPrefix 16 support) = 0 := by
        change ((List.range 16).map discrepancy).sum + max 0 (-8474019339864215686348800000000000000 + ((List.range 16).map support).sum) = 0
        have hDiscrepancy : (List.range 16).map discrepancy = List.replicate 16 0 := by rfl
        have hSupport : (List.range 16).map support = [-1031589571527867203325303717888000000, -652686032186240532480000000000,
          -315108329899268505600000000000, 1616647767249715200000000000000000000,
          490568977648189440000000000000000000, 401374618075791360000000000000000000,
          474999548018688000000000000000000000, 26718724576051200000000000000000000,
          1505154817784217600000000000000000000, 501718272594739200000000000000000000,
          481239975754137600000000000000000000, 145907864989286400000000000000000000,
          1379725249635532800000000000000000000, 501718272594739200000000000000000000,
          1222938289449676800000000000000000000, 752577408892108800000000000000000000] := by rfl
        rw [hDiscrepancy, hSupport]
        rfl
      have hRaw : ∀ entry ∈ pairs, K entry.1 < 31 ∧
          S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
            ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
              (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
        intro entry hEntry
        have ht : entry.1 < 24 := by
          simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hEntry
          rcases hEntry with h | h | h | h | h <;> rw [h] <;> norm_num
        exact ⟨hIndex _ ht, hCut _ ht⟩
      have hScore := long_analytical_mixed_aligned_score_of_grouped_endpoints
        4 31 (by norm_num) P p D g K J hFirst hLast hStrict hBlocks hG hScale
        pairs (by norm_num [pairs]) Y U S (7 / 24) (101 / 112) 0 hMono hYLast m b l r hU hBox
        70000000 55 0 28 9999 28 9999 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        cuts blocks results hCutData hBlockData 16 16 G G row row (-8474019339864215686348800000000000000) (-8474019339864215686348800000000000000)
        (by rfl) (by rfl) (by rfl) (by rfl) hWData
        (by simpa only [Nat.cast_ofNat] using hRaw) hResult hRow hFixed hZero hRow hFixed hZero
      linarith only [hScore]
    · intro hBox
      let l := l6
      let r := r6
      let m (i : ℕ) : ℤ := (([471739, 471739, 471739, 471739, 471739, 471739, 67380, 0, -42857, -42857, -42857, -42857, -42857,
          -42857, -42857, -42857, -42857, -42857, -42857, -42857, -42857, -42857, -42857, 100000, 100000,
          100000, 100000, 100000, 100000, 100000, 100000] : List ℤ)[i]?).getD 0
      let b (i : ℕ) : ℤ := (([0, 0, 0, 0, 0, 0, -3686400, 0, 658283520000, 658283520000, 658283520000, 658283520000, 658283520000,
          658283520000, 658283520000, 658283520000, 658283520000, 658283520000, 658283520000,
          658283520000, 658283520000, 658283520000, 658283520000, -1536000000000, -1536000000000,
          -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000] : List ℤ)[i]?).getD 0
      have hYLast : Y (31 - 1) ≤ (7 : ℝ) / 24 := by
        have hb := (hBox 30 (by omega)).2
        have hr : (r 30 : ℝ) / 60000 = 7 / 24 := by norm_num [r, r6]
        exact hb.trans_eq hr
      let idx (q : ℕ) : ℕ := (([18, 18, 18, 18, 18, 18, 19, 0, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 2, 2, 2, 2, 2, 2, 2, 2] : List ℕ)[q]?).getD 0
      let descriptor (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (descriptors[idx q]?).getD (0, 0, 0, 17920000)
      let Enclosure := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
      let enclosure (q : ℕ) : Enclosure :=
        let (a, b, low, high) := descriptor q
        (a, b, low, high, l (if q < 15 then q else q - 1), if q < 15 then r q else if q + 1 = 31 then 17500 else r (q + 1))
      let enclosures : List Enclosure := [(471739, 0, 0, 706560, 0, 690),
          (471739, 0, 0, 706560, 0, 690),
          (471739, 0, 0, 706560, 0, 690),
          (471739, 0, 0, 706560, 0, 690),
          (471739, 0, 0, 706560, 0, 690),
          (471739, 0, 0, 706560, 0, 690),
          (67380, -3686400, 0, 11489280, 0, 11220),
          (0, 0, 0, 17920000, 0, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (-42857, 658283520000, 1867776, 17920000, 1824, 17500),
          (100000, -1536000000000, 0, 17920000, 1824, 17500),
          (100000, -1536000000000, 0, 17920000, 1824, 17500),
          (100000, -1536000000000, 0, 17920000, 1824, 17500),
          (100000, -1536000000000, 0, 17920000, 1824, 17500),
          (100000, -1536000000000, 0, 17920000, 1824, 17500),
          (100000, -1536000000000, 0, 17920000, 1824, 17500),
          (100000, -1536000000000, 0, 17920000, 1824, 17500),
          (100000, -1536000000000, 0, 17920000, 1824, 17500)]
      let enclosureResult (u : Enclosure) : ℤ × ℤ × ℤ :=
        let (a, b, low, high, lq, rq) := u
        (a, b, max 0 (low - 1024 * lq) + max 0 (1024 * rq - high))
      have hEnclosures : (List.range 31).map enclosure = enclosures := by rfl
      have hAssignment : (List.range 31).map (fun q => enclosureResult (enclosure q)) =
          (List.range 31).map (fun q => (m q, b q, (0 : ℤ))) := by
        change (List.range 31).map (enclosureResult ∘ enclosure) = _
        rw [← List.map_map, hEnclosures]
        rfl
      have hU : ∀ q < 31, (m q : ℝ) / 100000 * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
        long_averaged_defect_of_signed_profile_lookup d 31 15 (by norm_num) P hSingleton
          (7 / 24) 17500 (by norm_num) (by norm_num) Y U hLift l r m b descriptors idx 0 17920000 hBox hScalar hAssignment
      let pairs : List (ℕ × ℕ) := [(0, 22694980), (6, 2956420), (8, 3013500), (14, 2875236), (18, 941435)]
      let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 22694980), (6, 7, 2956420), (8, 9, 3013500), (14, 15, 2875236), (21, 28, 941435)]
      let Block := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
      let blocks : List Block := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5), (4, 5, 5, 6, 5, 7),
          (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13), (8, 9, 9, 10, 13, 15), (9, 10,
          10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22), (12, 13, 13, 14, 22, 25),
          (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35), (16, 9, 18, 20, 35,
          40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57), (20, 13, 26,
          28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100), (24,
          5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192), (27, 2, 64, 96, 192,
          304), (28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
      let results : List (ℤ × ℤ × ℤ) := [(7660520, 234610320, -22694980), (3382984920, -234610320, -22694980), (1725964800, 938441280,
          -22694980), (25276630400, -4692206400, -22694980), (16914924600, -1173051600, -22694980),
          (33760904520, -4457596080, -22694980), (6701008160, -661426080, -43389920), (139175712480,
          -36937130080, -43389920), (83723955000, -33443600000, -70511420), (111662621000, -44544880000,
          -70511420), (41595052800, -34463751680, -70511420), (199441576320, -77462018560, -70511420),
          (98001704360, -65673023360, -70511420), (143835843480, -55418881280, -70511420), (-56121434880,
          -79771928320, -113639960), (278135450880, -103901975296, -113639960), (196469162400,
          -68911824800, -113639960), (258795661600, -89230775200, -113639960), (125754609120,
          -90924077216, -113639960), (449186656800, -144989199712, -113639960), (254690830240,
          -151351330592, -113639960), (288960288960, -243534285680, -140000140), (13440013440,
          -76399333120, -140000140), (291200291200, -42176288000, -140000140), (268800268800,
          -60251840000, -140000140), (456960456960, -94474885120, -140000140), (358400358400, 0,
          -140000140), (376320376320, 0, -140000140), (591360591360, 0, -140000140), (573440573440, 0,
          -140000140), (1361921361920, 0, -140000140)]
      let mix (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun entry => entry.2.2 * f entry.1 entry.2.1)).sum
      let cols (u : Block) : ℤ × ℤ × ℤ :=
        let (q, p, left, right, g, gNext) := u
        let N : ℤ := ((p * right : ℕ) : ℤ)
        (mix (fun k ell => (4 : ℤ) * (ell : ℤ) * N + 6 * (ell : ℤ) *
          (((p : ℤ) + 1) ^ 2 * (g : ℤ) - (p : ℤ) ^ 2 * (gNext : ℤ) - N * (if k ≤ q then 1 else 0))),
         mix (fun _ ell => 2 * ((p : ℤ) ^ 2 * (gNext : ℤ) * ((min ell (2 * ell - right) : ℕ) : ℤ) -
           ((p : ℤ) + 1) ^ 2 * (g : ℤ) * ((min ell (2 * ell - left) : ℕ) : ℤ))),
         mix (fun k ell => -(ell : ℤ) * (if k ≤ q then 1 else 0)))
      have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
      have hBlockData : (List.range 31).map (fun q => (q, p q, P q, P (q + 1), g q, g (q + 1))) = blocks := by rfl
      have hResult : blocks.map cols = results := by rfl
      have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = 140000140 := by norm_num [cuts]
      let rowAt (q : ℕ) : ℤ × ℤ × ℤ := (results[q]?).getD (0, 0, 0)
      let signed (q : ℕ) : ℤ :=
        10000000 * (3696 * (rowAt q).1 + 9999 * (rowAt q).2.1) * (J q : ℤ) ^ 2 +
          25572298752000 * (J q : ℤ) * (rowAt q).2.2 * m q - (if q = 31 - 1 then 5897749490093260800 * 0 else 0)
      let Cfix : ℤ := 140000140 * (23998004110080000000000000 * ((4 : ℤ) + 21) * 28 - 1769324847027978240000000000 * 55) +
        3686093431308288000000 * 0 * 28 + 24972948000 * ((List.range 31).map (fun q => (rowAt q).2.2 * (J q : ℤ) * b q)).sum
      let EndpointInput := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
      let input (q : ℕ) : EndpointInput := ((rowAt q).1, (rowAt q).2.1, (rowAt q).2.2, J q, m q, b q)
      let inputs : List EndpointInput := [(7660520, 234610320, -22694980, 11531520, 471739, 0), (3382984920, -234610320, -22694980, 3843840,
          471739, 0), (1725964800, 938441280, -22694980, 1921920, 471739, 0), (25276630400, -4692206400,
          -22694980, 1153152, 471739, 0), (16914924600, -1173051600, -22694980, 768768, 471739, 0),
          (33760904520, -4457596080, -22694980, 549120, 471739, 0), (6701008160, -661426080, -43389920,
          411840, 67380, -3686400), (139175712480, -36937130080, -43389920, 320320, 0, 0), (83723955000,
          -33443600000, -70511420, 256256, -42857, 658283520000), (111662621000, -44544880000, -70511420,
          209664, -42857, 658283520000), (41595052800, -34463751680, -70511420, 174720, -42857,
          658283520000), (199441576320, -77462018560, -70511420, 147840, -42857, 658283520000),
          (98001704360, -65673023360, -70511420, 126720, -42857, 658283520000), (143835843480,
          -55418881280, -70511420, 109824, -42857, 658283520000), (-56121434880, -79771928320, -113639960,
          96096, -42857, 658283520000), (278135450880, -103901975296, -113639960, 160160, -42857,
          658283520000), (196469162400, -68911824800, -113639960, 128128, -42857, 658283520000),
          (258795661600, -89230775200, -113639960, 104832, -42857, 658283520000), (125754609120,
          -90924077216, -113639960, 87360, -42857, 658283520000), (449186656800, -144989199712,
          -113639960, 73920, -42857, 658283520000), (254690830240, -151351330592, -113639960, 63360,
          -42857, 658283520000), (288960288960, -243534285680, -140000140, 54912, -42857, 658283520000),
          (13440013440, -76399333120, -140000140, 48048, -42857, 658283520000), (291200291200,
          -42176288000, -140000140, 144144, 100000, -1536000000000), (268800268800, -60251840000,
          -140000140, 96096, 100000, -1536000000000), (456960456960, -94474885120, -140000140, 68640,
          100000, -1536000000000), (358400358400, 0, -140000140, 51480, 100000, -1536000000000),
          (376320376320, 0, -140000140, 120120, 100000, -1536000000000), (591360591360, 0, -140000140,
          60060, 100000, -1536000000000), (573440573440, 0, -140000140, 90090, 100000, -1536000000000),
          (1361921361920, 0, -140000140, 45045, 100000, -1536000000000)]
      let coeff (a : EndpointInput) : ℤ :=
        let (v, t, q, j, m, _b) := a
        10000000 * (3696 * v + 9999 * t) * j ^ 2 + 25572298752000 * j * q * m
      let fixedPart (a : EndpointInput) : ℤ :=
        let (_v, _t, q, j, _m, b) := a
        q * j * b
      let row : List ℤ := [-5923371279794722622668800000, 448436979437116820939499110400000, 56053882008229628277109555200000,
          302695701541463828474489733120000, 89687395887423364187899822080000,
          91517871790662204165665587200000, -345603405931947491328000000,
          148837716843050983587840000000000, 3412987000686871717903073280000,
          1827990188813431146880696320000, -44764483431908765584746086400000,
          3248803198018286267085619200000, -37490142255991743456372326400000,
          5771144957946655985494917120000, -80843900480569868166506741760000,
          17143990783346214945187430400000, 22048306202943057205993144320000,
          20121526513509524852787118080000, -23032434623736129972181401600000,
          20705455682418923153444044800000, -15072765739418849959319961600000,
          -32797271989585289097227796480000, -9116909572398482631178321920000,
          84394876898778018693120000000000, 1705644950078248058880000000000,
          10491994536485903400960000000000, 16675201245388730204160000000000,
          157683043355517992632320000000000, 57339288492915633684480000000000,
          139764515701481857105920000000000, 86008932739373450526720000000000]
      have hInputs : (List.range 31).map input = inputs := by rfl
      have hLiteralRow : inputs.map coeff = row := by rfl
      have hRow : (List.range 31).map signed = row := by
        calc
          _ = (List.range 31).map (coeff ∘ input) := by
            apply List.map_congr_left
            intro q _
            simp only [signed, coeff, input, Function.comp_apply, mul_zero, ite_self, sub_zero]
          _ = inputs.map coeff := by rw [← List.map_map, hInputs]
          _ = row := hLiteralRow
      have hFixedMap : (List.range 31).map (fun q => (rowAt q).2.2 * (J q : ℤ) * b q) = inputs.map fixedPart := by
        change (List.range 31).map (fixedPart ∘ input) = _
        rw [← List.map_map, hInputs]
      have hFixed : Cfix = -10402227628742621852028819210240000000 := by
        dsimp only [Cfix]
        rw [hFixedMap]
        rfl
      let G (q : ℕ) : ℕ := (([0, 1, 2, 3, 4, 5, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ)[q]?).getD 0
      let sumPrefix (p : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range p).map f).sum
      let prefixValue (q : ℕ) : ℤ := sumPrefix q (fun i => (row[i]?).getD 0)
      let groupSum (q : ℕ) : ℤ := prefixValue (G (q + 1)) - prefixValue (G q)
      let support (q : ℕ) : ℤ := max 0 (groupSum q) * r (G q) + min 0 (groupSum q) * l (G (q + 1) - 1)
      let discrepancy (q : ℕ) : ℤ := max 0 ((G q : ℤ) + 1 - (G (q + 1) : ℤ)) +
        sumPrefix (G (q + 1) - G q - 1) (fun u =>
          max 0 (max 0 (groupSum q) - (prefixValue (G q + 1 + u) - prefixValue (G q))))
      have hZero : sumPrefix 15 discrepancy + max 0 (-10402227628742621852028819210240000000 + sumPrefix 15 support) = 0 := by
        change ((List.range 15).map discrepancy).sum + max 0 (-10402227628742621852028819210240000000 + ((List.range 15).map support).sum) = 0
        have hDiscrepancy : (List.range 15).map discrepancy = List.replicate 15 0 := by rfl
        have hSupport : (List.range 15).map support = [0, 309421515811610606448254386176000000, 38677178585678443511205593088000000,
          208860034063610041647397915852800000, 61884303162322121289650877235200000,
          63147093069206827830540238848000000, 232349684349913959628800000000,
          1476910345728615327129600000000000000, 29848786626369341030400000000000000,
          183609904388503309516800000000000000, 291816021794302778572800000000000000,
          2759453258721564871065600000000000000, 1003437548626023589478400000000000000,
          2445879024775932499353600000000000000, 1505156322939035384217600000000000000] := by rfl
        rw [hDiscrepancy, hSupport]
        rfl
      have hRaw : ∀ entry ∈ pairs, K entry.1 < 31 ∧
          S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
            ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
              (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
        intro entry hEntry
        have ht : entry.1 < 24 := by
          simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hEntry
          rcases hEntry with h | h | h | h | h <;> rw [h] <;> norm_num
        exact ⟨hIndex _ ht, hCut _ ht⟩
      have hScore := long_analytical_mixed_aligned_score_of_grouped_endpoints
        4 31 (by norm_num) P p D g K J hFirst hLast hStrict hBlocks hG hScale
        pairs (by norm_num [pairs]) Y U S (7 / 24) (101 / 112) 0 hMono hYLast m b l r hU hBox
        140000140 55 0 28 9999 28 9999 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        cuts blocks results hCutData hBlockData 15 15 G G row row (-10402227628742621852028819210240000000) (-10402227628742621852028819210240000000)
        (by rfl) (by rfl) (by rfl) (by rfl) hWData
        (by simpa only [Nat.cast_ofNat] using hRaw) hResult hRow hFixed hZero hRow hFixed hZero
      linarith only [hScore]
theorem long_analytic_table_a_region_zero_seventh_trial_score_bound (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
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
          (fun q => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[q]?).getD 0)
          (fun q => (([0,0,0,0,0,0,0,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046] : List ℤ)[q]?).getD 0)
          (fun q => (([420,1470,2448,3750,4620,4878,5442,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0) := by
      let P (q : ℕ) := (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[q]?).getD 0
      let p (q : ℕ) := (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[q]?).getD 0
      let k (q : ℕ) := (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[q]?).getD 0
      let J (q : ℕ) := (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[q]?).getD 0
      let g (q : ℕ) := (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[q]?).getD 0
      let D (q : ℕ) : ℕ := 2 ^ k q
      let l (q : ℕ) : ℤ := (([0,0,0,0,0,0,0,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046,8046] : List ℤ)[q]?).getD 0
      let r (q : ℕ) : ℤ := (([420,1470,2448,3750,4620,4878,5442,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0
      intro hData hY hLift hRaw hBox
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
      let profile0 : Profile := (539511,-890880,[0,360000,430080],[0,7],[6,2])
      let profile1 : Profile := (363777,-2242560,[0,1440000,1505280],[0,5],[4,1])
      let profile2 : Profile := (300001,-2506752,[0,2506752],[0],[3])
      let profile3 : Profile := (200000,0,[0,3840000],[0],[2])
      let profile4 : Profile := (215518,-59589795840,[0,3840000,4730880],[0,4],[2,1])
      let profile5 : Profile := (200000,0,[0,4995072],[0],[2])
      let profile6 : Profile := (175634,-233472,[0,5572608],[0],[2])
      let profile7 : Profile := (-131407,2018407139328,[8239104,9600000,15360000,17280000],[3,0,0],[2,1,0])
      let profile8 : Profile := (100000,-1536000000000,[8239104,15360000,17280000],[0,2],[0,1])
      let profile9 : Profile := (0,0,[8239104,17280000],[0],[0])
      let profiles : List Profile := [profile0, profile1, profile2, profile3, profile4, profile5, profile6, profile7, profile8, profile9]
      let ds : List (ℤ × ℤ × ℤ × ℤ) := [(539511,-890880,0,430080),(363777,-2242560,0,1505280),(300001,-2506752,0,2506752),(200000,0,0,3840000),(215518,-59589795840,0,4730880),(200000,0,0,4995072),(175634,-233472,0,5572608),(-131407,2018407139328,8239104,17280000),(100000,-1536000000000,8239104,17280000),(0,0,8239104,17280000)]
      have hTest0 : error profile0 = 0 := by
        change piece profile0 0 + (piece profile0 1 + (0)) = 0
        norm_num [piece, profile0, residual, xAt, nAt, abs, max_def, min_def]
      have hTest1 : error profile1 = 0 := by
        change piece profile1 0 + (piece profile1 1 + (0)) = 0
        norm_num [piece, profile1, residual, xAt, nAt, abs, max_def, min_def]
      have hTest2 : error profile2 = 0 := by
        change piece profile2 0 + (0) = 0
        norm_num [piece, profile2, residual, xAt, nAt, abs, max_def, min_def]
      have hTest3 : error profile3 = 0 := by
        change piece profile3 0 + (0) = 0
        norm_num [piece, profile3, residual, xAt, nAt, abs, max_def, min_def]
      have hTest4 : error profile4 = 0 := by
        change piece profile4 0 + (piece profile4 1 + (0)) = 0
        norm_num [piece, profile4, residual, xAt, nAt, abs, max_def, min_def]
      have hTest5 : error profile5 = 0 := by
        change piece profile5 0 + (0) = 0
        norm_num [piece, profile5, residual, xAt, nAt, abs, max_def, min_def]
      have hTest6 : error profile6 = 0 := by
        change piece profile6 0 + (0) = 0
        norm_num [piece, profile6, residual, xAt, nAt, abs, max_def, min_def]
      have hTest7 : error profile7 = 0 := by
        change piece profile7 0 + (piece profile7 1 + (piece profile7 2 + (0))) = 0
        norm_num [piece, profile7, residual, xAt, nAt, abs, max_def, min_def]
      have hTest8 : error profile8 = 0 := by
        change piece profile8 0 + (piece profile8 1 + (0)) = 0
        norm_num [piece, profile8, residual, xAt, nAt, abs, max_def, min_def]
      have hTest9 : error profile9 = 0 := by
        change piece profile9 0 + (0) = 0
        norm_num [piece, profile9, residual, xAt, nAt, abs, max_def, min_def]
      have hErrors : profiles.map error = List.replicate profiles.length 0 := by
        simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8, hTest9] <;> rfl
      have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
      have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals
        profiles ds hErrors hDescriptors
      let idx (q : ℕ) : ℕ := (([0,1,2,3,4,5,6,7,7,7,7,7,8,8,8,8,8,8,8,9] : List ℕ)[q]?).getD 0
      let m (q : ℕ) : ℤ := (([539511,363777,300001,200000,215518,200000,175634,-131407,-131407,-131407,-131407,-131407,100000,100000,100000,100000,100000,100000,100000,0] : List ℤ)[q]?).getD 0
      let b (q : ℕ) : ℤ := (([-890880,-2242560,-2506752,0,-59589795840,0,-233472,2018407139328,2018407139328,2018407139328,2018407139328,2018407139328,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,0] : List ℤ)[q]?).getD 0
      let chosen (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (ds[idx q]?).getD (0, 0, 8239104, 17280000)
      let check (q : ℕ) : ℤ × ℤ × ℤ :=
        ((chosen q).1, (chosen q).2.1,
          max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
            max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 16875 else r (q + 1)) - (chosen q).2.2.2))
      let assigned (q : ℕ) : ℤ × ℤ × ℤ := (m q, b q, 0)
      have hAssign0 : ([0, 1, 2, 3, 4] : List ℕ).map check = [0, 1, 2, 3, 4].map assigned := by
        norm_num [check, assigned, chosen, ds, idx, l, r, m, b, max_def, List.cons.injEq, Prod.mk.injEq]
      have hAssign1 : ([5, 6, 7, 8, 9] : List ℕ).map check = [5, 6, 7, 8, 9].map assigned := by
        norm_num [check, assigned, chosen, ds, idx, l, r, m, b, max_def, List.cons.injEq, Prod.mk.injEq]
      have hAssign2 : ([10, 11, 12, 13, 14] : List ℕ).map check = [10, 11, 12, 13, 14].map assigned := by
        norm_num [check, assigned, chosen, ds, idx, l, r, m, b, max_def, List.cons.injEq, Prod.mk.injEq]
      have hAssign3 : ([15, 16, 17, 18, 19] : List ℕ).map check = [15, 16, 17, 18, 19].map assigned := by
        norm_num [check, assigned, chosen, ds, idx, l, r, m, b, max_def, List.cons.injEq, Prod.mk.injEq]
      have hCheck : (List.range 20).map check = (List.range 20).map assigned := by
        have hRange : List.range 20 = [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] := by rfl
        simp only [hRange, List.map_append, hAssign0, hAssign1, hAssign2, hAssign3]
      have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
        long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 16875
          (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b
          ds idx 8239104 17280000 hBox hScalar hCheck
      let pairs : List (ℕ × ℕ) := [(0,1430392803840),(1,563378175360),(3,335558583360),(7,954015622560)]
      let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1430392803840),(1,2,563378175360),(3,4,335558583360),(7,8,954015622560)]
      let W : ℤ := 11531508468480
      let kappa : ℤ := 15390427852800000000
      have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
      have hCutData : pairs.map (fun entry => (entry.1, P entry.1, (entry.2 : ℤ))) = cuts := by rfl
      have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by
        norm_num [cuts, W]
      let A (l j : ℕ) : ℝ := ((4 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
      let Hq (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
      let cutScore (t : ℕ) : ℝ := ((4 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 20, ((A (P t) (P q) - A (P t) (P (q + 1))) * Y q -
          (if t ≤ q then (1 : ℝ) else 0) * Hq q * U q)
      have hSelected (t j : ℕ) (ht : t < 20) (hj : j ≤ 20) (he : P j = 2 * P t) :
          t < 20 ∧ S ≤ cutScore t := ⟨ht, hRaw t ht ⟨j, hj, he⟩⟩
      have hCuts : ∀ entry ∈ pairs, entry.1 < 20 ∧ S ≤ cutScore entry.1 := by
        intro entry hEntry
        have he : entry = (0,1430392803840) ∨ entry = (1,563378175360) ∨ entry = (3,335558583360) ∨ entry = (7,954015622560) := by
          simpa [pairs] using hEntry
        rcases he with rfl | rfl | rfl | rfl
        · exact hSelected 0 1 (by norm_num) (by norm_num) rfl
        · exact hSelected 1 3 (by norm_num) (by norm_num) rfl
        · exact hSelected 3 7 (by norm_num) (by norm_num) rfl
        · exact hSelected 7 12 (by norm_num) (by norm_num) rfl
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
      let blocks0 : List Block := [(0,1,1,2,0,1),(1,2,2,3,1,2),(2,3,3,4,2,4),(3,4,4,5,4,5)]
      let results0 : List (ℤ × ℤ × ℤ) := [(5898303290880,20202231329280,-1430392803840),(253887884490240,-29216282135040,-2557149154560),(92641464115200,35738671288320,-2557149154560),(1838375675136000,-412663745894400,-3899383488000)]
      have hResults0 : blocks0.map rowTriple = results0 := by
        norm_num [blocks0, results0, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks1 : List Block := [(4,5,5,6,5,7),(5,6,6,7,7,9),(6,7,7,8,9,12),(7,8,8,9,12,13)]
      let results1 : List (ℤ × ℤ × ℤ) := [(1027837242432000,-203833511481600,-3899383488000),(2269240749135360,-532965163610880,-3899383488000),(442596435240960,-203392488499200,-3899383488000),(8025929894062080,-3724476990474240,-11531508468480)]
      have hResults1 : blocks1.map rowTriple = results1 := by
        norm_num [blocks1, results1, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks2 : List Block := [(8,9,9,10,13,15),(9,5,10,12,15,20),(10,6,12,14,20,25),(11,7,14,16,25,32)]
      let results2 : List (ℤ × ℤ × ℤ) := [(3805397794598400,-3453536553667200,-11531508468480),(1383781016217600,-2365958743948800,-11531508468480),(3597830642165760,-4045026239654400,-11531508468480),(-369008270991360,-6105699984384000,-11531508468480)]
      have hResults2 : blocks2.map rowTriple = results2 := by
        norm_num [blocks2, results2, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks3 : List Block := [(12,8,16,18,32,35),(13,9,18,20,35,40),(14,5,20,24,40,52),(15,3,24,32,52,80)]
      let results3 : List (ℤ × ℤ × ℤ) := [(21033471446507520,0,-11531508468480),(13837810162176000,0,-11531508468480),(6918905081088000,0,-11531508468480),(5535124064870400,0,-11531508468480)]
      have hResults3 : blocks3.map rowTriple = results3 := by
        norm_num [blocks3, results3, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks4 : List Block := [(16,1,32,64,80,192),(17,1,64,128,192,448),(18,1,128,256,448,1024),(19,1,256,512,1024,2304)]
      let results4 : List (ℤ × ℤ × ℤ) := [(7380165419827200,0,-11531508468480),(19188430091550720,0,-11531508468480),(47233058686894080,0,-11531508468480),(112178514381373440,0,-11531508468480)]
      have hResults4 : blocks4.map rowTriple = results4 := by
        norm_num [blocks4, results4, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks : List Block := blocks0 ++ blocks1 ++ blocks2 ++ blocks3 ++ blocks4
      let results : List (ℤ × ℤ × ℤ) := results0 ++ results1 ++ results2 ++ results3 ++ results4
      have hBlockData : (List.range 20).map (fun q => (q, p q, P q, P (q + 1), g q, g (q + 1))) = blocks := by rfl
      have hResults : blocks.map rowTriple = results := by
        simp only [blocks, results, List.map_append, hResults0, hResults1, hResults2, hResults3, hResults4]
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
      let G0 (j : ℕ) : ℕ := (([0,3,7,20] : List ℕ)[j]?).getD 0
      let row0 : List ℤ := [33567476995780117854053990400000,15297861995307128506841362228838400000,-15297864214133907031849152439910400000,26791616411768694064281550848000000000,-2974614665388286688196217012224000000,2459243213910167364462182400000000000,-6988285237875562071301092802560000000,14600529348541981950046990919270400000,2402037371497830761777041055416320000,-3388796571639954331372136976875520000,-1876795743413203565623783509196800000,-11736775223627147272878793791897600000,15218275443746428430749532160000000000,4617959444998916213468823552000000000,3778330454999113265565401088000000000,4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-82356199117459355555533946880000000000]
      have hFixed0 : Cfix 24 = -75061160846866260637107149508024729600000 := by rfl
      have hRow0 : (List.range 20).map (dRow 7392) = row0 := by
        change [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4]
          ++ [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9]
          ++ [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14]
          ++ [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = row0
        have hChunk0 : [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4] = [33567476995780117854053990400000,15297861995307128506841362228838400000,-15297864214133907031849152439910400000,26791616411768694064281550848000000000,-2974614665388286688196217012224000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9] = [2459243213910167364462182400000000000,-6988285237875562071301092802560000000,14600529348541981950046990919270400000,2402037371497830761777041055416320000,-3388796571639954331372136976875520000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14] = [-1876795743413203565623783509196800000,-11736775223627147272878793791897600000,15218275443746428430749532160000000000,4617959444998916213468823552000000000,3778330454999113265565401088000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = [4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-82356199117459355555533946880000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero0 : ((List.range 3).map (discrepancy row0 G0)).sum +
          max 0 (-75061160846866260637107149508024729600000 + ((List.range 3).map (support row0 G0)).sum) = 0 := by
        have hDiscrepancy : (List.range 3).map (discrepancy row0 G0) =
            List.replicate 3 0 := by rfl
        have hSupport : (List.range 3).map (support row0 G0) =
            [13166433091247146226814025728000000,72329848959056297509674087874560000000000,-1635750118796774158052504056627200000] := by rfl
        rw [hDiscrepancy, hSupport] <;> rfl
      let G1 (j : ℕ) : ℕ := (([0,3,7,11,12,20] : List ℕ)[j]?).getD 0
      let row1 : List ℤ := [36105397058691304362770495333990400000,9496167952736320258540367668838400000,-13523640894543840196562235319910400000,19416503087742413625102434304000000000,-4593684010040845908036733108224000000,299348331807825004823838720000000000,-7451936268076148114745521602560000000,9464438750096057071200465479270400000,-645937704956964002390896992583680000,-8087056496119997089398958608875520000,-5975014571547539743626113109196800000,-15216394983363847801371337791897600000,15218275443746428430749532160000000000,4617959444998916213468823552000000000,3778330454999113265565401088000000000,4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-82356199117459355555533946880000000000]
      have hFixed1 : Cfix 27 = 115885493264474739358715749691975270400000 := by rfl
      have hRow1 : (List.range 20).map (dRow 8736) = row1 := by
        change [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4]
          ++ [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9]
          ++ [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14]
          ++ [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = row1
        have hChunk0 : [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4] = [36105397058691304362770495333990400000,9496167952736320258540367668838400000,-13523640894543840196562235319910400000,19416503087742413625102434304000000000,-4593684010040845908036733108224000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9] = [299348331807825004823838720000000000,-7451936268076148114745521602560000000,9464438750096057071200465479270400000,-645937704956964002390896992583680000,-8087056496119997089398958608875520000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14] = [-5975014571547539743626113109196800000,-15216394983363847801371337791897600000,15218275443746428430749532160000000000,4617959444998916213468823552000000000,3778330454999113265565401088000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = [4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-82356199117459355555533946880000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero1 : ((List.range 5).map (discrepancy row1 G1)).sum +
          max 0 (115885493264474739358715749691975270400000 + ((List.range 5).map (support row1 G1)).sum) = 0 := by
        have hDiscrepancy : (List.range 5).map (discrepancy row1 G1) =
            List.replicate 5 0 := by rfl
        have hSupport : (List.range 5).map (support row1 G1) =
            [13472728129091189458394423626825728000000,28763366780374667276790068674560000000000,-42189764401263858526877938999728537600000,-122431114036145519409833783873608089600000,-3238363337394456682262691840000000000] := by rfl
        rw [hDiscrepancy, hSupport] <;> rfl
      let theta : ℝ := 32 * (h - 1 / 4)
      have hTheta0 : 0 ≤ theta := by
        dsimp only [theta]
        linarith only [hh0]
      have hTheta1 : theta ≤ 1 := by
        dsimp only [theta]
        linarith only [hh1]
      have hhInterp : h = (1 - theta) * (((24 : ℤ) : ℝ) / 96) +
          theta * (((27 : ℤ) : ℝ) / 96) := by
        norm_num [theta] <;> ring
      have hcInterp : c = (1 - theta) * (((7392 : ℤ) : ℝ) / 11088) +
          theta * (((8736 : ℤ) : ℝ) / 11088) := by
        rw [hc]
        norm_num [theta] <;> ring
      have hBound := long_analytical_mixed_aligned_score_of_grouped_endpoints
        4 20 (by norm_num) P p D g id J hFirst hLast hMono hBlocks hG hScale
        pairs hPositive Y U S h c theta hY ((hData 19 (by norm_num)).2.1)
        m b l r hU hBox W 67 kappa 24 7392 27 8736 (by norm_num [kappa])
        hTheta0 hTheta1 hhInterp hcInterp cuts blocks results hCutData hBlockData
        3 5 G0 G1 row0 row1 (-75061160846866260637107149508024729600000) (115885493264474739358715749691975270400000)
        rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
      simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_analytic_table_a_region_zero_third_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_third_trial_score_bound

#print axioms Frankl.Literature.long_analytical_table_b_fifth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_fifth_trial_compressed_score

#print axioms Frankl.Literature.long_analytical_table_g_trial_3_score_bound
#check Frankl.Literature.long_analytical_table_g_trial_3_score_bound

#print axioms Frankl.Literature.long_analytical_table_g_trials_5_and_6_score_bounds
#check Frankl.Literature.long_analytical_table_g_trials_5_and_6_score_bounds

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_seventh_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_seventh_trial_score_bound
