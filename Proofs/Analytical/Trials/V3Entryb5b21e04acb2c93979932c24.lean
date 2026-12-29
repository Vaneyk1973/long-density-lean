import V3BatchLeaf0
import V3BatchLeaf1
import V3BatchLeaf2
import V3BatchLeaf3
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytic_table_a_region_zero_eighth_trial_score_bound (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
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
          (fun q => (([0,0,0,0,0,0,0,0,8076,8076,8076,8076,8076,8076,8076,8076,8076,8076,8076,8076] : List ℤ)[q]?).getD 0)
          (fun q => (([420,1470,2448,3750,4620,4878,5442,8046,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0) := by
      let P (q : ℕ) := (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[q]?).getD 0
      let p (q : ℕ) := (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[q]?).getD 0
      let k (q : ℕ) := (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[q]?).getD 0
      let J (q : ℕ) := (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[q]?).getD 0
      let g (q : ℕ) := (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[q]?).getD 0
      let D (q : ℕ) : ℕ := 2 ^ k q
      let l (q : ℕ) : ℤ := (([0,0,0,0,0,0,0,0,8076,8076,8076,8076,8076,8076,8076,8076,8076,8076,8076,8076] : List ℤ)[q]?).getD 0
      let r (q : ℕ) : ℤ := (([420,1470,2448,3750,4620,4878,5442,8046,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0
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
      let profile0 : Profile := (539510,-460800,[0,360000,430080],[0,7],[6,2])
      let profile1 : Profile := (363776,-737280,[0,1440000,1505280],[0,5],[4,1])
      let profile2 : Profile := (300001,-2506752,[0,2506752],[0],[3])
      let profile3 : Profile := (200000,0,[0,3840000],[0],[2])
      let profile4 : Profile := (200000,0,[0,4730880],[0],[2])
      let profile5 : Profile := (200000,0,[0,4995072],[0],[2])
      let profile6 : Profile := (175634,-233472,[0,5572608],[0],[2])
      let profile7 : Profile := (100000,0,[0,8239104],[0],[1])
      let profile8 : Profile := (-133276,2047116263424,[8269824,9600000,15360000,17280000],[3,0,0],[2,1,0])
      let profile9 : Profile := (100000,-1536000000000,[8269824,15360000,17280000],[0,2],[0,1])
      let profiles : List Profile := [profile0, profile1, profile2, profile3, profile4, profile5, profile6, profile7, profile8, profile9]
      let ds : List (ℤ × ℤ × ℤ × ℤ) := [(539510,-460800,0,430080),(363776,-737280,0,1505280),(300001,-2506752,0,2506752),(200000,0,0,3840000),(200000,0,0,4730880),(200000,0,0,4995072),(175634,-233472,0,5572608),(100000,0,0,8239104),(-133276,2047116263424,8269824,17280000),(100000,-1536000000000,8269824,17280000)]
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
        change piece profile4 0 + (0) = 0
        norm_num [piece, profile4, residual, xAt, nAt, abs, max_def, min_def]
      have hTest5 : error profile5 = 0 := by
        change piece profile5 0 + (0) = 0
        norm_num [piece, profile5, residual, xAt, nAt, abs, max_def, min_def]
      have hTest6 : error profile6 = 0 := by
        change piece profile6 0 + (0) = 0
        norm_num [piece, profile6, residual, xAt, nAt, abs, max_def, min_def]
      have hTest7 : error profile7 = 0 := by
        change piece profile7 0 + (0) = 0
        norm_num [piece, profile7, residual, xAt, nAt, abs, max_def, min_def]
      have hTest8 : error profile8 = 0 := by
        change piece profile8 0 + (piece profile8 1 + (piece profile8 2 + (0))) = 0
        norm_num [piece, profile8, residual, xAt, nAt, abs, max_def, min_def]
      have hTest9 : error profile9 = 0 := by
        change piece profile9 0 + (piece profile9 1 + (0)) = 0
        norm_num [piece, profile9, residual, xAt, nAt, abs, max_def, min_def]
      have hErrors : profiles.map error = List.replicate profiles.length 0 := by
        simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8, hTest9] <;> rfl
      have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
      have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals
        profiles ds hErrors hDescriptors
      let idx (q : ℕ) : ℕ := (([0,1,2,3,4,5,6,7,8,8,8,8,9,9,9,9,9,9,9,9] : List ℕ)[q]?).getD 0
      let m (q : ℕ) : ℤ := (([539510,363776,300001,200000,200000,200000,175634,100000,-133276,-133276,-133276,-133276,100000,100000,100000,100000,100000,100000,100000,100000] : List ℤ)[q]?).getD 0
      let b (q : ℕ) : ℤ := (([-460800,-737280,-2506752,0,0,0,-233472,0,2047116263424,2047116263424,2047116263424,2047116263424,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000] : List ℤ)[q]?).getD 0
      let chosen (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (ds[idx q]?).getD (0, 0, 8269824, 17280000)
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
          ds idx 8269824 17280000 hBox hScalar hCheck
      let pairs : List (ℕ × ℕ) := [(0,1524905141760),(1,525445240320),(3,431826595200),(7,596160845280),(8,273236803840)]
      let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1524905141760),(1,2,525445240320),(3,4,431826595200),(7,8,596160845280),(8,9,273236803840)]
      let W : ℤ := 11531520000000
      let kappa : ℤ := 14088749875200000000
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
        have he : entry = (0,1524905141760) ∨ entry = (1,525445240320) ∨ entry = (3,431826595200) ∨ entry = (7,596160845280) ∨ entry = (8,273236803840) := by
          simpa [pairs] using hEntry
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact hSelected 0 1 (by norm_num) (by norm_num) rfl
        · exact hSelected 1 3 (by norm_num) (by norm_num) rfl
        · exact hSelected 3 7 (by norm_num) (by norm_num) rfl
        · exact hSelected 7 12 (by norm_num) (by norm_num) rfl
        · exact hSelected 8 13 (by norm_num) (by norm_num) rfl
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
      let results0 : List (ℤ × ℤ × ℤ) := [(4764178298880,20013229716480,-1524905141760),(253216957593600,-28420353561600,-2575795622400),(91299195187200,38017299640320,-2575795622400),(1789931759616000,-427321230336000,-4303102003200)]
      have hResults0 : blocks0.map rowTriple = results0 := by
        norm_num [blocks0, results0, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks1 : List Block := [(4,5,5,6,5,7),(5,6,6,7,7,9),(6,7,7,8,9,12),(7,8,8,9,12,13)]
      let results1 : List (ℤ × ℤ × ℤ) := [(955169639424000,-236378286144000,-4303102003200),(2167506935193600,-587322338803200,-4303102003200),(306948766924800,-323982205747200,-4303102003200),(9088282613329920,-3015968685649920,-9072388765440)]
      have hResults1 : blocks1.map rowTriple = results1 := by
        norm_num [blocks1, results1, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks2 : List Block := [(8,9,9,10,13,15),(9,5,10,12,15,20),(10,6,12,14,20,25),(11,7,14,16,25,32)]
      let results2 : List (ℤ × ℤ × ℤ) := [(3805401600000000,-3240120003120000,-11531520000000),(1383782400000000,-2199824058432000,-11531520000000),(3597834240000000,-3773681809497600,-11531520000000),(-369008640000000,-5599119265259520,-11531520000000)]
      have hResults2 : blocks2.map rowTriple = results2 := by
        norm_num [blocks2, results2, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks3 : List Block := [(12,8,16,18,32,35),(13,9,18,20,35,40),(14,5,20,24,40,52),(15,3,24,32,52,80)]
      let results3 : List (ℤ × ℤ × ℤ) := [(21033492480000000,-2832919182213120,-11531520000000),(13837824000000000,0,-11531520000000),(6918912000000000,0,-11531520000000),(5535129600000000,0,-11531520000000)]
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
      let G0 (j : ℕ) : ℕ := (([0,1,3,7,8,12,20] : List ℕ)[j]?).getD 0
      let row0 : List ℤ := [-22467755105514016683379396706304000000,15134268139243648513581061767168000000,-15133879127618485862215257686016000000,20588898904280072286791270400000000000,-6381480575625577960675737600000000000,-1019952330254448025455820800000000000,-10097331744033699251323335081984000000,4159025546699283120688988160000000000,3579239109056994048045219840000000000,-1362440036570541820508897280000000000,-213433260118003394858188800000000000,-10035432688571439995903016960000000000,9846683260296849386121461760000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000,4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-76007540705012266859401052160000000000]
      have hFixed0 : Cfix 24 = 2164139775268419194407215553314816000000 := by rfl
      have hRow0 : (List.range 20).map (dRow 7392) = row0 := by
        change [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4]
          ++ [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9]
          ++ [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14]
          ++ [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = row0
        have hChunk0 : [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4] = [-22467755105514016683379396706304000000,15134268139243648513581061767168000000,-15133879127618485862215257686016000000,20588898904280072286791270400000000000,-6381480575625577960675737600000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9] = [-1019952330254448025455820800000000000,-10097331744033699251323335081984000000,4159025546699283120688988160000000000,3579239109056994048045219840000000000,-1362440036570541820508897280000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14] = [-213433260118003394858188800000000000,-10035432688571439995903016960000000000,9846683260296849386121461760000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = [4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-76007540705012266859401052160000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero0 : ((List.range 6).map (discrepancy row0 G0)).sum +
          max 0 (2164139775268419194407215553314816000000 + ((List.range 6).map (support row0 G0)).sum) = 0 := by
        have hDiscrepancy : (List.range 6).map (discrepancy row0 G0) =
            List.replicate 6 0 := by rfl
        have hSupport : (List.range 6).map (support row0 G0) =
            [0,571847088989097507731999293440000000,11588003453873801435011413442560000000000,33463519548742431989063598735360000000000,-64866972092215356634204156723200000000000,16482333691720370368806912000000000000000] := by rfl
        rw [hDiscrepancy, hSupport] <;> rfl
      let G1 (j : ℕ) : ℕ := (([0,8,10,11,12,20] : List ℕ)[j]?).getD 0
      let row1 : List ℤ := [13299825305240290713330511773696000000,9490627542402012537371039367168000000,-13246534770981953983300308566016000000,12951827485128045473342423040000000000,-8259056220844291623474954240000000000,-3400135127064009051734016000000000000,-10835877619398896649522835881984000000,-25093482408249246351360000000000,719618294056327442375639040000000000,-5730793982332230558296309760000000000,-4036739445739298684613427200000000000,-13226353644784304012950241280000000000,8870027369071351007627182080000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000,4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-76007540705012266859401052160000000000]
      have hFixed1 : Cfix 27 = 178716494712889195312584188353314816000000 := by rfl
      have hRow1 : (List.range 20).map (dRow 8736) = row1 := by
        change [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4]
          ++ [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9]
          ++ [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14]
          ++ [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = row1
        have hChunk0 : [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4] = [13299825305240290713330511773696000000,9490627542402012537371039367168000000,-13246534770981953983300308566016000000,12951827485128045473342423040000000000,-8259056220844291623474954240000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9] = [-3400135127064009051734016000000000000,-10835877619398896649522835881984000000,-25093482408249246351360000000000,719618294056327442375639040000000000,-5730793982332230558296309760000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14] = [-4036739445739298684613427200000000000,-13226353644784304012950241280000000000,8870027369071351007627182080000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = [4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-76007540705012266859401052160000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero1 : ((List.range 5).map (discrepancy row1 G1)).sum +
          max 0 (178716494712889195312584188353314816000000 + ((List.range 5).map (support row1 G1)).sum) = 0 := by
        have hDiscrepancy : (List.range 5).map (discrepancy row1 G1) =
            List.replicate 5 0 := by rfl
        have hSupport : (List.range 5).map (support row1 G1) =
            [273630419491450041513415802880000000,-40470254858516193564175336734720000000000,-32600707763790576176938038067200000000000,-106816032035278039208586148577280000000000,1265527290085231715942400000000000000] := by rfl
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
        6 5 G0 G1 row0 row1 (2164139775268419194407215553314816000000) (178716494712889195312584188353314816000000)
        rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
      simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_analytic_table_a_region_zero_eighth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_eighth_trial_score_bound
