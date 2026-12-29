import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytic_table_a_region_zero_fourth_trial_score_bound (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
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
          (fun q => (([0,0,0,0,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620] : List ℤ)[q]?).getD 0)
          (fun q => (([420,1470,2448,3750,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0) := by
      let P (q : ℕ) := (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[q]?).getD 0
      let p (q : ℕ) := (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[q]?).getD 0
      let k (q : ℕ) := (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[q]?).getD 0
      let J (q : ℕ) := (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[q]?).getD 0
      let g (q : ℕ) := (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[q]?).getD 0
      let D (q : ℕ) : ℕ := 2 ^ k q
      let l (q : ℕ) : ℤ := (([0,0,0,0,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620,4620] : List ℤ)[q]?).getD 0
      let r (q : ℕ) : ℤ := (([420,1470,2448,3750,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0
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
      let profile0 : Profile := (539508,0,[0,360000,430080],[0,7],[6,2])
      let profile1 : Profile := (363775,0,[0,1440000,1505280],[0,5],[4,1])
      let profile2 : Profile := (299999,0,[0,2506752],[0],[3])
      let profile3 : Profile := (199999,0,[0,3840000],[0],[2])
      let profile4 : Profile := (-90318,1387283619840,[4730880,5120000,15360000,17280000],[4,0,0],[1,2,0])
      let profile5 : Profile := (100000,-1536000000000,[4730880,15360000,17280000],[0,2],[0,1])
      let profiles : List Profile := [profile0, profile1, profile2, profile3, profile4, profile5]
      let ds : List (ℤ × ℤ × ℤ × ℤ) := [(539508,0,0,430080),(363775,0,0,1505280),(299999,0,0,2506752),(199999,0,0,3840000),(-90318,1387283619840,4730880,17280000),(100000,-1536000000000,4730880,17280000)]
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
        change piece profile4 0 + (piece profile4 1 + (piece profile4 2 + (0))) = 0
        norm_num [piece, profile4, residual, xAt, nAt, abs, max_def, min_def]
      have hTest5 : error profile5 = 0 := by
        change piece profile5 0 + (piece profile5 1 + (0)) = 0
        norm_num [piece, profile5, residual, xAt, nAt, abs, max_def, min_def]
      have hErrors : profiles.map error = List.replicate profiles.length 0 := by
        simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5] <;> rfl
      have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
      have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals
        profiles ds hErrors hDescriptors
      let idx (q : ℕ) : ℕ := (([0,1,2,3,4,4,4,4,4,4,4,4,5,5,5,5,5,5,5,5] : List ℕ)[q]?).getD 0
      let m (q : ℕ) : ℤ := (([539508,363775,299999,199999,-90318,-90318,-90318,-90318,-90318,-90318,-90318,-90318,100000,100000,100000,100000,100000,100000,100000,100000] : List ℤ)[q]?).getD 0
      let b (q : ℕ) : ℤ := (([0,0,0,0,1387283619840,1387283619840,1387283619840,1387283619840,1387283619840,1387283619840,1387283619840,1387283619840,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000] : List ℤ)[q]?).getD 0
      let chosen (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (ds[idx q]?).getD (0, 0, 4730880, 17280000)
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
          ds idx 4730880 17280000 hBox hScalar hCheck
      let pairs : List (ℕ × ℕ) := [(0,1517651815680),(1,528362714880),(4,908383956480),(6,65795558400),(7,494333199360)]
      let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1517651815680),(1,2,528362714880),(4,5,908383956480),(6,7,65795558400),(7,8,494333199360)]
      let W : ℤ := 11531531531520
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
        have he : entry = (0,1517651815680) ∨ entry = (1,528362714880) ∨ entry = (4,908383956480) ∨ entry = (6,65795558400) ∨ entry = (7,494333199360) := by
          simpa [pairs] using hEntry
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact hSelected 0 1 (by norm_num) (by norm_num) rfl
        · exact hSelected 1 3 (by norm_num) (by norm_num) rfl
        · exact hSelected 4 9 (by norm_num) (by norm_num) rfl
        · exact hSelected 6 11 (by norm_num) (by norm_num) rfl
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
      let results0 : List (ℤ × ℤ × ℤ) := [(4851241274880,20027759431680,-1517651815680),(253268365109760,-28481562869760,-2574377245440),(91401595084800,37842020536320,-2574377245440),(1997381036851200,-358286171443200,-2574377245440)]
      have hResults0 : blocks0.map rowTriple = results0 := by
        norm_num [blocks0, results0, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks1 : List Block := [(4,5,5,6,5,7),(5,6,6,7,7,9),(6,7,7,8,9,12),(7,8,8,9,12,13)]
      let results1 : List (ℤ × ℤ × ℤ) := [(448796264716800,-407505927628800,-7116297027840),(1458585040872960,-894486076323840,-7116297027840),(-793034161920000,-974265836544000,-7576865936640),(8025945945937920,-4170143076802560,-11531531531520)]
      have hResults1 : blocks1.map rowTriple = results1 := by
        norm_num [blocks1, results1, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks2 : List Block := [(8,9,9,10,13,15),(9,5,10,12,15,20),(10,6,12,14,20,25),(11,7,14,16,25,32)]
      let results2 : List (ℤ × ℤ × ℤ) := [(3805405405401600,-4367093900083200,-11531531531520),(1383783783782400,-1378592029900800,-11531531531520),(3597837837834240,-2353891354214400,-11531531531520),(-369009009008640,-3163732475904000,-11531531531520)]
      have hResults2 : blocks2.map rowTriple = results2 := by
        norm_num [blocks2, results2, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks3 : List Block := [(12,8,16,18,32,35),(13,9,18,20,35,40),(14,5,20,24,40,52),(15,3,24,32,52,80)]
      let results3 : List (ℤ × ℤ × ℤ) := [(21033513513492480,0,-11531531531520),(13837837837824000,0,-11531531531520),(6918918918912000,0,-11531531531520),(5535135135129600,0,-11531531531520)]
      have hResults3 : blocks3.map rowTriple = results3 := by
        norm_num [blocks3, results3, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks4 : List Block := [(16,1,32,64,80,192),(17,1,64,128,192,448),(18,1,128,256,448,1024),(19,1,256,512,1024,2304)]
      let results4 : List (ℤ × ℤ × ℤ) := [(7380180180172800,0,-11531531531520),(19188468468449280,0,-11531531531520),(47233153153105920,0,-11531531531520),(112178738738626560,0,-11531531531520)]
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
      let G0 (j : ℕ) : ℕ := (([0,1,3,4,7,9,12,20] : List ℕ)[j]?).getD 0
      let row0 : List ℤ := [-20742176609776854144943094602137600000,15146460729985981761944310251520000000,-15146591991017498167405162423910400000,47766117343041600711905941137653760000,4636093153451902734468873789112320000,5343329042571366229735950306508800000,-9979382314804033535064802748006400000,7339233113158650515343194613350400000,-5137399149863384905793209557319680000,2737585033924348197550323904020480000,4220054263668542377868397851443200000,-5010419060359121920307230251417600000,15218305880327752504930467840000000000,4617968680927042139427176448000000000,3778338011667579932258598912000000000,4722922514584474915323248640000000000,24795343201568493305447055360000000000,17710959429691780932462182400000000000,11512123629299657606100418560000000000,-82355588532743601647140208640000000000]
      have hFixed0 : Cfix 24 = -250575693150487694883053332324574822400000 := by rfl
      have hRow0 : (List.range 20).map (dRow 7392) = row0 := by
        change [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4]
          ++ [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9]
          ++ [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14]
          ++ [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = row0
        have hChunk0 : [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4] = [-20742176609776854144943094602137600000,15146460729985981761944310251520000000,-15146591991017498167405162423910400000,47766117343041600711905941137653760000,4636093153451902734468873789112320000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9] = [5343329042571366229735950306508800000,-9979382314804033535064802748006400000,7339233113158650515343194613350400000,-5137399149863384905793209557319680000,2737585033924348197550323904020480000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14] = [4220054263668542377868397851443200000,-5010419060359121920307230251417600000,15218305880327752504930467840000000000,4617968680927042139427176448000000000,3778338011667579932258598912000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = [4722922514584474915323248640000000000,24795343201568493305447055360000000000,17710959429691780932462182400000000000,11512123629299657606100418560000000000,-82355588532743601647140208640000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero0 : ((List.range 7).map (discrepancy row0 G0)).sum +
          max 0 (-250575693150487694883053332324574822400000 + ((List.range 7).map (support row0 G0)).sum) = 0 := by
        have hDiscrepancy : (List.range 7).map (discrepancy row0 G0) =
            List.replicate 7 0 := by rfl
        have hSupport : (List.range 7).map (support row0 G0) =
            [0,0,179122940036406002669647279266201600000000,672995574597866737860240998400000000,37155948130607607161155997820518400000000,32859341503319846055006419130777600000000,6291258578657248650854400000000000000] := by rfl
        rw [hDiscrepancy, hSupport] <;> rfl
      let G1 (j : ℕ) : ℕ := (([0,3,4,7,9,12,20] : List ℕ)[j]?).getD 0
      let row1 : List ℤ := [15051371261708362433846609077862400000,9490665346410689177402757611520000000,-13267949252615309753384677303910400000,41362838297779178230252213905653760000,1399234060007139854836006461112320000,1718334333209414108586756066508800000,-12200306804867677696277218748006400000,1588564574805620223968459253350400000,-8991649179403988336899065045319680000,12494734423434528716992020480000,1835208951009140065379028251443200000,-6813420528795491886936094251417600000,15218305880327752504930467840000000000,4617968680927042139427176448000000000,3778338011667579932258598912000000000,4722922514584474915323248640000000000,24795343201568493305447055360000000000,17710959429691780932462182400000000000,11512123629299657606100418560000000000,-82355588532743601647140208640000000000]
      have hFixed1 : Cfix 27 = -62120714497654550315089684324574822400000 := by rfl
      have hRow1 : (List.range 20).map (dRow 8736) = row1 := by
        change [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4]
          ++ [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9]
          ++ [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14]
          ++ [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = row1
        have hChunk0 : [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4] = [15051371261708362433846609077862400000,9490665346410689177402757611520000000,-13267949252615309753384677303910400000,41362838297779178230252213905653760000,1399234060007139854836006461112320000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9] = [1718334333209414108586756066508800000,-12200306804867677696277218748006400000,1588564574805620223968459253350400000,-8991649179403988336899065045319680000,12494734423434528716992020480000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14] = [1835208951009140065379028251443200000,-6813420528795491886936094251417600000,15218305880327752504930467840000000000,4617968680927042139427176448000000000,3778338011667579932258598912000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = [4722922514584474915323248640000000000,24795343201568493305447055360000000000,17710959429691780932462182400000000000,11512123629299657606100418560000000000,-82355588532743601647140208640000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero1 : ((List.range 6).map (discrepancy row1 G1)).sum +
          max 0 (-62120714497654550315089684324574822400000 + ((List.range 6).map (support row1 G1)).sum) = 0 := by
        have hDiscrepancy : (List.range 6).map (discrepancy row1 G1) =
            List.replicate 6 0 := by rfl
        have hSupport : (List.range 6).map (support row1 G1) =
            [4735116689311571580303169541898240000000,155110643616671918363445802146201600000000,-41962251461828191645787587738179993600000,-34202250873244460681739398758898073600000,-22999279763699909148070972416747110400000,6291258578657248650854400000000000000] := by rfl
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
        7 6 G0 G1 row0 row1 (-250575693150487694883053332324574822400000) (-62120714497654550315089684324574822400000)
        rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
      simpa only [Int.cast_ofNat] using hBound
theorem long_analytical_table_b_seventh_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower23 : 2580 / 60000 ≤ Y 23) (hUpper17 : Y 17 ≤ 1302 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(0, 34386992640), (1, 12627014400), (3, 14523949440), (17, 11897165280), (19, 3516032520),
      (20, 5021016000), (21, 5953147200), (22, 119909790)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 17, 19, 20, 21, 22] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 34386992640), (1, 2, 12627014400), (3, 4, 14523949440), (19, 24, 11897165280),
      (23, 32, 3516032520), (25, 48, 5021016000), (27, 64, 5953147200), (29, 128, 119909790)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153140468480
    let kappa : ℤ := 306965992709376000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-5025205785600, 2237506951680, -34386992640), (11690608849920, -2439539182080, -59641021440),
      (-18131839165440, 7939866654720, -59641021440), (147311247283200, -46063809792000, -117736819200)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(47995800652800, -15873137280000, -117736819200), (150220234644480, -49860678067200, -117736819200),
      (-58009818746880, 8118097827840, -117736819200), (1000801801359360, -289913021798400, -117736819200)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(628306398720000, -176018620377600, -117736819200), (844806074112000, -238142839334400, -117736819200),
      (252694579737600, -57982604359680, -117736819200), (1536482926218240, -439011147294720, -117736819200)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(683242283243520, -180160234974720, -117736819200), (1041692571279360, -283700599902720, -117736819200),
      (-114190277160960, 66265833553920, -117736819200), (2499760285102080, -728924169093120, -117736819200)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1879308650419200, -538409897625600, -117736819200),
      (2450684857420800, -704074481510400, -117736819200), (1418676410511360, -389311772129280, -117736819200),
      (3617789489233920, -1591675963637760, -403268785920)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(2002112142750720, -1234984793602560, -403268785920),
      (2816801576709120, -1618448716684800, -403268785920),
      (609809656135680, -1195931171635200, -403268785920),
      (2456889045811200, -1146758925312000, -515781826560)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(2301565006540800, -1442692323072000, -515781826560),
      (3400526242713600, -1677128124672000, -756790594560),
      (2467607270768640, -2005432067358720, -756790594560),
      (2453114087424000, -1424444200058880, -1137792015360)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(3577810355159040, -1878730736762880, -1137792015360),
      (3837651479101440, -55008855982080, -1153140468480), (9446526717788160, 0, -1153140468480)]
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
    let l (q : ℕ) : ℤ := if q ≤ 22 then 0 else 2580
    let r (q : ℕ) : ℤ := if q ≤ 17 then 1302 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · by_cases hl0 : q ≤ 22
        · simpa [l, ite_eq_left hl0] using (hBounds q hq).1
        · have hb := hLower23.trans (hOrder 23 q (by omega) hq)
          simpa [l, ite_eq_right hl0] using hb
      · by_cases hr0 : q ≤ 17
        · have hb := (hOrder q 17 (by omega) (by omega)).trans hUpper17
          simpa [r, ite_eq_left hr0] using hb
        · simp only [r, ite_eq_right hr0]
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
    let profile12 : Profile := (388100, -108748800, [0, 1333248], [0], [4])
    have hPiece12at0 : profilePiece profile12 0 = 0 := by
      norm_num [profilePiece, profile12, pieceResidual, abs, max_def, min_def]
    have hProf12 : profileError profile12 = 0 := by
      change profilePiece profile12 0 + (0) = 0
      simp only [hPiece12at0, add_zero]
    let profile13 : Profile := (388000, 0, [0, 1333248], [0], [4])
    have hPiece13at0 : profilePiece profile13 0 = 0 := by
      norm_num [profilePiece, profile13, pieceResidual, abs, max_def, min_def]
    have hProf13 : profileError profile13 = 0 := by
      change profilePiece profile13 0 + (0) = 0
      simp only [hPiece13at0, add_zero]
    let profile14 : Profile := (-60400, 927571968000, [2641920, 7680000, 15361232, 20480000], [0, 0, 0], [3, 1, 0])
    have hPiece14at0 : profilePiece profile14 0 = 0 := by
      norm_num [profilePiece, profile14, pieceResidual, abs, max_def, min_def]
    have hPiece14at1 : profilePiece profile14 1 = 0 := by
      norm_num [profilePiece, profile14, pieceResidual, abs, max_def, min_def]
    have hPiece14at2 : profilePiece profile14 2 = 0 := by
      norm_num [profilePiece, profile14, pieceResidual, abs, max_def, min_def]
    have hProf14 : profileError profile14 = 0 := by
      change profilePiece profile14 0 + (profilePiece profile14 1 + (profilePiece profile14 2 + (0))) = 0
      simp only [hPiece14at0, hPiece14at1, hPiece14at2, add_zero]
    let profiles : List Profile := [profile0, profile12, profile13, profile14]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (388100, -108748800, 0, 1333248), (388000, 0, 0, 1333248),
      (-60400, 927571968000, 2641920, 20480000)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf12, hProf13, hProf14]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -5025205785600, 2237506951680, -34386992640, 388100, -108748800, 11531520),
      (1, 11690608849920, -2439539182080, -59641021440, 388000, 0, 3843840),
      (2, -18131839165440, 7939866654720, -59641021440, 388000, 0, 1921920),
      (3, 147311247283200, -46063809792000, -117736819200, 388000, 0, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 47995800652800, -15873137280000, -117736819200, 388000, 0, 768768),
      (5, 150220234644480, -49860678067200, -117736819200, 388000, 0, 549120),
      (6, -58009818746880, 8118097827840, -117736819200, 388000, 0, 411840),
      (7, 1000801801359360, -289913021798400, -117736819200, 388000, 0, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 628306398720000, -176018620377600, -117736819200, 388000, 0, 256256),
      (9, 844806074112000, -238142839334400, -117736819200, 388000, 0, 209664),
      (10, 252694579737600, -57982604359680, -117736819200, 388000, 0, 174720),
      (11, 1536482926218240, -439011147294720, -117736819200, 388000, 0, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 683242283243520, -180160234974720, -117736819200, 388000, 0, 126720),
      (13, 1041692571279360, -283700599902720, -117736819200, 388000, 0, 109824),
      (14, -114190277160960, 66265833553920, -117736819200, 388000, 0, 96096),
      (15, 2499760285102080, -728924169093120, -117736819200, 388000, 0, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1879308650419200, -538409897625600, -117736819200, 388000, 0, 128128),
      (17, 2450684857420800, -704074481510400, -117736819200, 0, 0, 104832),
      (18, 1418676410511360, -389311772129280, -117736819200, 0, 0, 87360),
      (19, 3617789489233920, -1591675963637760, -403268785920, 0, 0, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 2002112142750720, -1234984793602560, -403268785920, 0, 0, 63360),
      (21, 2816801576709120, -1618448716684800, -403268785920, 0, 0, 54912),
      (22, 609809656135680, -1195931171635200, -403268785920, 0, 0, 48048),
      (23, 2456889045811200, -1146758925312000, -515781826560, 0, 0, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 2301565006540800, -1442692323072000, -515781826560, -60400, 927571968000, 96096),
      (25, 3400526242713600, -1677128124672000, -756790594560, -60400, 927571968000, 68640),
      (26, 2467607270768640, -2005432067358720, -756790594560, -60400, 927571968000, 51480),
      (27, 2453114087424000, -1424444200058880, -1137792015360, -60400, 927571968000, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 3577810355159040, -1878730736762880, -1137792015360, -60400, 927571968000, 60060),
      (29, 3837651479101440, -55008855982080, -1153140468480, 0, 0, 90090),
      (30, 9446526717788160, 0, -1153140468480, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -320412235064692148577239040000 := by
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
    let coeff0at0 : List ℤ := [-6639526118636525311107646095360000000, 1445058688213285073542604390400000000,
      -1444779847146865072563604684800000000, 1365058506157224792665201049600000000]
    let coeff0at4 : List ℤ := [-543120936482633017986750873600000000, -78684555794832022290038784000000000,
      -742980973814959751433289728000000000, 1222261877377605525879914496000000000]
    let coeff0at8 : List ℤ := [371165195177060068578086092800000000, 353816507353547027359413043200000000,
      -49837175723383737878052864000000000, 359213889111832885117059072000000000]
    let coeff0at12 : List ℤ := [43621645743903449857130496000000000, 83137088791934260144924262400000000,
      -105998459109966483267413606400000000, 800707284540372872979283968000000000]
    let coeff0at16 : List ℤ := [337243674269786122320504422400000000, 423458370495972561125376000000000000,
      180539842820974003932364800000000000, 87737094206029236378009600000000000]
    let coeff0at20 : List ℤ := [-69418598912854568887910400000000000, -46818218526259211995919155200000000,
      -152055849636402200528604364800000000, 125458643634275440480223232000000000]
    let coeff0at24 : List ℤ := [-122704739237183719700265172992000000, 88291467164152722686182686720000000,
      -90987935213396426597817384960000000, 36306643370472349693378560000000]
    let coeff0at28 : List ℤ := [81597702701867814264011489280000000, 1118197130807917988444897280000000000,
      -1101977942604378928999983533260800000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 3, 7, 8, 9, 11, 12, 15, 16, 17, 23, 27, 28, 29, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = -7039731037372246572710928234577920000000 := by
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
    let prefixValues0 : List ℤ := [0, -6639526118636525311107646095360000000, -5194467430423240237565041704960000000,
      -6639247277570105310128646389760000000, -5274188771412880517463445340160000000,
      -5817309707895513535450196213760000000, -5895994263690345557740234997760000000,
      -6638975237505305309173524725760000000, -5416713360127699783293610229760000000,
      -5045548164950639714715524136960000000, -4691731657597092687356111093760000000,
      -4741568833320476425234163957760000000, -4382354944208643540117104885760000000,
      -4338733298464740090259974389760000000, -4255596209672805830115050127360000000,
      -4361594668782772313382463733760000000, -3560887384242399440403179765760000000,
      -3223643709972613318082675343360000000, -2800185339476640756957299343360000000,
      -2619645496655666753024934543360000000, -2531908402449637516646924943360000000,
      -2601327001362492085534835343360000000, -2648145219888751297530754498560000000,
      -2800201069525153498059358863360000000, -2674742425890878057579135631360000000,
      -2797447165128061777279400804352000000, -2709155697963909054593218117632000000,
      -2800143633177305481191035502592000000, -2800107326533935008841342124032000000,
      -2718509623832067194577330634752000000, -1600312493024149206132433354752000000,
      -2702290435628528135132416888012800000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 15).map (groupError prefix0 G0) = List.replicate 15 0 := by rfl
    have hSupport0 : (List.range 15).map (groupSupport prefix0 G0) =
        [0, 363051068478841274657616691200000000, 354196164369601243568406528000000000,
        1591384964345642394695648673792000000000, 483257084120532209288668092825600000000,
        395781089782472602904730953318400000000, 467696483623606416422410911744000000000,
        27029878604484337208502779904000000000, 1042520884471565480619027726336000000000,
        439091263899261531261296757964800000000, 551322317862592685670358056960000000000,
        1148726956960337366467215360000000000, 726132867409446993867571200000000000,
        1631954054037356285280229785600000000000, 324383764070781188898274934784000000000] := by rfl
    have hZeroFast0 : sumPrefix 15 (groupError prefix0 G0) +
        max 0 (-7039731037372246572710928234577920000000 + sumPrefix 15 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 15).map (groupError prefix0 G0)).sum +
        max 0 (-7039731037372246572710928234577920000000 + ((List.range 15).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 15 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (-7039731037372246572710928234577920000000 + sumPrefix 15 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [4024114675990421219412950384640000000, 153225604740795689484052070400000000,
      -393661002830740170006645964800000000, -830277337984358672645908070400000000]
    let coeff1at4 : List ℤ := [-879339252260142615944075673600000000, -617525644498710778016169984000000000,
      -693631862987634902845882368000000000, 156147413926483189454340096000000000]
    let coeff1at8 : List ℤ := [-43096424906804610718708531200000000, -21375227316477230068845772800000000,
      -113275391730392670293458944000000000, 15317626007058342784008192000000000]
    let coeff1at12 : List ℤ := [-60063673474825262752333824000000000, -39500264764705631709324902400000000,
      -84066961576114823775230361600000000, 130578193228238832940351488000000000]
    let coeff1at16 : List ℤ := [20455376558595485211190886400000000, 146142740522476370852315136000000000,
      74054265952066153092218880000000000, -223969920149833751105372160000000000]
    let coeff1at20 : List ℤ := [-247107355497964920624906240000000000, -221722913431224905444307763200000000,
      -251007904317913659056377036800000000, -728492980989303315285147648000000000]
    let coeff1at24 : List ℤ := [-600181614251737584654448852992000000, -194905626851552937312025313280000000,
      -281469536182938220912139304960000000, -736584682287918309182999101440000000]
    let coeff1at28 : List ℤ := [-161288696988740782608057630720000000, 1102195885329751265598504960000000000,
      -1101977942604378928999983533260800000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 23, 24, 25, 26, 27, 28, 29, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 6882771865082763546133623031726080000000 := by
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
    let prefixValues1 : List ℤ := [0, 4024114675990421219412950384640000000, 4177340280731216908897002455040000000,
      3783679277900476738890356490240000000, 2953401939916118066244448419840000000,
      2074062687655975450300372746240000000, 1456537043157264672284202762240000000,
      762905180169629769438320394240000000, 919052594096112958892660490240000000,
      875956169189308348173951959040000000, 854580941872831118105106186240000000,
      741305550142438447811647242240000000, 756623176149496790595655434240000000,
      696559502674671527843321610240000000, 657059237909965896133996707840000000,
      572992276333851072358766346240000000, 703570469562089905299117834240000000,
      724025846120685390510308720640000000, 870168586643161761362623856640000000,
      944222852595227914454842736640000000, 720252932445394163349470576640000000,
      473145576947429242724564336640000000, 251422663516204337280256573440000000,
      414759198290678223879536640000000, -728078221791012637061268111360000000,
      -1328259836042750221715716964352000000, -1523165462894303159027742277632000000,
      -1804634999077241379939881582592000000, -2541219681365159689122880684032000000,
      -2702508378353900471730938314752000000, -1600312493024149206132433354752000000,
      -2702290435628528135132416888012800000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 8).map (groupError prefix1 G1) = List.replicate 8 0 := by rfl
    have hSupport1 : (List.range 8).map (groupSupport prefix1 G1) =
        [540016476174463047491156705280000000, -1879511890952402553435680931840000000000,
        -1548468564769482968408478040719360000000, -502856517277006578265025308262400000000,
        -726191403351980609953319406796800000000, -1900388480302829237692137681715200000000,
        -416124838230951219128788687257600000000, 4358854507446731970428534784000000000] := by rfl
    have hZeroFast1 : sumPrefix 8 (groupError prefix1 G1) +
        max 0 (6882771865082763546133623031726080000000 + sumPrefix 8 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 8).map (groupError prefix1 G1)).sum +
        max 0 (6882771865082763546133623031726080000000 + ((List.range 8).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 8 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (6882771865082763546133623031726080000000 + sumPrefix 8 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 15 8 G0 G1 row0 row1
      (-7039731037372246572710928234577920000000) (6882771865082763546133623031726080000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
theorem long_analytic_table_a_region_zero_sixth_trial_score_bound (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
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
          (fun q => (([0,0,0,0,0,0,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442] : List ℤ)[q]?).getD 0)
          (fun q => (([420,1470,2448,3750,4620,4878,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0) := by
      let P (q : ℕ) := (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[q]?).getD 0
      let p (q : ℕ) := (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[q]?).getD 0
      let k (q : ℕ) := (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[q]?).getD 0
      let J (q : ℕ) := (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[q]?).getD 0
      let g (q : ℕ) := (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[q]?).getD 0
      let D (q : ℕ) : ℕ := 2 ^ k q
      let l (q : ℕ) : ℤ := (([0,0,0,0,0,0,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442,5442] : List ℤ)[q]?).getD 0
      let r (q : ℕ) : ℤ := (([420,1470,2448,3750,4620,4878,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0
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
      let profile0 : Profile := (539508,0,[0,360000,430080],[0,7],[6,2])
      let profile1 : Profile := (363775,0,[0,1440000,1505280],[0,5],[4,1])
      let profile2 : Profile := (300000,0,[0,2506752],[0],[3])
      let profile3 : Profile := (200000,0,[0,3840000],[0],[2])
      let profile4 : Profile := (200000,0,[0,4730880],[0],[2])
      let profile5 : Profile := (200000,0,[0,4995072],[0],[2])
      let profile6 : Profile := (-100000,1536000000000,[5572608,15360000,17280000],[0,0],[2,0])
      let profile7 : Profile := (100000,-1536000000000,[5572608,15360000,17280000],[0,2],[0,1])
      let profiles : List Profile := [profile0, profile1, profile2, profile3, profile4, profile5, profile6, profile7]
      let ds : List (ℤ × ℤ × ℤ × ℤ) := [(539508,0,0,430080),(363775,0,0,1505280),(300000,0,0,2506752),(200000,0,0,3840000),(200000,0,0,4730880),(200000,0,0,4995072),(-100000,1536000000000,5572608,17280000),(100000,-1536000000000,5572608,17280000)]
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
        change piece profile6 0 + (piece profile6 1 + (0)) = 0
        norm_num [piece, profile6, residual, xAt, nAt, abs, max_def, min_def]
      have hTest7 : error profile7 = 0 := by
        change piece profile7 0 + (piece profile7 1 + (0)) = 0
        norm_num [piece, profile7, residual, xAt, nAt, abs, max_def, min_def]
      have hErrors : profiles.map error = List.replicate profiles.length 0 := by
        simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7] <;> rfl
      have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
      have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals
        profiles ds hErrors hDescriptors
      let idx (q : ℕ) : ℕ := (([0,1,2,3,4,5,6,6,6,6,6,6,7,7,7,7,7,7,7,7] : List ℕ)[q]?).getD 0
      let m (q : ℕ) : ℤ := (([539508,363775,300000,200000,200000,200000,-100000,-100000,-100000,-100000,-100000,-100000,100000,100000,100000,100000,100000,100000,100000,100000] : List ℤ)[q]?).getD 0
      let b (q : ℕ) : ℤ := (([0,0,0,0,0,0,1536000000000,1536000000000,1536000000000,1536000000000,1536000000000,1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000] : List ℤ)[q]?).getD 0
      let chosen (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (ds[idx q]?).getD (0, 0, 5572608, 17280000)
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
          ds idx 5572608 17280000 hBox hScalar hCheck
      let pairs : List (ℕ × ℕ) := [(0,1580025807360),(1,485897892480),(3,409602473280),(6,783911082240),(7,231738867360)]
      let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1580025807360),(1,2,485897892480),(3,4,409602473280),(6,7,783911082240),(7,8,231738867360)]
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
        have he : entry = (0,1580025807360) ∨ entry = (1,485897892480) ∨ entry = (3,409602473280) ∨ entry = (6,783911082240) ∨ entry = (7,231738867360) := by
          simpa [pairs] using hEntry
        rcases he with rfl | rfl | rfl | rfl | rfl
        · exact hSelected 0 1 (by norm_num) (by norm_num) rfl
        · exact hSelected 1 3 (by norm_num) (by norm_num) rfl
        · exact hSelected 3 7 (by norm_num) (by norm_num) rfl
        · exact hSelected 6 11 (by norm_num) (by norm_num) rfl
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
      let results0 : List (ℤ × ℤ × ℤ) := [(4102730311680,19902988385280,-1580025807360),(254080022676480,-27677354664960,-2551821592320),(93025325352960,40740122142720,-2551821592320),(1803476221747200,-424724332032000,-4190231485440)]
      have hResults0 : blocks0.map rowTriple = results0 := by
        norm_num [blocks0, results0, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks1 : List Block := [(4,5,5,6,5,7),(5,6,6,7,7,9),(6,7,7,8,9,12),(7,8,8,9,12,13)]
      let results1 : List (ℤ × ℤ × ℤ) := [(975486332620800,-229061824992000,-4190231485440),(2195950305669120,-575521154208000,-4190231485440),(-1498885604536320,-1217550557583360,-9677609061120),(8025937920000000,-3526107197184000,-11531520000000)]
      have hResults1 : blocks1.map rowTriple = results1 := by
        norm_num [blocks1, results1, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks2 : List Block := [(8,9,9,10,13,15),(9,5,10,12,15,20),(10,6,12,14,20,25),(11,7,14,16,25,32)]
      let results2 : List (ℤ × ℤ × ℤ) := [(3805401600000000,-3410123049590400,-11531520000000),(1383782400000000,-2393386101849600,-11531520000000),(3597834240000000,-4055504239987200,-11531520000000),(-369008640000000,-1483128751104000,-11531520000000)]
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
      let G0 (j : ℕ) : ℕ := (([0,1,3,6,7,11,12,20] : List ℕ)[j]?).getD 0
      let row0 : List ℤ := [-35570736316128911527416436044595200000,17274569086440731122535560642560000000,-13801165534662770677556183040000000000,22175527242215277857379188736000000000,-5174270042512218166652829696000000000,-122929260914429003028234240000000000,-14469473888213372230308986880000000000,13138465101586928844668928000000000000,239467805039518124712394752000000000,-7248313392184703226312916992000000000,-4478007837354023658612326400000000000,845238428376788681883648000000000000,15218290662037090467840000000000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000,4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-82355595617120289147165081600000000000]
      have hFixed0 : Cfix 24 = -32168919832286362943776358400000000000000 := by rfl
      have hRow0 : (List.range 20).map (dRow 7392) = row0 := by
        change [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4]
          ++ [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9]
          ++ [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14]
          ++ [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = row0
        have hChunk0 : [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4] = [-35570736316128911527416436044595200000,17274569086440731122535560642560000000,-13801165534662770677556183040000000000,22175527242215277857379188736000000000,-5174270042512218166652829696000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9] = [-122929260914429003028234240000000000,-14469473888213372230308986880000000000,13138465101586928844668928000000000000,239467805039518124712394752000000000,-7248313392184703226312916992000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14] = [-4478007837354023658612326400000000000,845238428376788681883648000000000000,15218290662037090467840000000000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = [4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-82355595617120289147165081600000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero0 : ((List.range 7).map (discrepancy row0 G0)).sum +
          max 0 (-32168919832286362943776358400000000000000 + ((List.range 7).map (support row0 G0)).sum) = 0 := by
        have hDiscrepancy : (List.range 7).map (discrepancy row0 G0) =
            List.replicate 7 0 := by rfl
        have hSupport : (List.range 7).map (support row0 G0) =
            [0,5105903221113601854119685075763200000000,63293729770457365078867968000000000000000,-78742876899657171677341506600960000000000,27870947050855276425196339200000000000000,14263398478858309006786560000000000000000,4781954264062516789248000000000000000] := by rfl
        rw [hDiscrepancy, hSupport] <;> rfl
      let G1 (j : ℕ) : ℕ := (([0,1,3,6,7,10,11,12,20] : List ℕ)[j]?).getD 0
      let row1 : List ℤ := [-178861396423004264338764595200000,11778471296460994654241355202560000000,-11778648408454319132135915520000000000,14584867506845796661425340416000000000,-6993730327423194251673993216000000000,-2455286571275259702662922240000000000,-17244987254072226130868305920000000000,8275928409619543646797824000000000000,-2770191974515597043652624384000000000,-12001037857430418902835265536000000000,-8586842452803684549210931200000000000,7886133603896131584000000000000,15218290662037090467840000000000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000,4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-82355595617120289147165081600000000000]
      have hFixed1 : Cfix 27 = 156286038065536954963958169600000000000000 := by rfl
      have hRow1 : (List.range 20).map (dRow 8736) = row1 := by
        change [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4]
          ++ [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9]
          ++ [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14]
          ++ [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = row1
        have hChunk0 : [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4] = [-178861396423004264338764595200000,11778471296460994654241355202560000000,-11778648408454319132135915520000000000,14584867506845796661425340416000000000,-6993730327423194251673993216000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9] = [-2455286571275259702662922240000000000,-17244987254072226130868305920000000000,8275928409619543646797824000000000000,-2770191974515597043652624384000000000,-12001037857430418902835265536000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14] = [-8586842452803684549210931200000000000,7886133603896131584000000000000,15218290662037090467840000000000000000,4617964062962979176448000000000000000,3778334233333346598912000000000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = [4722917791666683248640000000000000000,24795318406250087055360000000000000000,17710941718750062182400000000000000000,11512112117187540418560000000000000000,-82355595617120289147165081600000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero1 : ((List.range 8).map (discrepancy row1 G1)).sum +
          max 0 (156286038065536954963958169600000000000000 + ((List.range 8).map (support row1 G1)).sum) = 0 := by
        have hDiscrepancy : (List.range 8).map (discrepancy row1 G1) =
            List.replicate 8 0 := by rfl
        have hSupport : (List.range 8).map (support row1 G1) =
            [0,0,19259439780552535151581593600000000000000,-93847220636661054604185320816640000000000,-35347430340300662254913338736640000000000,-46729596628157651316805887590400000000000,133078504565747220480000000000000000,4781954264062516789248000000000000000] := by rfl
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
        7 8 G0 G1 row0 row1 (-32168919832286362943776358400000000000000) (156286038065536954963958169600000000000000)
        rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
      simpa only [Int.cast_ofNat] using hBound
theorem long_analytical_table_b_eighth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower3 : 1026 / 60000 ≤ Y 3) (hLower17 : 1302 / 60000 ≤ Y 17) (hLower23 : 2580 / 60000 ≤ Y 23) (hUpper5 : Y 5 ≤ 2940 / 60000) (hUpper7 : Y 7 ≤ 3960 / 60000) (hUpper9 : Y 9 ≤ 4050 / 60000) (hUpper13 : Y 13 ≤ 5874 / 60000) (hUpper16 : Y 16 ≤ 8676 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(0, 65452907520), (1, 6769002240), (3, 142128866880), (16, 4955094144), (17, 11007316320),
      (19, 4449004560)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 16, 17, 19] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 65452907520), (1, 2, 6769002240), (3, 4, 142128866880), (17, 20, 4955094144),
      (19, 24, 11007316320), (23, 32, 4449004560)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153152000000
    let kappa : ℤ := 662947084800000000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-5398042890240, 2175398184960, -65452907520), (10994151168000, -2283702220800, -78990912000),
      (-19525169664000, 8160072560640, -78990912000), (83740514457600, -65707062220800, -647506379520)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(-47362028313600, -59065425619200, -647506379520), (16720104360960, -122115833199360, -647506379520),
      (-236012575518720, -151596959754240, -647506379520), (771951868047360, -141580773734400, -647506379520)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(342237755059200, -85959755481600, -647506379520), (495167389516800, -116298492710400, -647506379520),
      (-166879452579840, -28316154746880, -647506379520), (1040635084769280, -214393743083520, -647506379520)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(104742041564160, -87982337963520, -647506379520), (374194825804800, -138546900011520, -647506379520),
      (-877057890508800, 32361319710720, -647506379520), (2042065400094720, -355974516817920, -647506379520)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1307177590118400, -262935722649600, -647506379520),
      (1620600613632000, -433030716518400, -746608262400), (422560096358400, -311106331920384, -746608262400),
      (2480565009162240, -1087635143282688, -1010783854080)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(675328062689280, -1013774827473408, -1010783854080),
      (1285901935718400, -1297003998850560, -1010783854080),
      (-1139816027750400, -1286591428362240, -1010783854080),
      (1845043200000000, -809032992768000, -1153152000000)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(1383782400000000, -947231341056000, -1153152000000),
      (2601510912000000, -493163257466880, -1153152000000),
      (1402232832000000, -710701784432640, -1153152000000), (2435457024000000, 0, -1153152000000)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(3542482944000000, 0, -1153152000000), (3837689856000000, 0, -1153152000000),
      (9446621184000000, 0, -1153152000000)]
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
    let l (q : ℕ) : ℤ := if q ≤ 2 then 0 else if q ≤ 16 then 1026 else if q ≤ 22 then 1302 else 2580
    let r (q : ℕ) : ℤ := if q ≤ 5 then 2940 else if q ≤ 7 then 3960 else if q ≤ 9 then 4050 else if q ≤ 13 then 5874 else if q ≤ 16 then 8676 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · by_cases hl0 : q ≤ 2
        · simpa [l, ite_eq_left hl0] using (hBounds q hq).1
        · by_cases hl1 : q ≤ 16
          · have hb := hLower3.trans (hOrder 3 q (by omega) hq)
            simpa [l, ite_eq_right hl0, ite_eq_left hl1] using hb
          · by_cases hl2 : q ≤ 22
            · have hb := hLower17.trans (hOrder 17 q (by omega) hq)
              simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_left hl2] using hb
            · have hb := hLower23.trans (hOrder 23 q (by omega) hq)
              simpa [l, ite_eq_right hl0, ite_eq_right hl1, ite_eq_right hl2] using hb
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
              · by_cases hr4 : q ≤ 16
                · have hb := (hOrder q 16 (by omega) (by omega)).trans hUpper16
                  simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_left hr4] using hb
                · simp only [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4]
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
    let profile15 : Profile := (162000, 264960000000, [1050624, 1200000, 1920000, 3010560], [6, 0, 0], [2, 4, 3])
    have hPiece15at0 : profilePiece profile15 0 = 0 := by
      norm_num [profilePiece, profile15, pieceResidual, abs, max_def, min_def]
    have hPiece15at1 : profilePiece profile15 1 = 0 := by
      norm_num [profilePiece, profile15, pieceResidual, abs, max_def, min_def]
    have hPiece15at2 : profilePiece profile15 2 = 0 := by
      norm_num [profilePiece, profile15, pieceResidual, abs, max_def, min_def]
    have hProf15 : profileError profile15 = 0 := by
      change profilePiece profile15 0 + (profilePiece profile15 1 + (profilePiece profile15 2 + (0))) = 0
      simp only [hPiece15at0, hPiece15at1, hPiece15at2, add_zero]
    let profile16 : Profile := (119300, 309847756800, [1050624, 1200000, 3840000, 4147200], [6, 0, 0], [2, 4, 2])
    have hPiece16at0 : profilePiece profile16 0 = 0 := by
      norm_num [profilePiece, profile16, pieceResidual, abs, max_def, min_def]
    have hPiece16at1 : profilePiece profile16 1 = 0 := by
      norm_num [profilePiece, profile16, pieceResidual, abs, max_def, min_def]
    have hPiece16at2 : profilePiece profile16 2 = 0 := by
      norm_num [profilePiece, profile16, pieceResidual, abs, max_def, min_def]
    have hProf16 : profileError profile16 = 0 := by
      change profilePiece profile16 0 + (profilePiece profile16 1 + (profilePiece profile16 2 + (0))) = 0
      simp only [hPiece16at0, hPiece16at1, hPiece16at2, add_zero]
    let profile17 : Profile := (110900, 318436761600, [1050624, 1200000, 3840000, 5773177, 6014976], [6, 0, 0, 3], [2, 4, 2, 1])
    have hPiece17at0 : profilePiece profile17 0 = 0 := by
      norm_num [profilePiece, profile17, pieceResidual, abs, max_def, min_def]
    have hPiece17at1 : profilePiece profile17 1 = 0 := by
      norm_num [profilePiece, profile17, pieceResidual, abs, max_def, min_def]
    have hPiece17at2 : profilePiece profile17 2 = 0 := by
      norm_num [profilePiece, profile17, pieceResidual, abs, max_def, min_def]
    have hPiece17at3 : profilePiece profile17 3 = 0 := by
      norm_num [profilePiece, profile17, pieceResidual, abs, max_def, min_def]
    have hProf17 : profileError profile17 = 0 := by
      change profilePiece profile17 0 + (profilePiece profile17 1 + (profilePiece profile17 2 + (profilePiece profile17 3 + (0)))) = 0
      simp only [hPiece17at0, hPiece17at1, hPiece17at2, hPiece17at3, add_zero]
    let profile18 : Profile := (50200, 382445875200, [1050624, 1200000, 3840000, 7680120, 8884224], [6, 0, 0, 0], [2, 4, 2, 1])
    have hPiece18at0 : profilePiece profile18 0 = 0 := by
      norm_num [profilePiece, profile18, pieceResidual, abs, max_def, min_def]
    have hPiece18at1 : profilePiece profile18 1 = 0 := by
      norm_num [profilePiece, profile18, pieceResidual, abs, max_def, min_def]
    have hPiece18at2 : profilePiece profile18 2 = 0 := by
      norm_num [profilePiece, profile18, pieceResidual, abs, max_def, min_def]
    have hPiece18at3 : profilePiece profile18 3 = 0 := by
      norm_num [profilePiece, profile18, pieceResidual, abs, max_def, min_def]
    have hProf18 : profileError profile18 = 0 := by
      change profilePiece profile18 0 + (profilePiece profile18 1 + (profilePiece profile18 2 + (profilePiece profile18 3 + (0)))) = 0
      simp only [hPiece18at0, hPiece18at1, hPiece18at2, hPiece18at3, add_zero]
    let profile19 : Profile := (-30400, 466944000000, [1050624, 1200000, 3840000, 15360000, 20480000], [6, 0, 0, 0], [2, 4, 2, 0])
    have hPiece19at0 : profilePiece profile19 0 = 0 := by
      norm_num [profilePiece, profile19, pieceResidual, abs, max_def, min_def]
    have hPiece19at1 : profilePiece profile19 1 = 0 := by
      norm_num [profilePiece, profile19, pieceResidual, abs, max_def, min_def]
    have hPiece19at2 : profilePiece profile19 2 = 0 := by
      norm_num [profilePiece, profile19, pieceResidual, abs, max_def, min_def]
    have hPiece19at3 : profilePiece profile19 3 = 0 := by
      norm_num [profilePiece, profile19, pieceResidual, abs, max_def, min_def]
    have hProf19 : profileError profile19 = 0 := by
      change profilePiece profile19 0 + (profilePiece profile19 1 + (profilePiece profile19 2 + (profilePiece profile19 3 + (0)))) = 0
      simp only [hPiece19at0, hPiece19at1, hPiece19at2, hPiece19at3, add_zero]
    let profile20 : Profile := (-36900, 566521651200, [1333248, 3840000, 15360000, 20480000], [0, 0, 0], [4, 2, 0])
    have hPiece20at0 : profilePiece profile20 0 = 0 := by
      norm_num [profilePiece, profile20, pieceResidual, abs, max_def, min_def]
    have hPiece20at1 : profilePiece profile20 1 = 0 := by
      norm_num [profilePiece, profile20, pieceResidual, abs, max_def, min_def]
    have hPiece20at2 : profilePiece profile20 2 = 0 := by
      norm_num [profilePiece, profile20, pieceResidual, abs, max_def, min_def]
    have hProf20 : profileError profile20 = 0 := by
      change profilePiece profile20 0 + (profilePiece profile20 1 + (profilePiece profile20 2 + (0))) = 0
      simp only [hPiece20at0, hPiece20at1, hPiece20at2, add_zero]
    let profiles : List Profile := [profile0, profile2, profile15, profile16, profile17, profile18, profile19, profile20]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (263800, -73728000, 0, 3010560), (162000, 264960000000, 1050624, 3010560),
      (119300, 309847756800, 1050624, 4147200), (110900, 318436761600, 1050624, 6014976),
      (50200, 382445875200, 1050624, 8884224), (-30400, 466944000000, 1050624, 20480000),
      (-36900, 566521651200, 1333248, 20480000)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf2, hProf15, hProf16, hProf17, hProf18, hProf19, hProf20]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 7, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -5398042890240, 2175398184960, -65452907520, 263800, -73728000, 11531520),
      (1, 10994151168000, -2283702220800, -78990912000, 263800, -73728000, 3843840),
      (2, -19525169664000, 8160072560640, -78990912000, 263800, -73728000, 1921920),
      (3, 83740514457600, -65707062220800, -647506379520, 162000, 264960000000, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, -47362028313600, -59065425619200, -647506379520, 162000, 264960000000, 768768),
      (5, 16720104360960, -122115833199360, -647506379520, 162000, 264960000000, 549120),
      (6, -236012575518720, -151596959754240, -647506379520, 119300, 309847756800, 411840),
      (7, 771951868047360, -141580773734400, -647506379520, 119300, 309847756800, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 342237755059200, -85959755481600, -647506379520, 119300, 309847756800, 256256),
      (9, 495167389516800, -116298492710400, -647506379520, 119300, 309847756800, 209664),
      (10, -166879452579840, -28316154746880, -647506379520, 110900, 318436761600, 174720),
      (11, 1040635084769280, -214393743083520, -647506379520, 110900, 318436761600, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 104742041564160, -87982337963520, -647506379520, 110900, 318436761600, 126720),
      (13, 374194825804800, -138546900011520, -647506379520, 110900, 318436761600, 109824),
      (14, -877057890508800, 32361319710720, -647506379520, 50200, 382445875200, 96096),
      (15, 2042065400094720, -355974516817920, -647506379520, 50200, 382445875200, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1307177590118400, -262935722649600, -647506379520, -30400, 466944000000, 128128),
      (17, 1620600613632000, -433030716518400, -746608262400, -30400, 466944000000, 104832),
      (18, 422560096358400, -311106331920384, -746608262400, -36900, 566521651200, 87360),
      (19, 2480565009162240, -1087635143282688, -1010783854080, -36900, 566521651200, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 675328062689280, -1013774827473408, -1010783854080, -36900, 566521651200, 63360),
      (21, 1285901935718400, -1297003998850560, -1010783854080, -36900, 566521651200, 54912),
      (22, -1139816027750400, -1286591428362240, -1010783854080, -36900, 566521651200, 48048),
      (23, 1845043200000000, -809032992768000, -1153152000000, 0, 0, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 1383782400000000, -947231341056000, -1153152000000, 0, 0, 96096),
      (25, 2601510912000000, -493163257466880, -1153152000000, 0, 0, 68640),
      (26, 1402232832000000, -710701784432640, -1153152000000, 0, 0, 51480),
      (27, 2435457024000000, 0, -1153152000000, 0, 0, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 3542482944000000, 0, -1153152000000, 0, 0, 60060),
      (29, 3837689856000000, 0, -1153152000000, 0, 0, 90090),
      (30, 9446621184000000, 0, -1153152000000, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -1092765079229958912970063872000 := by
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
    let coeff0at0 : List ℤ := [-10238665823252363947541570519040000000, 1461299731970794019453140992000000000,
      -1461690789563944020826128384000000000, -5436311048030441086668201000960000000]
    let coeff0at4 : List ℤ := [-5677114893245523487676317040640000000, -4008514482722421375319513497600000000,
      -4193760734618214116981452308480000000, 1220869399933725746299624488960000000]
    let coeff0at8 : List ℤ := [-92835032593200935816587640832000000, 12435018997313410600997486592000000,
      -573023649987169094966622289920000000, 222784496070256212496361717760000000]
    let coeff0at12 : List ℤ := [-274967650668038435391846481920000000, -158384332879993371954002264064000000,
      -357131243041793159428904583168000000, 1127913818467303870553621790720000000]
    let coeff0at16 : List ℤ := [538564518405688330384413032448000000, 367325267549848959085644349440000000,
      5230203269079326214271795200000000, 132160403281375650400362823680000000]
    let coeff0at20 : List ℤ := [-140204236670037511975269826560000000, -93409142283569505733498109952000000,
      -270988344370453148651338334208000000, 174304004019250611974307840000000000]
    let coeff0at24 : List ℤ := [-174297706795528389729976320000000000, 281260421219647812890787840000000000,
      -1877793559535720878571520000000000, 1298802392708337893376000000000000000]
    let coeff0at28 : List ℤ := [472291779166668324864000000000000000, 1151211211718754041856000000000000000,
      -3201458162588011240190115840000000000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 3, 4, 5, 6, 7, 15, 16, 17, 23, 25, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = 5164389168213219968784206967865344000000 := by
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
    let prefixValues0 : List ℤ := [0, -10238665823252363947541570519040000000, -8777366091281569928088429527040000000,
      -10239056880845513948914557911040000000, -15675367928875955035582758912000000000,
      -21352482822121478523259075952640000000, -25360997304843899898578589450240000000,
      -29554758039462114015560041758720000000, -28333888639528388269260417269760000000,
      -28426723672121589205077004910592000000, -28414288653124275794476007424000000000,
      -28987312303111444889442629713920000000, -28764527807041188676946267996160000000,
      -29039495457709227112338114478080000000, -29197879790589220484292116742144000000,
      -29555011033631013643721021325312000000, -28427097215163709773167399534592000000,
      -27888532696758021442782986502144000000, -27521207429208172483697342152704000000,
      -27515977225939093157483070357504000000, -27383816822657717507082707533824000000,
      -27524021059327755019057977360384000000, -27617430201611324524791475470336000000,
      -27888418545981777673442813804544000000, -27714114541962527061468505964544000000,
      -27888412248758055451198482284544000000, -27607151827538407638307694444544000000,
      -27609029621097943359186265964544000000, -26310227228389605465810265964544000000,
      -25837935449222937140946265964544000000, -24686724237504183099090265964544000000,
      -27888182400092194339280381804544000000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 12).map (groupError prefix0 G0) = List.replicate 12 0 := by rfl
    have hSupport0 : (List.range 12).map (groupSupport prefix0 G0) =
        [0, 0, -5577655135279232554921574226984960000000, -5824719880469907098355901283696640000000,
        -4112735859273204331077820848537600000000, -4302798513718287684022970068500480000000,
        -259572017291018493165035323392000000, 9785780289022328380923222656286720000000,
        4672585761687751954415167469518848000000, 2283015524875386803453952000000000000,
        125944474444444886630400000000000000, 4596973317222238362009600000000000000] := by rfl
    have hZeroFast0 : sumPrefix 12 (groupError prefix0 G0) +
        max 0 (5164389168213219968784206967865344000000 + sumPrefix 12 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 12).map (groupError prefix0 G0)).sum +
        max 0 (5164389168213219968784206967865344000000 + ((List.range 12).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 12 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (5164389168213219968784206967865344000000 + sumPrefix 12 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [128973397836642149790080040960000000, 251988521353685396506017792000000000,
      -381419997563078275177119744000000000, -8567816443652658141863042088960000000]
    let coeff1at4 : List ℤ := [-6928214633143267947576966512640000000, -5328212309944921439220636057600000000,
      -5115303604222684884948725268480000000, 700225968022597842771074088960000000]
    let coeff1at8 : List ℤ := [-295142194707239206901967224832000000, -170792128799698402248813969408000000,
      -604004085605021333854271569920000000, 54840680671028479625275637760000000]
    let coeff1at12 : List ℤ := [-325603002018671979803883601920000000, -218275024569455361929578020864000000,
      -346420863871049956842031546368000000, 800652232694594902621390110720000000]
    let coeff1at16 : List ℤ := [383859041494953181907358056448000000, 196766343596857025424198205440000000,
      -79864416502939738723634380800000000, -80837412207603018650427064320000000]
    let coeff1at20 : List ℤ := [-286065456568592570396505538560000000, -233575516646148776110747287552000000,
      -377441682481869549340729540608000000, -428154824335054533537300480000000000]
    let coeff1at24 : List ℤ := [-487795639383260130139176960000000000, 197985685476215101084139520000000000,
      -69382256021302191650242560000000000, 1298802392708337893376000000000000000]
    let coeff1at28 : List ℤ := [472291779166668324864000000000000000, 1151211211718754041856000000000000000,
      -3201458162588011240190115840000000000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 3, 4, 5, 6, 7, 11, 13, 14, 15, 24, 25, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 29584377297559555706374786167865344000000 := by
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
    let prefixValues1 : List ℤ := [0, 128973397836642149790080040960000000, 380961919190327546296097832960000000,
      -458078372750728881021911040000000, -8568274522025408870744064000000000000,
      -15496489155168676818321030512640000000, -20824701465113598257541666570240000000,
      -25940005069336283142490391838720000000, -25239779101313685299719317749760000000,
      -25534921296020924506621284974592000000, -25705713424820622908870098944000000000,
      -26309717510425644242724370513920000000, -26254876829754615763099094876160000000,
      -26580479831773287742902978478080000000, -26798754856342743104832556498944000000,
      -27145175720213793061674588045312000000, -26344523487519198159053197934592000000,
      -25960664446024244977145839878144000000, -25763898102427387951721641672704000000,
      -25843762518930327690445276053504000000, -25924599931137930709095703117824000000,
      -26210665387706523279492208656384000000, -26444240904352672055602955943936000000,
      -26821682586834541604943685484544000000, -27249837411169596138480985964544000000,
      -27737633050552856268620162924544000000, -27539647365076641167536023404544000000,
      -27609029621097943359186265964544000000, -26310227228389605465810265964544000000,
      -25837935449222937140946265964544000000, -24686724237504183099090265964544000000,
      -27888182400092194339280381804544000000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 12).map (groupError prefix1 G1) = List.replicate 12 0 := by rfl
    have hSupport1 : (List.range 12).map (groupSupport prefix1 G1) =
        [0, -8790579671187627253551481183272960000000, -7108348213604992914213967641968640000000,
        -5466745830003489396640372595097600000000, -5248301497932474691957392125460480000000,
        -379324964557684488840062120755200000000, -277802141702682231183251771228160000000,
        -223950175208261201339747049406464000000, -355427806331697255719924366573568000000,
        -270027162665971938160506631618560000000, -1258512749608811135759076556800000000000,
        -388417321811492222303364710400000000000] := by rfl
    have hZeroFast1 : sumPrefix 12 (groupError prefix1 G1) +
        max 0 (29584377297559555706374786167865344000000 + sumPrefix 12 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 12).map (groupError prefix1 G1)).sum +
        max 0 (29584377297559555706374786167865344000000 + ((List.range 12).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 12 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (29584377297559555706374786167865344000000 + sumPrefix 12 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 12 12 G0 G1 row0 row1
      (5164389168213219968784206967865344000000) (29584377297559555706374786167865344000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
theorem long_g_scalar_profile_bounds_21_through_25 : ∀ a ∈ ([(212917, 152398338048, 509952, 3065856),
          (212353, 152685441024, 509952, 3182592),
          (70714, 224915254272, 509952, 9369600),
          (40883, 304425707520, 706560, 11489280),
          (-22746, 349378560000, 706560, 17920000)] : List (ℤ × ℤ × ℤ × ℤ)), ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
      (fun z : ℝ =>
        (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
        (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
          (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z) ((n : ℝ) / (2 : ℝ) ^ d) := by
    let Profile := ℤ × ℤ × List ℤ × List ℕ × List ℕ
    let Descriptor := ℤ × ℤ × ℤ × ℤ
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
    let checked (p : Profile) (t : ℕ) : ℤ :=
      residual p.1 p.2.1 (xAt p.2.2.1) (nAt p.2.2.2.1) (nAt p.2.2.2.2) t
    let error (p : Profile) : ℤ := ((List.range (pieces p.2.2.2.1)).map (checked p)).sum
    let descriptor (p : Profile) : Descriptor := (p.1, p.2.1, xAt p.2.2.1 0, xAt p.2.2.1 (pieces p.2.2.2.1))
    let row21 : Profile := (212917, 152398338048, [509952, 540000, 1920000, 2880000, 3065856], [7, 0, 0, 4], [3, 5, 3, 1])
    let row22 : Profile := (212353, 152685441024, [509952, 540000, 1920000, 2880000, 3182592], [7, 0, 0, 4], [3, 5, 3, 1])
    let row23 : Profile := (70714, 224915254272, [509952, 540000, 1920000, 7680000, 9369600], [7, 0, 0, 0], [3, 5, 2, 1])
    let row24 : Profile := (40883, 304425707520, [706560, 1920000, 8640000, 11489280], [0, 0, 0], [5, 2, 1])
    let row25 : Profile := (-22746, 349378560000, [706560, 1920000, 15360000, 17920000], [0, 0, 0], [5, 2, 0])
    let profiles : List Profile := [row21, row22, row23, row24, row25]
    let descriptors : List Descriptor := [(212917, 152398338048, 509952, 3065856),
        (212353, 152685441024, 509952, 3182592),
        (70714, 224915254272, 509952, 9369600),
        (40883, 304425707520, 706560, 11489280),
        (-22746, 349378560000, 706560, 17920000)]
    change ∀ a ∈ descriptors, ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
        (fun z : ℝ =>
          (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
          (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
            (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z) ((n : ℝ) / (2 : ℝ) ^ d)
    have hPiece21_0 : checked row21 0 = 0 := by
      norm_num [checked, residual, row21, xAt, nAt, abs, max_def, min_def]
    have hPiece21_1 : checked row21 1 = 0 := by
      norm_num [checked, residual, row21, xAt, nAt, abs, max_def, min_def]
    have hPiece21_2 : checked row21 2 = 0 := by
      norm_num [checked, residual, row21, xAt, nAt, abs, max_def, min_def]
    have hPiece21_3 : checked row21 3 = 0 := by
      norm_num [checked, residual, row21, xAt, nAt, abs, max_def, min_def]
    have hPiece22_0 : checked row22 0 = 0 := by
      norm_num [checked, residual, row22, xAt, nAt, abs, max_def, min_def]
    have hPiece22_1 : checked row22 1 = 0 := by
      norm_num [checked, residual, row22, xAt, nAt, abs, max_def, min_def]
    have hPiece22_2 : checked row22 2 = 0 := by
      norm_num [checked, residual, row22, xAt, nAt, abs, max_def, min_def]
    have hPiece22_3 : checked row22 3 = 0 := by
      norm_num [checked, residual, row22, xAt, nAt, abs, max_def, min_def]
    have hPiece23_0 : checked row23 0 = 0 := by
      norm_num [checked, residual, row23, xAt, nAt, abs, max_def, min_def]
    have hPiece23_1 : checked row23 1 = 0 := by
      norm_num [checked, residual, row23, xAt, nAt, abs, max_def, min_def]
    have hPiece23_2 : checked row23 2 = 0 := by
      norm_num [checked, residual, row23, xAt, nAt, abs, max_def, min_def]
    have hPiece23_3 : checked row23 3 = 0 := by
      norm_num [checked, residual, row23, xAt, nAt, abs, max_def, min_def]
    have hPiece24_0 : checked row24 0 = 0 := by
      norm_num [checked, residual, row24, xAt, nAt, abs, max_def, min_def]
    have hPiece24_1 : checked row24 1 = 0 := by
      norm_num [checked, residual, row24, xAt, nAt, abs, max_def, min_def]
    have hPiece24_2 : checked row24 2 = 0 := by
      norm_num [checked, residual, row24, xAt, nAt, abs, max_def, min_def]
    have hPiece25_0 : checked row25 0 = 0 := by
      norm_num [checked, residual, row25, xAt, nAt, abs, max_def, min_def]
    have hPiece25_1 : checked row25 1 = 0 := by
      norm_num [checked, residual, row25, xAt, nAt, abs, max_def, min_def]
    have hPiece25_2 : checked row25 2 = 0 := by
      norm_num [checked, residual, row25, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      change [checked row21 0 + (checked row21 1 + (checked row21 2 + (checked row21 3 + (0)))),
        checked row22 0 + (checked row22 1 + (checked row22 2 + (checked row22 3 + (0)))),
        checked row23 0 + (checked row23 1 + (checked row23 2 + (checked row23 3 + (0)))),
        checked row24 0 + (checked row24 1 + (checked row24 2 + (0))),
        checked row25 0 + (checked row25 1 + (checked row25 2 + (0)))] = List.replicate profiles.length 0
      simp only [hPiece21_0, hPiece21_1, hPiece21_2, hPiece21_3, hPiece22_0, hPiece22_1, hPiece22_2, hPiece22_3,
        hPiece23_0, hPiece23_1, hPiece23_2, hPiece23_3, hPiece24_0, hPiece24_1, hPiece24_2, hPiece25_0, hPiece25_1, hPiece25_2, add_zero]
      rfl
    have hDescriptors : profiles.map descriptor = descriptors := by rfl
    exact long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles descriptors hErrors hDescriptors
theorem long_g_scalar_profile_bounds_26_through_30 : ∀ a ∈ ([(500000, 0, 0, 509952),
          (-171739, 2086955520000, 6266880, 11489280),
          (24844, -381603840000, 6266880, 17920000),
          (260798, -1056768, 0, 3158016),
          (200000, 192000000000, 706560, 3158016)] : List (ℤ × ℤ × ℤ × ℤ)), ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
      (fun z : ℝ =>
        (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
        (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
          (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z) ((n : ℝ) / (2 : ℝ) ^ d) := by
    let Profile := ℤ × ℤ × List ℤ × List ℕ × List ℕ
    let Descriptor := ℤ × ℤ × ℤ × ℤ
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
    let checked (p : Profile) (t : ℕ) : ℤ :=
      residual p.1 p.2.1 (xAt p.2.2.1) (nAt p.2.2.2.1) (nAt p.2.2.2.2) t
    let error (p : Profile) : ℤ := ((List.range (pieces p.2.2.2.1)).map (checked p)).sum
    let descriptor (p : Profile) : Descriptor := (p.1, p.2.1, xAt p.2.2.1 0, xAt p.2.2.1 (pieces p.2.2.2.1))
    let row26 : Profile := (500000, 0, [0, 509952], [0], [5])
    let row27 : Profile := (-171739, 2086955520000, [6266880, 7680000, 11489280], [3, 0], [1, 1])
    let row28 : Profile := (24844, -381603840000, [6266880, 15360000, 17920000], [0, 2], [0, 1])
    let row29 : Profile := (260798, -1056768, [0, 2880000, 3158016], [0, 4], [3, 1])
    let row30 : Profile := (200000, 192000000000, [706560, 1920000, 2880000, 3158016], [0, 0, 4], [5, 3, 1])
    let profiles : List Profile := [row26, row27, row28, row29, row30]
    let descriptors : List Descriptor := [(500000, 0, 0, 509952),
        (-171739, 2086955520000, 6266880, 11489280),
        (24844, -381603840000, 6266880, 17920000),
        (260798, -1056768, 0, 3158016),
        (200000, 192000000000, 706560, 3158016)]
    change ∀ a ∈ descriptors, ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
        (fun z : ℝ =>
          (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
          (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
            (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z) ((n : ℝ) / (2 : ℝ) ^ d)
    have hPiece26_0 : checked row26 0 = 0 := by
      norm_num [checked, residual, row26, xAt, nAt, abs, max_def, min_def]
    have hPiece27_0 : checked row27 0 = 0 := by
      norm_num [checked, residual, row27, xAt, nAt, abs, max_def, min_def]
    have hPiece27_1 : checked row27 1 = 0 := by
      norm_num [checked, residual, row27, xAt, nAt, abs, max_def, min_def]
    have hPiece28_0 : checked row28 0 = 0 := by
      norm_num [checked, residual, row28, xAt, nAt, abs, max_def, min_def]
    have hPiece28_1 : checked row28 1 = 0 := by
      norm_num [checked, residual, row28, xAt, nAt, abs, max_def, min_def]
    have hPiece29_0 : checked row29 0 = 0 := by
      norm_num [checked, residual, row29, xAt, nAt, abs, max_def, min_def]
    have hPiece29_1 : checked row29 1 = 0 := by
      norm_num [checked, residual, row29, xAt, nAt, abs, max_def, min_def]
    have hPiece30_0 : checked row30 0 = 0 := by
      norm_num [checked, residual, row30, xAt, nAt, abs, max_def, min_def]
    have hPiece30_1 : checked row30 1 = 0 := by
      norm_num [checked, residual, row30, xAt, nAt, abs, max_def, min_def]
    have hPiece30_2 : checked row30 2 = 0 := by
      norm_num [checked, residual, row30, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      change [checked row26 0 + (0),
        checked row27 0 + (checked row27 1 + (0)),
        checked row28 0 + (checked row28 1 + (0)),
        checked row29 0 + (checked row29 1 + (0)),
        checked row30 0 + (checked row30 1 + (checked row30 2 + (0)))] = List.replicate profiles.length 0
      simp only [hPiece26_0, hPiece27_0, hPiece27_1, hPiece28_0, hPiece28_1, hPiece29_0, hPiece29_1, hPiece30_0,
        hPiece30_1, hPiece30_2, add_zero]
      rfl
    have hDescriptors : profiles.map descriptor = descriptors := by rfl
    exact long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles descriptors hErrors hDescriptors
end Frankl.Literature


#print axioms Frankl.Literature.long_analytic_table_a_region_zero_fourth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_fourth_trial_score_bound

#print axioms Frankl.Literature.long_analytical_table_b_seventh_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_seventh_trial_compressed_score

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_sixth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_sixth_trial_score_bound

#print axioms Frankl.Literature.long_analytical_table_b_eighth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_eighth_trial_compressed_score

#print axioms Frankl.Literature.long_g_scalar_profile_bounds_21_through_25
#check Frankl.Literature.long_g_scalar_profile_bounds_21_through_25

#print axioms Frankl.Literature.long_g_scalar_profile_bounds_26_through_30
#check Frankl.Literature.long_g_scalar_profile_bounds_26_through_30
