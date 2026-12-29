import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r1_j17 (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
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
      (fun i : ℕ => (([0,0,678,3870,4314,4506,4566,4566,13074,13074,13074,13128,13128,13128,13128,13128,13128,13128,13128,13128] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([528,582,2442,5700,5832,6264,7908,15264,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,678,3870,4314,4506,4566,4566,13074,13074,13074,13128,13128,13128,13128,13128,13128,13128,13128,13128] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([528,582,2442,5700,5832,6264,7908,15264,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([499999,506953,200000,72649,13959,0,-63906,-6432,-195469,-9143,2269,-147116,100000,100000,100000,100000,100000,100000,0,0] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([0,-3337440000,192000000000,541540730880,879596160000,960000000000,1258797871104,98795520000,3002403840000,140436480000,-34851840000,2259701760000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,0,0] : List ℤ)[i]?).getD 0)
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
    let pf0 : Profile := (499999,0,[0,540672],[0],[5])
    let pf1 : Profile := (506953,-3337440000,[0,480000,595968],[0,7],[5,1])
    let pf2 : Profile := (200000,192000000000,[694272,1920000,2500608],[0,0],[5,3])
    let pf3 : Profile := (72649,541540730880,[3962880,4320000,5760000,5836800],[4,0,3],[3,2,1])
    let pf4 : Profile := (13959,879596160000,[4417536,5120000,5760000,5971968],[4,0,3],[1,2,1])
    let pf5 : Profile := (0,960000000000,[4614144,5120000,5760000,6414336],[4,0,3],[1,2,1])
    let pf6 : Profile := (-63906,1258797871104,[4675584,5120000,7680000,8097792],[4,0,0],[1,2,1])
    let pf7 : Profile := (-6432,98795520000,[4675584,15360000,15630336],[0,0],[1,0])
    let pf8 : Profile := (-195469,3002403840000,[13387776,15360000,17280000],[0,0],[1,0])
    let pf9 : Profile := (-9143,140436480000,[13387776,15360000,17280000],[0,0],[1,0])
    let pf10 : Profile := (2269,-34851840000,[13387776,15360000,17280000],[0,2],[0,1])
    let pf11 : Profile := (-147116,2259701760000,[13387776,15360000,17280000],[0,0],[1,0])
    let pf12 : Profile := (100000,-1536000000000,[13443072,15360000,17280000],[0,2],[0,1])
    let pf13 : Profile := (0,0,[13443072,17280000],[0],[0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10, pf11, pf12, pf13]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(499999,0,0,540672),(506953,-3337440000,0,595968),(200000,192000000000,694272,2500608),(72649,541540730880,3962880,5836800),(13959,879596160000,4417536,5971968),(0,960000000000,4614144,6414336),(-63906,1258797871104,4675584,8097792),(-6432,98795520000,4675584,15630336),(-195469,3002403840000,13387776,17280000),(-9143,140436480000,13387776,17280000),(2269,-34851840000,13387776,17280000),(-147116,2259701760000,13387776,17280000),(100000,-1536000000000,13443072,17280000),(0,0,13443072,17280000)]
    have hTest0 : error pf0 = 0 := by
      change piece pf0 0 + (0) = 0
      norm_num [piece, pf0, residual, xAt, nAt, abs, max_def, min_def]
    have hTest1 : error pf1 = 0 := by
      change piece pf1 0 + (piece pf1 1 + (0)) = 0
      norm_num [piece, pf1, residual, xAt, nAt, abs, max_def, min_def]
    have hTest2 : error pf2 = 0 := by
      change piece pf2 0 + (piece pf2 1 + (0)) = 0
      norm_num [piece, pf2, residual, xAt, nAt, abs, max_def, min_def]
    have hTest3 : error pf3 = 0 := by
      change piece pf3 0 + (piece pf3 1 + (piece pf3 2 + (0))) = 0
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
      change piece pf7 0 + (piece pf7 1 + (0)) = 0
      norm_num [piece, pf7, residual, xAt, nAt, abs, max_def, min_def]
    have hTest8 : error pf8 = 0 := by
      change piece pf8 0 + (piece pf8 1 + (0)) = 0
      norm_num [piece, pf8, residual, xAt, nAt, abs, max_def, min_def]
    have hTest9 : error pf9 = 0 := by
      change piece pf9 0 + (piece pf9 1 + (0)) = 0
      norm_num [piece, pf9, residual, xAt, nAt, abs, max_def, min_def]
    have hTest10 : error pf10 = 0 := by
      change piece pf10 0 + (piece pf10 1 + (0)) = 0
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
    let idx := (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,9,10,11,12,12,12,12,12,12,13,13] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,17280000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
      max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 16875 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 20).map check = (List.range 20).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 16875
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 17280000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,1504113811200),(2,382992529920),(4,1109293016832),(7,416496880800)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1504113811200),(2,3,382992529920),(4,5,1109293016832),(7,8,416496880800)]
    let W : ℤ := 11531531531520
    let kappa : ℤ := 15840849024000000000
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
      have he : entry = (0,1504113811200) ∨ entry = (2,382992529920) ∨ entry = (4,1109293016832) ∨ entry = (7,416496880800) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 2 (by norm_num) ⟨5, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 4 (by norm_num) ⟨9, by norm_num, rfl⟩⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(5013697328640,20054835440640,-1504113811200),(291797848742400,-20054835440640,-1504113811200),(85734175887360,52643879608320,-2653091400960),(1987935338188800,-447055812403200,-2653091400960),(253809562406400,-614914267968000,-8199556485120),(1185603657638400,-1014049465228800,-8199556485120),(-1002258186209280,-1144692089468928,-8199556485120),(8025945945937920,-4093071492077568,-11531531531520),(3805405405401600,-4391880552259200,-11531531531520),(1383783783782400,-1032912264384000,-11531531531520),(3597837837834240,-1765946774592000,-11531531531520),(-369009009008640,-2665580037120000,-11531531531520),(21033513513492480,0,-11531531531520),(13837837837824000,0,-11531531531520),(6918918918912000,0,-11531531531520),(5535135135129600,0,-11531531531520),(7380180180172800,0,-11531531531520),(19188468468449280,0,-11531531531520),(47233153153105920,0,-11531531531520),(112178738738626560,0,-11531531531520)]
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
    let inputs : List Entry := [(5013697328640,20054835440640,-1504113811200,11531520,499999,0),(291797848742400,-20054835440640,-1504113811200,3843840,506953,0),(85734175887360,52643879608320,-2653091400960,1921920,200000,0),(1987935338188800,-447055812403200,-2653091400960,1153152,72649,0),(253809562406400,-614914267968000,-8199556485120,768768,13959,0),(1185603657638400,-1014049465228800,-8199556485120,549120,0,0),(-1002258186209280,-1144692089468928,-8199556485120,411840,-63906,0),(8025945945937920,-4093071492077568,-11531531531520,320320,-6432,0),(3805405405401600,-4391880552259200,-11531531531520,256256,-195469,0),(1383783783782400,-1032912264384000,-11531531531520,384384,-9143,0),(3597837837834240,-1765946774592000,-11531531531520,274560,2269,0),(-369009009008640,-2665580037120000,-11531531531520,205920,-147116,0),(21033513513492480,0,-11531531531520,160160,100000,0),(13837837837824000,0,-11531531531520,128128,100000,0),(6918918918912000,0,-11531531531520,192192,100000,0),(5535135135129600,0,-11531531531520,240240,100000,0),(7380180180172800,0,-11531531531520,360360,100000,0),(19188468468449280,0,-11531531531520,180180,100000,0),(47233153153105920,0,-11531531531520,90090,0,0),(112178738738626560,0,-11531531531520,45045,0,93425359253940328012657459200000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,2,3,7,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [216844269152350761331458048000000,62491830715252567334067741130752000000,-88161132111111420641280000000000,48075360034712075253644523303075840000,-23569827696045851879822796395642880000,-9389316072704874235350220800000000000,-15116248682768244638251986871910400000,45177906267559664790641049600000,2688204000098688374002672006594560000,-2688181755633079243764078760427520000,23334494872907462878848614400000,-32127110443500827082699571200000,15218305880327752504930467840000000000,4617968680927042139427176448000000000,3778338011667579932258598912000000000,4722922514584474915323248640000000000,24795343201568493305447055360000000000,17710959429691780932462182400000000000,14168767543753424745969745920000000000,-85012653524836732069737922560000000000]
    have hFixed0 : Cfix 24 = -37061709203198164530054435474663014400000 := by rfl
    have hLiteral0 : inputs.map (coeff 7392) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 7392) = row0 := by
      change (List.range 20).map (coeff 7392 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 5).map (discrepancy row0 G0)).sum +
        max 0 (-37061709203198164530054435474663014400000 + ((List.range 5).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 5).map (discrepancy row0 G0) = List.replicate 5 0 := by rfl
      have hs : (List.range 5).map (support row0 G0) = [114493774112441201983009849344000000,36370245476276994188427425338097664000000,-59773247571333543194787840000000000,-148015140284851997675170603991040000,158248606029879987604454910197760000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,1,2,3,6,7,8,9,10,11,12,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [35842154872735460008537828098048000000,58509393156534088705425908170752000000,2613383338165029377503395840000000000,40085592793366010838258546471075840000,-28454151346361464988081530475642880000,-13498853430282348981229977600000000000,-17725674775447264189451841463910400000,-5644340883007438677299450766950400000,-1187921894048293360620019321405440000,-4739312321485540990655076520427520000,-1789145855600263244367649151385600000,-1519138043228955327853002699571200000,15218305880327752504930467840000000000,4617968680927042139427176448000000000,3778338011667579932258598912000000000,4722922514584474915323248640000000000,24795343201568493305447055360000000000,17710959429691780932462182400000000000,14168767543753424745969745920000000000,-85012653524836732069737922560000000000]
    have hFixed1 : Cfix 27 = 158865869979610006273907420525336985600000 := by rfl
    have hLiteral1 : inputs.map (coeff 8736) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 8736) = row1 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 11).map (discrepancy row1 G1)).sum +
        max 0 (158865869979610006273907420525336985600000 + ((List.range 11).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 11).map (discrepancy row1 G1) = List.replicate 11 0 := by rfl
      have hs : (List.range 11).map (support row1 G1) = [18924657772804322884507973235769344000000,34052466817102839626557878555377664000000,6381882111799001739863292641280000000000,-8414558396649780908524644990179082240000,-80935431024692208289037108124214886400000,-25772060471811965000549292201895526400000,-15530890842787387396746132608054722560000,-61961769291101962911824470428069396480000,-23391292916117841656862645005215334400000,-19943244231509725544054219439970713600000,-633587686858220974500741120000000000] := by rfl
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
      5 11 G0 G1 row0 row1 (-37061709203198164530054435474663014400000) (158865869979610006273907420525336985600000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r1_j17
#check Frankl.Literature.long_auto_a_r1_j17
