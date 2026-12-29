import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r2_j27 (h c : ℝ) (hh0 : 9 / 32 ≤ h) (hh1 : h ≤ 1 / 3)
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
      (fun i : ℕ => (([0,0,120,900,1380,1716,1794,1794,6726,6954,7212,7434,7434,7434,7434,7434,7434,7434,7434,7434] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([258,984,1914,3462,3462,3462,3462,7974,7974,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,120,900,1380,1716,1794,1794,6726,6954,7212,7434,7434,7434,7434,7434,7434,7434,7434,7434] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([258,984,1914,3462,3462,3462,3462,7974,7974,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([600000,400000,279487,171360,154442,154442,154442,299999,299999,-100000,-100000,-100000,0,0,0,0,0,0,0,0] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([0,0,39384637440,219494400000,279471360000,279471360000,279471360000,-1535992320000,-1535992320000,1536000000000,1536000000000,1536000000000,0,0,0,0,0,0,0,0] : List ℤ)[i]?).getD 0)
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
    let pf0 : Profile := (600000,0,[0,264192],[0],[6])
    let pf1 : Profile := (400000,0,[0,1007616],[0],[4])
    let pf2 : Profile := (279487,39384637440,[122880,960000,1920000,1959936],[0,0,0],[6,4,3])
    let pf3 : Profile := (171360,219494400000,[921600,960000,2160000,2880000,3545088],[6,0,0,4],[1,4,3,2])
    let pf4 : Profile := (154442,279471360000,[1413120,1920000,2880000,3545088],[0,0,4],[4,3,2])
    let pf5 : Profile := (154442,279471360000,[1757184,1920000,2880000,3545088],[0,0,4],[4,3,2])
    let pf6 : Profile := (154442,279471360000,[1837056,1920000,2880000,3545088],[0,0,4],[4,3,2])
    let pf7 : Profile := (299999,-1535992320000,[1837056,7680000,8165376],[0,3],[1,2])
    let pf8 : Profile := (299999,-1535992320000,[6887424,7680000,8165376],[0,3],[1,2])
    let pf9 : Profile := (-100000,1536000000000,[6887424,15360000,20480000],[0,0],[2,0])
    let pf10 : Profile := (-100000,1536000000000,[7120896,15360000,20480000],[0,0],[2,0])
    let pf11 : Profile := (-100000,1536000000000,[7385088,15360000,20480000],[0,0],[2,0])
    let pf12 : Profile := (0,0,[7612416,20480000],[0],[0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10, pf11, pf12]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(600000,0,0,264192),(400000,0,0,1007616),(279487,39384637440,122880,1959936),(171360,219494400000,921600,3545088),(154442,279471360000,1413120,3545088),(154442,279471360000,1757184,3545088),(154442,279471360000,1837056,3545088),(299999,-1535992320000,1837056,8165376),(299999,-1535992320000,6887424,8165376),(-100000,1536000000000,6887424,20480000),(-100000,1536000000000,7120896,20480000),(-100000,1536000000000,7385088,20480000),(0,0,7612416,20480000)]
    have hTest0 : error pf0 = 0 := by
      change piece pf0 0 + (0) = 0
      norm_num [piece, pf0, residual, xAt, nAt, abs, max_def, min_def]
    have hTest1 : error pf1 = 0 := by
      change piece pf1 0 + (0) = 0
      norm_num [piece, pf1, residual, xAt, nAt, abs, max_def, min_def]
    have hTest2 : error pf2 = 0 := by
      change piece pf2 0 + (piece pf2 1 + (piece pf2 2 + (0))) = 0
      norm_num [piece, pf2, residual, xAt, nAt, abs, max_def, min_def]
    have hTest3 : error pf3 = 0 := by
      change piece pf3 0 + (piece pf3 1 + (piece pf3 2 + (piece pf3 3 + (0)))) = 0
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
      change piece pf12 0 + (0) = 0
      norm_num [piece, pf12, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8, hTest9, hTest10, hTest11, hTest12] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,9,10,11,12,12,12,12,12,12,12,12] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,20480000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
      max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 20000 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 20).map check = (List.range 20).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 20000
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 20480000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,1582920218880),(1,453978645120),(3,404906261760),(7,3067384320),(8,324522598400),(9,113339850624),(10,43979295360),(12,175915499760)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1582920218880),(1,2,453978645120),(3,4,404906261760),(7,8,3067384320),(8,9,324522598400),(9,10,113339850624),(10,12,43979295360),(12,16,175915499760)]
    let W : ℤ := 11531543063040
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
      have he : entry = (0,1582920218880) ∨ entry = (1,453978645120) ∨ entry = (3,404906261760) ∨ entry = (7,3067384320) ∨ entry = (8,324522598400) ∨ entry = (9,113339850624) ∨ entry = (10,43979295360) ∨ entry = (12,175915499760) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 1 (by norm_num) ⟨3, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 3 (by norm_num) ⟨7, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 7 (by norm_num) ⟨12, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 8 (by norm_num) ⟨13, by norm_num, rfl⟩⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(4068043499520,19897245688320,-1582920218880),(256274701562880,-27160904010240,-2490877509120),(97413852856320,43270691143680,-2490877509120),(1813048305868800,-426411624038400,-4110502556160),(989840999347200,-228074784537600,-4110502556160),(2216048499624960,-575151672775680,-4110502556160),(371665686712320,-288347041382400,-4110502556160),(11221242590638080,-2082995469434880,-4135041630720),(6222340156032000,-2057099088844800,-7055745016320),(2587049002137600,-1449090317875200,-8189143522560),(5016424025733120,-2739036619038720,-8716895066880),(1522434075402240,-3376627189039104,-8716895066880),(21033534546984960,-8898801326198784,-11531543063040),(13837851675648000,-5854474693267200,-11531543063040),(6918925837824000,-2927238759244800,-11531543063040),(5535140670259200,-2341787132805120,-11531543063040),(7380187560345600,0,-11531543063040),(19188487656898560,0,-11531543063040),(47233200386211840,0,-11531543063040),(112178850917253120,0,-11531543063040)]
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
    let inputs : List Entry := [(4068043499520,19897245688320,-1582920218880,11531520,600000,0),(256274701562880,-27160904010240,-2490877509120,3843840,400000,0),(97413852856320,43270691143680,-2490877509120,1921920,279487,0),(1813048305868800,-426411624038400,-4110502556160,1153152,171360,0),(989840999347200,-228074784537600,-4110502556160,768768,154442,0),(2216048499624960,-575151672775680,-4110502556160,549120,154442,0),(371665686712320,-288347041382400,-4110502556160,411840,154442,0),(11221242590638080,-2082995469434880,-4135041630720,320320,299999,0),(6222340156032000,-2057099088844800,-7055745016320,256256,299999,0),(2587049002137600,-1449090317875200,-8189143522560,384384,-100000,0),(5016424025733120,-2739036619038720,-8716895066880,274560,-100000,0),(1522434075402240,-3376627189039104,-8716895066880,205920,-100000,0),(21033534546984960,-8898801326198784,-11531543063040,160160,0,0),(13837851675648000,-5854474693267200,-11531543063040,128128,0,0),(6918925837824000,-2927238759244800,-11531543063040,192192,0,0),(5535140670259200,-2341787132805120,-11531543063040,240240,0,0),(7380187560345600,0,-11531543063040,360360,0,0),(19188487656898560,0,-11531543063040,180180,0,0),(47233200386211840,0,-11531543063040,90090,0,0),(112178850917253120,0,-11531543063040,45045,0,81027813400842284485375426560000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,3,7,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-28934511037661192496988815360000000000,6953348636087095119996518400000000000,-6953119779394263225556648171929600000,18801084417987374548028740966809600000,-2634233462314147499757843429457920000,631990377479479225703619310387200000,-8628488884886998296743001037209600000,13721599254233524610138217696460800000,-10569904081752721165603341242204160000,3472967695830663035199946752000000000,2058960483980519734939484160000000000,-5531973662940703729895079936000000000,3924633370314267426816000000000,1456630537766559547392000000000,-2919621907575767826432000000000,15886178026515207290880000000000,35421954281266999365048729600000000000,23024270282823549587281674240000000000,14168781712506799746019491840000000000,-72615099259041372136176353280000000000]
    have hFixed0 : Cfix 27 = -54416182049645271780051643319451648000000 := by rfl
    have hLiteral0 : inputs.map (coeff 8736) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 8736) = row0 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 4).map (discrepancy row0 G0)).sum +
        max 0 (-54416182049645271780051643319451648000000 + ((List.range 4).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 4).map (discrepancy row0 G0) = List.replicate 4 0 := by rfl
      have hs : (List.range 4).map (support row0 G0) = [0,225194985746584128832304421273600000,28285760175895881017175507736052367360000,25130659486395379100005968469410447360000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,3,6,7,9,10,11,12,13,14,15,16,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [30332645837363864072450211840000000000,-2035888612895226003141427200000000000,-3372877121865900487119323371929600000,6099726144036299651043284326809600000,-5653600340450535205009929189457920000,-3252776205400399733420041489612800000,-9724009535450638506708057037209600000,8934147004994944389690268896460800000,-13595781398701400700671787962204160000,-1322976009751571536048816128000000000,-2566131657182350439759216640000000000,-8739189520880821772407013376000000000,-5113135668055683739517190144000000000,-2152899474718790592787120128000000000,-2422017636192789816737267712000000000,-3027497500380342700128337920000000000,35421954281266999365048729600000000000,23024270282823549587281674240000000000,14168781712506799746019491840000000000,-72615099259041372136176353280000000000]
    have hFixed1 : Cfix 32 = 233387487055786671304176964680548352000000 := by rfl
    have hLiteral1 : inputs.map (coeff 10976) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 10976) = row1 := by
      change (List.range 20).map (coeff 10976 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 12).map (discrepancy row1 G1)).sum +
        max 0 (233387487055786671304176964680548352000000 + ((List.range 12).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 12).map (discrepancy row1 G1) = List.replicate 12 0 := by rfl
      have hs : (List.range 12).map (support row1 G1) = [6430361066471506296204881007162163200000,-4816212089513914153155553780480081920000,-17444873106598445481034254324754022400000,-31354152932069625147661697236189839360000,-9199975171812428461683467354112000000000,-18506941511599111371543470407680000000000,-64967134898228029056073737437184000000000,-38011050556325952919570791530496000000000,-16004654695059489266779451031552000000000,-18005279107457199497624848171008000000000,-22506416417827467632754064097280000000000,-691231488870236801885798400000000000] := by rfl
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
      4 12 G0 G1 row0 row1 (-54416182049645271780051643319451648000000) (233387487055786671304176964680548352000000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r2_j27
#check Frankl.Literature.long_auto_a_r2_j27
