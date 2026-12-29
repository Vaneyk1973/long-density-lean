import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r2_j28 (h c : ℝ) (hh0 : 9 / 32 ≤ h) (hh1 : h ≤ 1 / 3)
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
      (fun i : ℕ => (([0,0,120,900,1380,1716,3462,3462,6726,6954,7212,7434,7434,7434,7434,7434,7434,7434,7434,7434] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([258,984,1914,3492,3492,3492,5472,7974,7974,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,120,900,1380,1716,3462,3462,6726,6954,7212,7434,7434,7434,7434,7434,7434,7434,7434,7434] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([258,984,1914,3492,3492,3492,5472,7974,7974,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([600001,400000,279487,167000,147867,147867,-143379,300000,300000,-100000,-100000,-100000,0,0,0,0,0,0,0,0] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([-264192,0,39384637440,223678464000,292094398464,292094398464,1318575360000,-1536000000000,-1536000000000,1536000000000,1536000000000,1536000000000,0,0,0,0,0,0,0,0] : List ℤ)[i]?).getD 0)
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
    let pf1 : Profile := (400000,0,[0,1007616],[0],[4])
    let pf2 : Profile := (279487,39384637440,[122880,960000,1920000,1959936],[0,0,0],[6,4,3])
    let pf3 : Profile := (167000,223678464000,[921600,960000,2160000,2880000,3575808],[6,0,0,4],[1,4,3,2])
    let pf4 : Profile := (147867,292094398464,[1413120,1920000,2880000,3575808],[0,0,4],[4,3,2])
    let pf5 : Profile := (147867,292094398464,[1757184,1920000,2880000,3575808],[0,0,4],[4,3,2])
    let pf6 : Profile := (-143379,1318575360000,[3545088,3840000,5603328],[4,0],[2,2])
    let pf7 : Profile := (300000,-1536000000000,[3545088,7680000,8165376],[0,3],[1,2])
    let pf8 : Profile := (300000,-1536000000000,[6887424,7680000,8165376],[0,3],[1,2])
    let pf9 : Profile := (-100000,1536000000000,[6887424,15360000,20480000],[0,0],[2,0])
    let pf10 : Profile := (-100000,1536000000000,[7120896,15360000,20480000],[0,0],[2,0])
    let pf11 : Profile := (-100000,1536000000000,[7385088,15360000,20480000],[0,0],[2,0])
    let pf12 : Profile := (0,0,[7612416,20480000],[0],[0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8, pf9, pf10, pf11, pf12]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(600001,-264192,0,264192),(400000,0,0,1007616),(279487,39384637440,122880,1959936),(167000,223678464000,921600,3575808),(147867,292094398464,1413120,3575808),(147867,292094398464,1757184,3575808),(-143379,1318575360000,3545088,5603328),(300000,-1536000000000,3545088,8165376),(300000,-1536000000000,6887424,8165376),(-100000,1536000000000,6887424,20480000),(-100000,1536000000000,7120896,20480000),(-100000,1536000000000,7385088,20480000),(0,0,7612416,20480000)]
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
    let pairs : List (ℕ × ℕ) := [(0,1471260510720),(1,497544727680),(3,420243183360),(6,183685582080),(9,282359645568),(10,92420328000),(12,135359864640)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1471260510720),(1,2,497544727680),(3,4,420243183360),(6,7,183685582080),(9,10,282359645568),(10,12,92420328000),(12,16,135359864640)]
    let W : ℤ := 11531520000000
    let kappa : ℤ := 14156093952000000000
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
      have he : entry = (0,1471260510720) ∨ entry = (1,497544727680) ∨ entry = (3,420243183360) ∨ entry = (6,183685582080) ∨ entry = (9,282359645568) ∨ entry = (10,92420328000) ∨ entry = (12,135359864640) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 1 (by norm_num) ⟨3, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 3 (by norm_num) ⟨7, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 6 (by norm_num) ⟨11, by norm_num, rfl⟩⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(5407913871360,20120518978560,-1471260510720),(257157001221120,-28081234621440,-2466349966080),(99179282442240,40678497699840,-2466349966080),(1808625276057600,-429845710694400,-4147322699520),(983209914086400,-233534382681600,-4147322699520),(2206763319720960,-584855562170880,-4147322699520),(-72737876090880,-522913656545280,-5433121774080),(10660445953597440,-2321796089733120,-5433121774080),(7098536641996800,-1639216407628800,-5433121774080),(2562711037286400,-1478741699635200,-8256718229760),(4689376188456960,-2954644016163840,-9365762165760),(1086380624609280,-2656803609427968,-9365762165760),(21033492480000000,-7411182514864128,-11531520000000),(13837824000000000,-8178837572505600,-11531520000000),(6918912000000000,-2927233916006400,-11531520000000),(5535129600000000,-1801910518087680,-11531520000000),(7380172800000000,0,-11531520000000),(19188449280000000,0,-11531520000000),(47233105920000000,0,-11531520000000),(112178626560000000,0,-11531520000000)]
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
    let inputs : List Entry := [(5407913871360,20120518978560,-1471260510720,11531520,600001,0),(257157001221120,-28081234621440,-2466349966080,3843840,400000,0),(99179282442240,40678497699840,-2466349966080,1921920,279487,0),(1808625276057600,-429845710694400,-4147322699520,1153152,167000,0),(983209914086400,-233534382681600,-4147322699520,768768,147867,0),(2206763319720960,-584855562170880,-4147322699520,549120,147867,0),(-72737876090880,-522913656545280,-5433121774080,411840,-143379,0),(10660445953597440,-2321796089733120,-5433121774080,320320,300000,0),(7098536641996800,-1639216407628800,-5433121774080,256256,300000,0),(2562711037286400,-1478741699635200,-8256718229760,384384,-100000,0),(4689376188456960,-2954644016163840,-9365762165760,274560,-100000,0),(1086380624609280,-2656803609427968,-9365762165760,205920,-100000,0),(21033492480000000,-7411182514864128,-11531520000000,160160,0,0),(13837824000000000,-8178837572505600,-11531520000000,128128,0,0),(6918912000000000,-2927233916006400,-11531520000000,192192,0,0),(5535129600000000,-1801910518087680,-11531520000000,240240,0,0),(7380172800000000,0,-11531520000000,360360,0,0),(19188449280000000,0,-11531520000000,180180,0,0),(47233105920000000,0,-11531520000000,90090,0,0),(112178626560000000,0,-11531520000000,45045,0,83489095887120293126838681600000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,3,5,7,12,15,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [184416578200795192933692211200000,7211624114780085925781176320000000000,-7211655069796573053617130858086400000,18531937396643224428518980976640000000,-2636673968814439290407171118858240000,575952425518733816647834297958400000,-19166697797886236124669542400000,6264467917927099996538142720000000000,-2856169656524278939231715328000000000,3023757951320389404170649600000000000,183452707613130514224906240000000000,-3207216154692404766899699712000000000,3333555749743920121487818752000000000,-3333547506105592848731602944000000000,-6182728745454567161856000000000,2722052810514767132774891520000000000,35421883437500124364800000000000000000,23024224234375080837120000000000000000,14168753375000049745920000000000000000,-75076398570714013590198681600000000000]
    have hFixed0 : Cfix 27 = -90447811041703999846580122305240760320000 := by rfl
    have hLiteral0 : inputs.map (coeff 8736) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 8736) = row0 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 6).map (discrepancy row0 G0)).sum +
        max 0 (-90447811041703999846580122305240760320000 + ((List.range 6).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 6).map (discrepancy row0 G0) = List.replicate 6 0 := by rfl
      have hs : (List.range 6).map (support row0 G0) = [39593082922126178100621764198400000,55506259889978117702286440023373905920000,2011158939802708268997690022428672000000,27177726513244747328989408788480000000000,41218191636363781079040000000000000,5210305733520169808324198400000000000000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,3,5,6,7,9,10,11,12,13,14,15,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [59932396813655986972342271292211200000,-2082207937396512361052897280000000000,-3845892035747874367872388458086400000,5728289310447906748155706736640000000,-5728317709285036003629151278858240000,-3374357468857585969036338502041600000,-1986731797632610056309007869542400000,928168307500287396434411520000000000,-5267365000643311722087579648000000000,-1870320671015829798943457280000000000,-4805710534713019758658191360000000000,-5730723249360664709082120192000000000,-924816738450914133638381568000000000,-6341200275952238649780731904000000000,-2422016891975440826835664896000000000,392503664706577135640248320000000000,35421883437500124364800000000000000000,23024224234375080837120000000000000000,14168753375000049745920000000000000000,-75076398570714013590198681600000000000]
    have hFixed1 : Cfix 32 = 205047296649980631374790757694759239680000 := by rfl
    have hLiteral1 : inputs.map (coeff 10976) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 10976) = row1 := by
      change (List.range 20).map (coeff 10976 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 12).map (discrepancy row1 G1)).sum +
        max 0 (205047296649980631374790757694759239680000 + ((List.range 12).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 12).map (discrepancy row1 G1) = List.replicate 12 0 := by rfl
      have hs : (List.range 12).map (support row1 G1) = [13933108584851992862801582272964198400000,-39190395238372553353468261171200000,-5790397416559617522866356869503385600000,-6878065483404096014941785244355788800000,-29185436958079981614343208828928000000000,-13006209946244080421852801925120000000000,-34658784376350298499442876088320000000000,-42602196635747181447316481507328000000000,-6875087633644095669467728576512000000000,-47140482851428942122469960974336000000000,-18005273574945427106696332836864000000000,-15381197708788637320944833003520000000000] := by rfl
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
      6 12 G0 G1 row0 row1 (-90447811041703999846580122305240760320000) (205047296649980631374790757694759239680000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r2_j28
#check Frankl.Literature.long_auto_a_r2_j28
