import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_auto_a_r3_j08 (h c : ℝ) (hh0 : 9 / 32 ≤ h) (hh1 : h ≤ 1 / 3)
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
      (fun i : ℕ => (([0,0,0,3750,3750,3750,3750,3750,16224,16224,16224,16224,16224,16224,16224,16224,16224,16224,16224,16224] : List ℤ)[i]?).getD 0)
      (fun i : ℕ => (([978,3324,4026,7908,8040,8958,11658,16098,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0) := by
    intro hData hY hLift hRaw hBox
    let P := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[i]?).getD 0)
    let p := (fun i : ℕ => (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[i]?).getD 0)
    let k := (fun i : ℕ => (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[i]?).getD 0)
    let D (q : ℕ) : ℕ := 2 ^ k q
    let g := (fun i : ℕ => (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[i]?).getD 0)
    let J := (fun i : ℕ => (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[i]?).getD 0)
    let l := (fun i : ℕ => (([0,0,0,3750,3750,3750,3750,3750,16224,16224,16224,16224,16224,16224,16224,16224,16224,16224,16224,16224] : List ℤ)[i]?).getD 0)
    let r := (fun i : ℕ => (([978,3324,4026,7908,8040,8958,11658,16098,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000,20000] : List ℤ)[i]?).getD 0)
    let m := (fun i : ℕ => (([400001,241020,200001,0,0,0,0,-21534,-96912,-96912,-96912,-96912,-96912,-96912,-96912,-96912,-96912,-96912,-96912,-96912] : List ℤ)[i]?).getD 0)
    let b := (fun i : ℕ => (([-960000,-491520,-3840000,768000000000,768000000000,768000000000,768000000000,330762240000,1860710400000,1860710400000,1860710400000,1860710400000,1860710400000,1860710400000,1860710400000,1860710400000,1860710400000,1860710400000,1860710400000,1860710400000] : List ℤ)[i]?).getD 0)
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
    let pf0 : Profile := (400001,-960000,[0,960000,1001472],[0,6],[4,1])
    let pf1 : Profile := (241020,-491520,[0,2880000,3403776],[0,4],[3,2])
    let pf2 : Profile := (200001,-3840000,[0,3840000,4122624],[0,4],[2,1])
    let pf3 : Profile := (0,768000000000,[3840000,7680000,8097792],[0,0],[2,1])
    let pf4 : Profile := (0,768000000000,[3840000,7680000,8232960],[0,0],[2,1])
    let pf5 : Profile := (0,768000000000,[3840000,7680000,9172992],[0,0],[2,1])
    let pf6 : Profile := (0,768000000000,[3840000,7680000,11520000,11937792],[0,0,2],[2,1,1])
    let pf7 : Profile := (-21534,330762240000,[3840000,15360000,16484352],[0,0],[1,0])
    let pf8 : Profile := (-96912,1860710400000,[16613376,19200000,20480000],[2,0],[2,0])
    let profiles := [pf0, pf1, pf2, pf3, pf4, pf5, pf6, pf7, pf8]
    let ds : List (ℤ × ℤ × ℤ × ℤ) := [(400001,-960000,0,1001472),(241020,-491520,0,3403776),(200001,-3840000,0,4122624),(0,768000000000,3840000,8097792),(0,768000000000,3840000,8232960),(0,768000000000,3840000,9172992),(0,768000000000,3840000,11937792),(-21534,330762240000,3840000,16484352),(-96912,1860710400000,16613376,20480000)]
    have hTest0 : error pf0 = 0 := by
      change piece pf0 0 + (piece pf0 1 + (0)) = 0
      norm_num [piece, pf0, residual, xAt, nAt, abs, max_def, min_def]
    have hTest1 : error pf1 = 0 := by
      change piece pf1 0 + (piece pf1 1 + (0)) = 0
      norm_num [piece, pf1, residual, xAt, nAt, abs, max_def, min_def]
    have hTest2 : error pf2 = 0 := by
      change piece pf2 0 + (piece pf2 1 + (0)) = 0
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
      change piece pf6 0 + (piece pf6 1 + (piece pf6 2 + (0))) = 0
      norm_num [piece, pf6, residual, xAt, nAt, abs, max_def, min_def]
    have hTest7 : error pf7 = 0 := by
      change piece pf7 0 + (piece pf7 1 + (0)) = 0
      norm_num [piece, pf7, residual, xAt, nAt, abs, max_def, min_def]
    have hTest8 : error pf8 = 0 := by
      change piece pf8 0 + (piece pf8 1 + (0)) = 0
      norm_num [piece, pf8, residual, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6, hTest7, hTest8] <;> rfl
    have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
    have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles ds hErrors hDescriptors
    let idx := (fun i : ℕ => (([0,1,2,3,4,5,6,7,8,8,8,8,8,8,8,8,8,8,8,8] : List ℕ)[i]?).getD 0)
    let chosen (q : ℕ) := (ds[idx q]?).getD (0,0,0,20480000)
    let check (q : ℕ) : ℤ × ℤ × ℤ :=
      ((chosen q).1, (chosen q).2.1, max 0 ((chosen q).2.2.1 - 1024 * l (if q < 9 then q else q - 1)) +
      max 0 (1024 * (if q < 9 then r q else if q + 1 = 20 then 20000 else r (q + 1)) - (chosen q).2.2.2))
    have hCheck : (List.range 20).map check = (List.range 20).map (fun q => (m q, b q, (0 : ℤ))) := by rfl
    have hU : ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_lookup d 20 9 (by norm_num) P hSingleton h 20000
        (hh1.trans (by norm_num)) (hh1.trans (by norm_num)) Y U hLift l r m b ds idx 0 20480000 hBox hScalar hCheck
    let pairs : List (ℕ × ℕ) := [(0,1917887811840),(1,613695962880),(3,619493434560),(7,738531874080)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1917887811840),(1,2,613695962880),(3,4,619493434560),(7,8,738531874080)]
    let W : ℤ := 11531508468480
    let kappa : ℤ := 28913556672000000000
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
      have he : entry = (0,1917887811840) ∨ entry = (1,613695962880) ∨ entry = (3,619493434560) ∨ entry = (7,738531874080) := by simpa [pairs] using hEntry
      rcases he with rfl | rfl | rfl | rfl
      · exact ⟨by norm_num, hRaw 0 (by norm_num) ⟨1, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 1 (by norm_num) ⟨3, by norm_num, rfl⟩⟩
      · exact ⟨by norm_num, hRaw 3 (by norm_num) ⟨7, by norm_num, rfl⟩⟩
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
    let results : List (ℤ × ℤ × ℤ) := [(48363194880,19227241313280,-1917887811840),(232715183500800,-29046376719360,-3145279737600),(50296062136320,27813288222720,-3145279737600),(1631511276595200,-434568098764800,-5623253475840),(717540644620800,-294490055059200,-5623253475840),(1834825512199680,-673026936341760,-5623253475840),(-136623880673280,-571858316789760,-5623253475840),(8025929894062080,-2883228436408320,-11531508468480),(3805397794598400,-2673485384169600,-11531508468480),(1383781016217600,-1831559047718400,-11531508468480),(3597830642165760,-3131375146099200,-11531508468480),(-369008270991360,-4726603994112000,-11531508468480),(21033471446507520,0,-11531508468480),(13837810162176000,0,-11531508468480),(6918905081088000,0,-11531508468480),(5535124064870400,0,-11531508468480),(7380165419827200,0,-11531508468480),(19188430091550720,0,-11531508468480),(47233058686894080,0,-11531508468480),(112178514381373440,0,-11531508468480)]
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
    let inputs : List Entry := [(48363194880,19227241313280,-1917887811840,11531520,400001,0),(232715183500800,-29046376719360,-3145279737600,3843840,241020,0),(50296062136320,27813288222720,-3145279737600,1921920,200001,0),(1631511276595200,-434568098764800,-5623253475840,1153152,0,0),(717540644620800,-294490055059200,-5623253475840,768768,0,0),(1834825512199680,-673026936341760,-5623253475840,549120,0,0),(-136623880673280,-571858316789760,-5623253475840,411840,0,0),(8025929894062080,-2883228436408320,-11531508468480,320320,-21534,0),(3805397794598400,-2673485384169600,-11531508468480,256256,-96912,0),(1383781016217600,-1831559047718400,-11531508468480,384384,-96912,0),(3597830642165760,-3131375146099200,-11531508468480,274560,-96912,0),(-369008270991360,-4726603994112000,-11531508468480,205920,-96912,0),(21033471446507520,0,-11531508468480,160160,-96912,0),(13837810162176000,0,-11531508468480,128128,-96912,0),(6918905081088000,0,-11531508468480,192192,-96912,0),(5535124064870400,0,-11531508468480,240240,-96912,0),(7380165419827200,0,-11531508468480,360360,-96912,0),(19188430091550720,0,-11531508468480,180180,-96912,0),(47233058686894080,0,-11531508468480,90090,-96912,0),(112178514381373440,0,-11531508468480,45045,-96912,170524914119070598706076057600000000000)]
    let coeff (C : ℤ) (e : Entry) : ℤ :=
      let (v,t,q,j,m,k) := e
      10000000 * (3696 * v + C * t) * j ^ 2 + 25572298752000 * j * q * m -
        k
    have hInputs : (List.range 20).map input = inputs := by rfl
    let G0 := (fun i : ℕ => (([0,1,3,7,8,10,11,12,20] : List ℕ)[i]?).getD 0)
    let row0 : List ℤ := [-2628688982567316908311601322393600000,15075605114884548152062000496640000000,-15075400183445619803615221776384000000,29702556394246122466292269056000000000,469051113344235990253830144000000000,2719680217566601179278868480000000000,-9329884832143990549056061440000000000,6626611682539896214289713515724800000,1222296942643793321001904892805120000,-5099280291493530486962806660792320000,-2751048319898120378703936277708800000,-12202413830688220579064511568281600000,24518258025681245822612210398003200000,12057945510546770126958966142402560000,14938309553320894135800614973603840000,18672886941651117669750768717004800000,45720254420285019936963970675507200000,28173404412485012998183330617753600000,16743340807413758013942337948876800000,-160824924414778093941679552305561600000]
    have hFixed0 : Cfix 27 = 6991634639642686964096421215600640000000 := by rfl
    have hLiteral0 : inputs.map (coeff 8736) = row0 := by rfl
    have hRow0 : (List.range 20).map (dRow 8736) = row0 := by
      change (List.range 20).map (coeff 8736 ∘ input) = row0
      rw [← List.map_map, hInputs, hLiteral0]
    have hZero0 : ((List.range 8).map (discrepancy row0 G0)).sum +
        max 0 (6991634639642686964096421215600640000000 + ((List.range 8).map (support row0 G0)).sum) = 0 := by
      have hd : (List.range 8).map (discrepancy row0 G0) = List.replicate 8 0 := by rfl
      have hs : (List.range 8).map (support row0 G0) = [0,681192102997830237092466130944000000,186323574077946559538168510545920000000000,106675194865527249257635808176137830400000,-62900177851738135780549670283824332800000,-44633007942027105024092662169547571200000,-197971961989085690674742635683800678400000,-8513436828721452670332353013350400000] := by rfl
      rw [hd, hs] <;> rfl
    let G1 := (fun i : ℕ => (([0,3,7,8,9,10,11,12,20] : List ℕ)[i]?).getD 0)
    let row1 : List ℤ := [54642751750411065987582107477606400000,5462347343523032918821322096640000000,-12774112214402918121192642576384000000,16758244359393107322366590976000000000,-3429553986684794532607819776000000000,-1826168600121211798809477120000000000,-11502553544943154021363875840000000000,-55857306702061024769684275200000,-2710250023625827294840460547194880000,-11161051582041730220775071620792320000,-8038636838644904214978624277708800000,-16691875780567565345712831568281600000,24518258025681245822612210398003200000,12057945510546770126958966142402560000,14938309553320894135800614973603840000,18672886941651117669750768717004800000,45720254420285019936963970675507200000,28173404412485012998183330617753600000,16743340807413758013942337948876800000,-160824924414778093941679552305561600000]
    have hFixed1 : Cfix 32 = 574473639714488978686868901215600640000000 := by rfl
    have hLiteral1 : inputs.map (coeff 10976) = row1 := by rfl
    have hRow1 : (List.range 20).map (dRow 10976) = row1 := by
      change (List.range 20).map (coeff 10976 ∘ input) = row1
      rw [← List.map_map, hInputs, hLiteral1]
    have hZero1 : ((List.range 8).map (discrepancy row1 G1)).sum +
        max 0 (574473639714488978686868901215600640000000 + ((List.range 8).map (support row1 G1)).sum) = 0 := by
      have hd : (List.range 8).map (discrepancy row1 G1) = List.replicate 8 0 := by rfl
      have hs : (List.range 8).map (support row1 G1) = [46289705168181494807936149683909427200000,-119146335198864054681600000000000000,-209464900132728842886316032000000000,-43971096383305422031491631917689733120000,-181076900867045031101854761975734599680000,-130418844070174925983813200281547571200000,-270808992663928180168844979363800678400000,-8513436828721452670332353013350400000] := by rfl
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
      8 8 G0 G1 row0 row1 (6991634639642686964096421215600640000000) (574473639714488978686868901215600640000000)
      rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    simpa only [Int.cast_ofNat] using hBound
end Frankl.Literature


#print axioms Frankl.Literature.long_auto_a_r3_j08
#check Frankl.Literature.long_auto_a_r3_j08
