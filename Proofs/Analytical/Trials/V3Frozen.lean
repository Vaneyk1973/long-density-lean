import LongCertImportTest
import LongCertSample
import LongCert
import LongMath
import LiteratureBase
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]

theorem long_table_c_residual_finite_cut_reduction_to_leading_masses (F : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j =
          ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2)
        (c S : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (T : ℕ) (hT : 4 ≤ T)
        (x u : ℕ → ℝ) (hX : ∀ i < T, 0 ≤ x i) (hU : ∀ i < T, 0 ≤ u i) :
        (fun (A Ecut : ℕ → ℕ → ℝ) =>
          (∀ ell : ℕ, ell = 1 ∨ ell = 2 ∨ ell = 4 →
            S ≤ ∑ i ∈ Finset.range T, (A ell (i + 1) * x i - Ecut ell (i + 1) * u i)) →
          (fun X delta : ℝ =>
            (fun R : ℝ =>
              0 ≤ R ∧
              S ≤ x 0 / 3 + 2 * x 1 / 3 + 7 * R / 12 - u 0 / 2 - u 1 / 6 ∧
              S ≤ 4 * x 0 / 3 + (1 / 6 + delta / 2) * x 1 + 7 * R / 12 - u 1 / 6 ∧
              18 * S ≤ 20 * x 0 + (19 / 2 + 11 * delta / 2) * x 1 +
                (15 / 2 + 17 * delta / 4) * R - 7 * u 0 / 2 - 2 * u 1)
              (X - x 0 - x 1))
            (∑ i ∈ Finset.range T, x i) (1 - c))
          (fun l j =>
            ((7 / 3 : ℝ) + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
              (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
          (fun l j => if l ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0) := by
    classical
    intro hCut
    let A (l j : ℕ) : ℝ :=
      ((7 / 3 : ℝ) + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let Ecut (l j : ℕ) : ℝ := if l ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0
    let term (l i : ℕ) : ℝ := A l (i + 1) * x i - Ecut l (i + 1) * u i
    let delta : ℝ := 1 - c
    let R : ℝ := (∑ i ∈ Finset.range T, x i) - x 0 - x 1
    let tail := (Finset.range T).filter (fun i => 2 ≤ i)
    change 0 ≤ R ∧
      S ≤ x 0 / 3 + 2 * x 1 / 3 + 7 * R / 12 - u 0 / 2 - u 1 / 6 ∧
      S ≤ 4 * x 0 / 3 + (1 / 6 + delta / 2) * x 1 + 7 * R / 12 - u 1 / 6 ∧
      18 * S ≤ 20 * x 0 + (19 / 2 + 11 * delta / 2) * x 1 +
        (15 / 2 + 17 * delta / 4) * R - 7 * u 0 / 2 - 2 * u 1
    have split (f : ℕ → ℝ) : (∑ i ∈ Finset.range T, f i) = f 0 + f 1 + ∑ i ∈ tail, f i := by
      have hUnion : ({0, 1} : Finset ℕ) ∪ tail = Finset.range T := by
        ext i
        simp only [tail, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_range]
        omega
      have hDisjoint : Disjoint ({0, 1} : Finset ℕ) tail := by
        apply Finset.disjoint_left.mpr
        intro i hi htail
        have hLower := (Finset.mem_filter.mp htail).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        omega
      rw [← hUnion, Finset.sum_union hDisjoint]
      simp
    have hR : R = ∑ i ∈ tail, x i := by
      unfold R
      rw [split x]
      ring
    have hR0 : 0 ≤ R := by
      rw [hR]
      exact Finset.sum_nonneg (fun i hi => hX i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
    have hCoefficients :
        (A 1 1, A 2 1, A 4 1) = (1 / 3, 4 / 3, 11 / 6) ∧
        (A 1 2, A 2 2, A 4 2) = (2 / 3, 1 / 6 + delta / 2, 2 / 3 + delta / 2) ∧
        (∀ j : ℕ, 3 ≤ j → A 2 j ≤ A 1 j ∧ A 1 j ≤ 7 / 12 ∧
          7 * A 1 j + 5 * A 2 j + 6 * A 4 j ≤ 15 / 2 + 17 * delta / 4) :=
      long_table_c_residual_pointwise_coefficient_bounds F hF c hc0 hc1
    obtain ⟨hFirst, hSecond, hLater⟩ := hCoefficients
    have hOneFirst : A 1 1 = 1 / 3 := congrArg Prod.fst hFirst
    have hTwoFirst : A 2 1 = 4 / 3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hFirst
    have hFourFirst : A 4 1 = 11 / 6 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hFirst
    have hOneSecond : A 1 2 = 2 / 3 := congrArg Prod.fst hSecond
    have hTwoSecond : A 2 2 = 1 / 6 + delta / 2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hSecond
    have hFourSecond : A 4 2 = 2 / 3 + delta / 2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hSecond
    have hLeadingOne : term 1 0 + term 1 1 = x 0 / 3 + 2 * x 1 / 3 - u 0 / 2 - u 1 / 6 := by
      norm_num [term, Ecut, hOneFirst, hOneSecond]
      ring
    have hLeadingTwo : term 2 0 + term 2 1 = 4 * x 0 / 3 + (1 / 6 + delta / 2) * x 1 - u 1 / 6 := by
      norm_num [term, Ecut, hTwoFirst, hTwoSecond]
      ring
    have hLeadingFour : term 4 0 + term 4 1 = (11 / 6 : ℝ) * x 0 + (2 / 3 + delta / 2) * x 1 := by
      norm_num [term, Ecut, hFourFirst, hFourSecond]
    have hDrop (l i : ℕ) (hi : i < T) : term l i ≤ A l (i + 1) * x i := by
      have hPenalty : 0 ≤ Ecut l (i + 1) := by
        have hiPos : 0 ≤ ((i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        unfold Ecut
        split
        · exact div_nonneg zero_le_one (mul_nonneg hiPos (add_nonneg hiPos zero_le_one))
        · exact le_rfl
      exact sub_le_self _ (mul_nonneg hPenalty (hU i hi))
    have tailBound (l : ℕ) (hCoeff : ∀ j : ℕ, 3 ≤ j → A l j ≤ 7 / 12) :
        (∑ i ∈ tail, term l i) ≤ 7 * R / 12 := by
      calc
        _ ≤ ∑ i ∈ tail, (7 / 12 : ℝ) * x i := by
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨hiT, hi2⟩ := Finset.mem_filter.mp hi
          have hiT' := Finset.mem_range.mp hiT
          exact (hDrop l i hiT').trans
            (mul_le_mul_of_nonneg_right (hCoeff (i + 1) (by omega)) (hX i hiT'))
        _ = _ := by rw [← Finset.mul_sum, ← hR]; ring
    have hMixedTail :
        7 * (∑ i ∈ tail, term 1 i) + 5 * (∑ i ∈ tail, term 2 i) + 6 * (∑ i ∈ tail, term 4 i) ≤
          (15 / 2 + 17 * delta / 4) * R := by
      calc
        _ = ∑ i ∈ tail, (7 * term 1 i + 5 * term 2 i + 6 * term 4 i) := by
          simp only [Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ ∑ i ∈ tail, (15 / 2 + 17 * delta / 4) * x i := by
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨hiT, hi2⟩ := Finset.mem_filter.mp hi
          have hiT' := Finset.mem_range.mp hiT
          have h1 := mul_le_mul_of_nonneg_left (hDrop 1 i hiT') (by norm_num : (0 : ℝ) ≤ 7)
          have h2 := mul_le_mul_of_nonneg_left (hDrop 2 i hiT') (by norm_num : (0 : ℝ) ≤ 5)
          have h4 := mul_le_mul_of_nonneg_left (hDrop 4 i hiT') (by norm_num : (0 : ℝ) ≤ 6)
          have hPoint := mul_le_mul_of_nonneg_right (hLater (i + 1) (by omega)).2.2 (hX i hiT')
          linarith only [h1, h2, h4, hPoint]
        _ = _ := by rw [← Finset.mul_sum, ← hR]
    have hSplitCut (l : ℕ) (hl : l = 1 ∨ l = 2 ∨ l = 4) :
        S ≤ term l 0 + term l 1 + ∑ i ∈ tail, term l i := by
      have hBound : S ≤ ∑ i ∈ Finset.range T, term l i := hCut l hl
      rwa [split (term l)] at hBound
    have hOne := hSplitCut 1 (Or.inl rfl)
    have hTwo := hSplitCut 2 (Or.inr (Or.inl rfl))
    have hFour := hSplitCut 4 (Or.inr (Or.inr rfl))
    rw [hLeadingOne] at hOne
    rw [hLeadingTwo] at hTwo
    rw [hLeadingFour] at hFour
    have hTailOne := tailBound 1 (fun j hj => (hLater j hj).2.1)
    have hTailTwo := tailBound 2 (fun j hj => (hLater j hj).1.trans (hLater j hj).2.1)
    refine ⟨hR0, ?_, ?_, ?_⟩
    · linarith only [hOne, hTailOne]
    · linarith only [hTwo, hTailTwo]
    · linarith only [hOne, hTwo, hFour, hMixedTail]
theorem long_table_c_four_region_scalar_score_bound (u x y R d e S : ℝ)
        (hu0 : 0 ≤ u) (hu : u ≤ 1 / 3)
        (hx : 0 ≤ x) (hy : 0 ≤ y) (hR : 0 ≤ R) (hMass : x + y + R ≤ u)
        (hd : 0 ≤ d) (he : 0 ≤ e)
        (hSmall : x ≤ 1 / 24 → 3 * x ≤ d)
        (hMiddle : 1 / 24 ≤ x → x ≤ 1 / 6 → 1 / 8 ≤ d)
        (hLarge : 1 / 6 ≤ x → 1 / 2 ≤ d + 2 * x)
        (hSecondSmall : x + y ≤ 1 / 6 → x + y ≤ e)
        (hSecondLarge : 1 / 6 ≤ x + y → 1 / 2 ≤ e + 2 * (x + y)) :
        (fun delta : ℝ =>
          S ≤ x / 3 + 2 * y / 3 + 7 * R / 12 - d / 2 - e / 6 →
          S ≤ 4 * x / 3 + (1 / 6 + delta / 2) * y + 7 * R / 12 - e / 6 →
          18 * S ≤ 20 * x + (19 / 2 + 11 * delta / 2) * y +
            (15 / 2 + 17 * delta / 4) * R - 7 * d / 2 - 2 * e →
          S ≤ 5 / 36 ∧ (5 / 36 : ℝ) < 139 / 1000)
          (1 - 2 * u / (1 - u)) := by
    intro hOne hTwo hThree
    let delta : ℝ := 1 - 2 * u / (1 - u)
    change S ≤ 4 * x / 3 + (1 / 6 + delta / 2) * y + 7 * R / 12 - e / 6 at hTwo
    change 18 * S ≤ 20 * x + (19 / 2 + 11 * delta / 2) * y +
      (15 / 2 + 17 * delta / 4) * R - 7 * d / 2 - 2 * e at hThree
    have hDen : 0 < 1 - u := by linarith
    have hDeltaId : delta * (1 - u) = 1 - 3 * u := by
      unfold delta
      rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hDen)]
      ring
    have hDelta0 : 0 ≤ delta := by
      have hDeltaEq : delta = (1 - 3 * u) / (1 - u) :=
        (eq_div_iff_mul_eq (ne_of_gt hDen)).mpr hDeltaId
      rw [hDeltaEq]
      exact div_nonneg (by linarith) hDen.le
    have hDeltaMass : delta * u ≤ (1 - 3 * u) / 2 := by
      have hScale := mul_le_mul_of_nonneg_left (show 2 * u ≤ 1 - u by linarith) hDelta0
      nlinarith only [hScale, hDeltaId]
    have hDeltaCap : delta ≤ 3 * (1 - 3 * u) / 2 := by
      have hScale := mul_le_mul_of_nonneg_left (show (2 / 3 : ℝ) ≤ 1 - u by linarith) hDelta0
      nlinarith only [hScale, hDeltaId]
    have hDeltaY : delta * y ≤ (1 - 3 * u) / 2 :=
      (mul_le_mul_of_nonneg_left (show y ≤ u by linarith only [hx, hR, hMass]) hDelta0).trans hDeltaMass
    refine ⟨?_, by norm_num⟩
    by_cases hxLarge : 1 / 6 ≤ x
    · have hLeading : (1 / 12 : ℝ) ≤ x / 3 + d / 2 := by
        linarith only [hLarge hxLarge, hd]
      linarith only [hOne, hLeading, he, hR, hMass, hu]
    · have hxUpper : x ≤ 1 / 6 := le_of_lt (lt_of_not_ge hxLarge)
      by_cases hxMiddle : 1 / 24 ≤ x
      · have hLeading : (1 / 8 : ℝ) ≤ d := hMiddle hxMiddle hxUpper
        nlinarith only [hOne, hTwo, hLeading, hDeltaY, hxMiddle, he, hMass, hu]
      · have hxSmall : x ≤ 1 / 24 := le_of_lt (lt_of_not_ge hxMiddle)
        have hdSmall := hSmall hxSmall
        by_cases hyLarge : 1 / 6 ≤ x + y
        · have hLeading : (1 / 18 : ℝ) ≤ 2 * (x + y) / 9 + e / 6 := by
            linarith only [hSecondLarge hyLarge, he]
          nlinarith only [hOne, hTwo, hdSmall, hLeading, hDeltaY, hMass, hu]
        · have hySmall : x + y ≤ 1 / 6 := le_of_lt (lt_of_not_ge hyLarge)
          have heSmall := hSecondSmall hySmall
          have hWeighted : (11 / 2 : ℝ) * y + (17 / 4 : ℝ) * R ≤ 13 / 8 := by
            linarith only [hMass, hu, hx, hySmall]
          have hPerturb := mul_le_mul_of_nonneg_left hWeighted hDelta0
          nlinarith only [hThree, hdSmall, heSmall, hPerturb, hDeltaCap, hMass, hu]
theorem long_table_d_first_affine_defect_improvement (Y U : ℕ → ℝ) (c h : ℝ)
    (hPair : (c = 15 / 17 ∧ h = 5 / 16) ∨ (c = 10 / 11 ∧ h = 1 / 3))
    (hRange : ∀ q < 9, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
    (hMono : ∀ q < 8, Y q ≤ Y (q + 1))
    (hCuts : ∀ p < 9, (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 9,
        (((if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
          if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3) * Y q -
          (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ))))
    (hLift : ∀ q < 8, ∀ l h₁ a b : ℝ,
      (q = 0 ∧ l ≤ 0 ∧ Y 0 ≤ h₁) ∨ (0 < q ∧ l ≤ Y (q - 1) ∧ Y (q + 1) ≤ h₁) →
      (∀ v e : ℝ, 0 ≤ v → v ≤ 1 / 3 → l ≤ v → v ≤ h₁ → 0 ≤ e →
        (∀ k : ℕ, (2 : ℝ) ^ k * v ≤ 1 →
          min ((k : ℝ) * v) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v) ≤ e) → a * v + b ≤ e) →
      a * Y q + b ≤ U q) :
      4 * Y 0 ≤ U 0 ∧ 2 * Y 1 ≤ U 1 ∧ Y 2 ≤ U 2 ∧ (26 / 100) * Y 3 ≤ U 3 ∧
      (-14 / 100) * Y 4 + 344 / 10000 ≤ U 4 ∧ (-28 / 100) * Y 5 + 683 / 10000 ≤ U 5 := by
    obtain ⟨y0, y2, y3, y4, y5, y6, low3, low4⟩ :=
      long_table_d_stage_zero_block_tightening Y U c h hPair hRange hMono hCuts
    have y0' : Y 0 ≤ 20 / 1000 := by linarith only [y0]
    have y2' : Y 2 ≤ 82 / 1000 := by linarith only [y2]
    have y3' : Y 3 ≤ 142 / 1000 := by linarith only [y3]
    have y4' : Y 4 ≤ 221 / 1000 := by linarith only [y4]
    have y5' : Y 5 ≤ 316 / 1000 := by linarith only [y5]
    have y6' : Y 6 ≤ 334 / 1000 := by linarith only [y6]
    have low3' : 6 / 1000 ≤ Y 3 := by linarith only [low3]
    have low4' : 16 / 1000 ≤ Y 4 := by linarith only [low4]
    have u0 : 4 * Y 0 + 0 ≤ U 0 := by
      apply hLift 0 (by norm_num) 0 (20 / 1000) 4 0 (Or.inl ⟨rfl, le_rfl, y0'⟩)
      intro v e hv0 _ _ hv _ hEnv
      have hScale : (2 : ℝ) ^ 4 * v ≤ 1 := by norm_num; linarith only [hv]
      refine (le_min ?_ ?_).trans (hEnv 4 hScale)
      · norm_num
      · norm_num; linarith only [hv]
    have u1 : 2 * Y 1 + 0 ≤ U 1 := by
      apply hLift 1 (by norm_num) 0 (82 / 1000) 2 0 (Or.inr ⟨by norm_num, (hRange 0 (by norm_num)).1, y2'⟩)
      intro v e hv0 _ _ hv _ hEnv
      have hScale : (2 : ℝ) ^ 2 * v ≤ 1 := by norm_num; linarith only [hv]
      refine (le_min ?_ ?_).trans (hEnv 2 hScale)
      · norm_num
      · norm_num; linarith only [hv]
    have u2 : 1 * Y 2 + 0 ≤ U 2 := by
      apply hLift 2 (by norm_num) 0 (142 / 1000) 1 0 (Or.inr ⟨by norm_num, (hRange 1 (by norm_num)).1, y3'⟩)
      intro v e hv0 _ _ hv _ hEnv
      have hScale : (2 : ℝ) ^ 1 * v ≤ 1 := by norm_num; linarith only [hv]
      refine (le_min ?_ ?_).trans (hEnv 1 hScale)
      · norm_num
      · norm_num; linarith only [hv]
    have u3 : (26 / 100) * Y 3 + 0 ≤ U 3 := by
      apply hLift 3 (by norm_num) 0 (221 / 1000) (26 / 100) 0 (Or.inr ⟨by norm_num, (hRange 2 (by norm_num)).1, y4'⟩)
      intro v e hv0 _ _ hv _ hEnv
      have hScale : (2 : ℝ) ^ 1 * v ≤ 1 := by norm_num; linarith only [hv]
      refine (le_min ?_ ?_).trans (hEnv 1 hScale)
      · norm_num; linarith only [hv0]
      · norm_num; linarith only [hv]
    have u4 : (-14 / 100) * Y 4 + 344 / 10000 ≤ U 4 := by
      apply hLift 4 (by norm_num) (6 / 1000) (316 / 1000) (-14 / 100) (344 / 10000)
        (Or.inr ⟨by norm_num, low3', y5'⟩)
      intro v e _ _ hvLow _ he hEnv
      by_cases h6 : v ≤ 1 / 64
      · have hScale : (2 : ℝ) ^ 6 * v ≤ 1 := by norm_num; linarith only [h6]
        refine (le_min ?_ ?_).trans (hEnv 6 hScale)
        · norm_num; linarith only [hvLow]
        · norm_num; linarith only [hvLow]
      · by_cases h3 : v ≤ 1 / 8
        · have hScale : (2 : ℝ) ^ 3 * v ≤ 1 := by norm_num; linarith only [h3]
          refine (le_min ?_ ?_).trans (hEnv 3 hScale)
          · norm_num; linarith only [h6]
          · norm_num; linarith only [h6]
        · by_cases h2 : v ≤ 1 / 4
          · have hScale : (2 : ℝ) ^ 2 * v ≤ 1 := by norm_num; linarith only [h2]
            refine (le_min ?_ ?_).trans (hEnv 2 hScale)
            · norm_num; linarith only [h3]
            · norm_num; linarith only [h2]
          · linarith only [h2, he]
    have u5 : (-28 / 100) * Y 5 + 683 / 10000 ≤ U 5 := by
      apply hLift 5 (by norm_num) (16 / 1000) (334 / 1000) (-28 / 100) (683 / 10000)
        (Or.inr ⟨by norm_num, low4', y6'⟩)
      intro v e _ _ hvLow _ he hEnv
      by_cases h4 : v ≤ 1 / 16
      · have hScale : (2 : ℝ) ^ 4 * v ≤ 1 := by norm_num; linarith only [h4]
        refine (le_min ?_ ?_).trans (hEnv 4 hScale)
        · norm_num; linarith only [hvLow]
        · norm_num; linarith only [hvLow]
      · by_cases h2 : v ≤ 1 / 4
        · have hScale : (2 : ℝ) ^ 2 * v ≤ 1 := by norm_num; linarith only [h2]
          refine (le_min ?_ ?_).trans (hEnv 2 hScale)
          · norm_num; linarith only [h4]
          · norm_num; linarith only [h2]
        · linarith only [h2, he]
    exact ⟨by simpa only [add_zero] using u0, by simpa only [add_zero] using u1,
      by simpa only [one_mul, add_zero] using u2, by simpa only [add_zero] using u3, u4, u5⟩
theorem longcert_goodcuts_weight_total_and_normalized_mass (w : List (Nat × Nat)) (h : LongCert.goodCuts w = true) : 0 < LongCert.weightTotal w ∧ (∑ j ∈ Finset.Icc 1 512, LongCert.mass w j) = LongCert.weightTotal w ∧ (∑ j ∈ Finset.Icc 1 512, (LongCert.mass w j : ℝ) / (LongCert.weightTotal w : ℝ)) = 1 := by
    cases w with
    | nil =>
        simp [LongCert.goodCuts] at h
    | cons p ps =>
        have hAll : (p :: ps).all (fun r => 0 < r.1 && r.1 ≤ 512 && 0 < r.2) = true := by
          simpa [LongCert.goodCuts] using h
        have hall : ∀ q ∈ p :: ps, 0 < q.1 ∧ q.1 ≤ 512 ∧ 0 < q.2 := by
          intro q hq
          have hqBool : (0 < q.1 && q.1 ≤ 512 && 0 < q.2) = true := by
            exact List.all_eq_true.mp hAll q hq
          have hq' : (0 < q.1 ∧ q.1 ≤ 512) ∧ 0 < q.2 := by
            simpa using hqBool
          exact ⟨hq'.1.1, hq'.1.2, hq'.2⟩
        have hagg : ∀ (l : List (Nat × Nat)),
            (∀ q ∈ l, 0 < q.1 ∧ q.1 ≤ 512) →
            (∑ j ∈ Finset.Icc 1 512, LongCert.mass l j) = LongCert.weightTotal l := by
          intro l
          induction l with
          | nil =>
              intro _
              simp [LongCert.mass, LongCert.weightTotal]
          | cons q qs ih =>
              intro hl
              have hq : 0 < q.1 ∧ q.1 ≤ 512 := hl q (by simp)
              have hqs : ∀ r ∈ qs, 0 < r.1 ∧ r.1 ≤ 512 := by
                intro r hr
                exact hl r (by simp [hr])
              have hqmem : q.1 ∈ Finset.Icc 1 512 :=
                Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hq.1, hq.2⟩
              have hsingle_f :
                  (∑ j ∈ Finset.Icc 1 512, (if q.1 = j then q.2 else 0)) =
                    (if q.1 = q.1 then q.2 else 0) := by
                apply Finset.sum_eq_single q.1
                · intro j hj hne
                  exact if_neg (Ne.symm hne)
                · intro hnot
                  exact (hnot hqmem).elim
              have hsingle :
                  (∑ j ∈ Finset.Icc 1 512, (if q.1 = j then q.2 else 0)) = q.2 := by
                simpa using hsingle_f
              calc
                (∑ j ∈ Finset.Icc 1 512, LongCert.mass (q :: qs) j)
                    = ∑ j ∈ Finset.Icc 1 512,
                        ((if q.1 = j then q.2 else 0) + LongCert.mass qs j) := rfl
                _ = (∑ j ∈ Finset.Icc 1 512, (if q.1 = j then q.2 else 0)) +
                      ∑ j ∈ Finset.Icc 1 512, LongCert.mass qs j := by
                        rw [Finset.sum_add_distrib]
                _ = q.2 + LongCert.weightTotal qs := by
                        rw [hsingle, ih hqs]
                _ = LongCert.weightTotal (q :: qs) := rfl
        have hbound : ∀ q ∈ p :: ps, 0 < q.1 ∧ q.1 ≤ 512 := by
          intro q hq
          exact ⟨(hall q hq).1, (hall q hq).2.1⟩
        have hagg_w :
            (∑ j ∈ Finset.Icc 1 512, LongCert.mass (p :: ps) j) =
              LongCert.weightTotal (p :: ps) :=
          hagg (p :: ps) hbound
        have hp_pos : 0 < p.2 := (hall p (by simp)).2.2
        have hpos : 0 < LongCert.weightTotal (p :: ps) := by
          change 0 < p.2 + LongCert.weightTotal ps
          exact Nat.add_pos_left hp_pos _
        have hcast :
            (∑ j ∈ Finset.Icc 1 512, (LongCert.mass (p :: ps) j : ℝ)) =
              (LongCert.weightTotal (p :: ps) : ℝ) := by
          exact_mod_cast hagg_w
        have htotal_ne : (LongCert.weightTotal (p :: ps) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
        have hnorm :
            (∑ j ∈ Finset.Icc 1 512,
              (LongCert.mass (p :: ps) j : ℝ) /
                (LongCert.weightTotal (p :: ps) : ℝ)) = 1 := by
          simp_rw [div_eq_mul_inv]
          rw [← Finset.sum_mul, hcast]
          exact mul_inv_cancel₀ htotal_ne
        exact ⟨hpos, hagg_w, hnorm⟩
theorem long_section8_cost_term_identity (cuts : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) (hj : 0 < j) (hj512 : j ≤ 512) (hcutPos : ∀ ell ∈ cuts, 0 < ell) (hcut512 : ∀ ell ∈ cuts, ell ≤ 512) (hweight : ∀ ell ∈ cuts, 0 ≤ w ell) (htotal : 0 < ∑ m ∈ cuts, w m) : (∑ ell ∈ cuts, (w ell / (∑ m ∈ cuts, w m)) / ((max j ell : ℕ) : ℝ)) = ((∑ ell ∈ cuts.filter (fun ell => ell ≤ j), w ell) / (∑ m ∈ cuts, w m)) / (j : ℝ) + (∑ ell ∈ cuts.filter (fun ell => j < ell), (w ell / (∑ m ∈ cuts, w m)) / (ell : ℝ)) ∧ (cuts.filter (fun ell => j < ell) = ∅ → (∑ ell ∈ cuts, (w ell / (∑ m ∈ cuts, w m)) / ((max j ell : ℕ) : ℝ)) = (1 : ℝ) / (j : ℝ)) ∧ (cuts.filter (fun ell => ell ≤ j) = ∅ → (∑ ell ∈ cuts, (w ell / (∑ m ∈ cuts, w m)) / ((max j ell : ℕ) : ℝ)) = ∑ ell ∈ cuts.filter (fun ell => j < ell), (w ell / (∑ m ∈ cuts, w m)) / (ell : ℝ)) := by
    have hnot :
        cuts.filter (fun ell => ¬ ell ≤ j) =
          cuts.filter (fun ell => j < ell) := by
      ext ell
      simp only [Finset.mem_filter, not_le]
    have hprefixSum :
        (∑ ell ∈ cuts.filter (fun ell => ell ≤ j),
            (w ell / (∑ m ∈ cuts, w m)) / (j : ℝ)) =
          ((∑ ell ∈ cuts.filter (fun ell => ell ≤ j), w ell) /
              (∑ m ∈ cuts, w m)) / (j : ℝ) := by
      calc
        (∑ ell ∈ cuts.filter (fun ell => ell ≤ j),
            (w ell / (∑ m ∈ cuts, w m)) / (j : ℝ))
            = ∑ ell ∈ cuts.filter (fun ell => ell ≤ j),
                (w ell * (∑ m ∈ cuts, w m)⁻¹) * (j : ℝ)⁻¹ := by
                simp only [div_eq_mul_inv]
        _ = (∑ ell ∈ cuts.filter (fun ell => ell ≤ j),
                w ell * (∑ m ∈ cuts, w m)⁻¹) * (j : ℝ)⁻¹ := by
                rw [← Finset.sum_mul]
        _ = ((∑ ell ∈ cuts.filter (fun ell => ell ≤ j), w ell) *
                (∑ m ∈ cuts, w m)⁻¹) * (j : ℝ)⁻¹ := by
                rw [← Finset.sum_mul]
        _ = ((∑ ell ∈ cuts.filter (fun ell => ell ≤ j), w ell) /
              (∑ m ∈ cuts, w m)) / (j : ℝ) := by
                simp only [div_eq_mul_inv]
    have hbase :
        (∑ ell ∈ cuts, (w ell / (∑ m ∈ cuts, w m)) / ((max j ell : ℕ) : ℝ)) =
          ((∑ ell ∈ cuts.filter (fun ell => ell ≤ j), w ell) /
              (∑ m ∈ cuts, w m)) / (j : ℝ) +
            (∑ ell ∈ cuts.filter (fun ell => j < ell),
              (w ell / (∑ m ∈ cuts, w m)) / (ell : ℝ)) := by
      calc
        (∑ ell ∈ cuts, (w ell / (∑ m ∈ cuts, w m)) / ((max j ell : ℕ) : ℝ))
            = ∑ ell ∈ cuts,
                (if ell ≤ j then
                  (w ell / (∑ m ∈ cuts, w m)) / (j : ℝ)
                else
                  (w ell / (∑ m ∈ cuts, w m)) / (ell : ℝ)) := by
                apply Finset.sum_congr rfl
                intro ell hell
                by_cases hle : ell ≤ j
                · rw [if_pos hle, max_eq_left hle]
                · rw [if_neg hle,
                    max_eq_right (le_of_lt (not_le.mp hle))]
        _ = (∑ ell ∈ cuts.filter (fun ell => ell ≤ j),
                (w ell / (∑ m ∈ cuts, w m)) / (j : ℝ)) +
              (∑ ell ∈ cuts.filter (fun ell => ¬ ell ≤ j),
                (w ell / (∑ m ∈ cuts, w m)) / (ell : ℝ)) := by
                rw [Finset.sum_ite]
        _ = (∑ ell ∈ cuts.filter (fun ell => ell ≤ j),
                (w ell / (∑ m ∈ cuts, w m)) / (j : ℝ)) +
              (∑ ell ∈ cuts.filter (fun ell => j < ell),
                (w ell / (∑ m ∈ cuts, w m)) / (ell : ℝ)) := by
                rw [hnot]
        _ = ((∑ ell ∈ cuts.filter (fun ell => ell ≤ j), w ell) /
                (∑ m ∈ cuts, w m)) / (j : ℝ) +
              (∑ ell ∈ cuts.filter (fun ell => j < ell),
                (w ell / (∑ m ∈ cuts, w m)) / (ell : ℝ)) := by
                rw [hprefixSum]
    constructor
    · exact hbase
    · constructor
      · intro hTail
        have hprefix : cuts.filter (fun ell => ell ≤ j) = cuts := by
          ext ell
          constructor
          · intro h
            exact (Finset.mem_filter.mp h).1
          · intro hc
            apply Finset.mem_filter.mpr
            constructor
            · exact hc
            · by_contra hle
              have hlt : j < ell := not_le.mp hle
              have hm : ell ∈ cuts.filter (fun ell => j < ell) :=
                Finset.mem_filter.mpr ⟨hc, hlt⟩
              rw [hTail] at hm
              simpa using hm
        calc
          (∑ ell ∈ cuts, (w ell / (∑ m ∈ cuts, w m)) / ((max j ell : ℕ) : ℝ))
              = ((∑ ell ∈ cuts.filter (fun ell => ell ≤ j), w ell) /
                    (∑ m ∈ cuts, w m)) / (j : ℝ) +
                  (∑ ell ∈ cuts.filter (fun ell => j < ell),
                    (w ell / (∑ m ∈ cuts, w m)) / (ell : ℝ)) := hbase
          _ = ((∑ ell ∈ cuts, w ell) / (∑ m ∈ cuts, w m)) / (j : ℝ) + 0 := by
                rw [hprefix, hTail]
                simp
          _ = 1 / (j : ℝ) := by
                have hself :
                    (∑ ell ∈ cuts, w ell) / (∑ m ∈ cuts, w m) = (1 : ℝ) :=
                  div_self (ne_of_gt htotal)
                rw [hself]
                simp
      · intro hPrefix
        calc
          (∑ ell ∈ cuts, (w ell / (∑ m ∈ cuts, w m)) / ((max j ell : ℕ) : ℝ))
              = ((∑ ell ∈ cuts.filter (fun ell => ell ≤ j), w ell) /
                    (∑ m ∈ cuts, w m)) / (j : ℝ) +
                  (∑ ell ∈ cuts.filter (fun ell => j < ell),
                    (w ell / (∑ m ∈ cuts, w m)) / (ell : ℝ)) := hbase
          _ = 0 +
                (∑ ell ∈ cuts.filter (fun ell => j < ell),
                  (w ell / (∑ m ∈ cuts, w m)) / (ell : ℝ)) := by
                rw [hPrefix]
                simp
          _ = ∑ ell ∈ cuts.filter (fun ell => j < ell),
                (w ell / (∑ m ∈ cuts, w m)) / (ell : ℝ) := by
                simp
theorem long_table_e_six_mass_exact_linear_certificate (F : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j = ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2)
        (x z D : ℕ → ℝ) (S h c gamma : ℝ)
        (hCase : (h = 9 / 32 ∧ c = 13 / 20 ∧ gamma = 1) ∨ (h = 3 / 10 ∧ c = 19 / 23 ∧ gamma = 1 / 2))
        (hX : ∀ r < 6, 0 ≤ x r) (hZ : ∀ r < 6, z r = ∑ s ∈ Finset.range (r + 1), x s)
        (hMass : z 5 ≤ h)
        (hLines : ∀ r < 3, 0 ≤ D r ∧ gamma * (z r - 1 / 4) ≤ D r ∧
          (z r ≤ 1 / 24 → 3 * z r ≤ D r) ∧ (1 / 24 ≤ z r → (3 / 5) * (1 / 4 - z r) ≤ D r) ∧
          (z r ≤ 1 / 8 → z r ≤ D r) ∧ (1 / 8 ≤ z r → 1 / 4 - z r ≤ D r) ∧
          (z r ≤ 1 / 12 → (3 / 2) * z r ≤ D r) ∧ (1 / 12 ≤ z r → (3 / 4) * (1 / 4 - z r) ≤ D r)) :
        (fun A : ℕ → ℕ → ℝ =>
          (∀ (ell : ℕ), 1 ≤ ell → ell ≤ 4 → ∀ g : ℝ, (g = gamma ∨ g = 0) →
            (fun M : ℝ =>
              S ≤ g / 16 + g * (h - 1 / 4) / 513 + M * (h - z 5) +
                (∑ r ∈ Finset.range 6, (A ell (r + 1) - g / ((max (r + 1) 4 : ℕ) : ℝ)) * x r) -
                ∑ r ∈ Finset.range 3, (if ell ≤ r + 1 then
                  1 / ((((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1))) else 0) * D r)
              (5 / 12 - g / 8)) → S ≤ 63 / 500)
          (fun ell j => (7 / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (ell : ℝ)))) *
            (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j ell : ℕ) : ℝ)) := by
      classical
      intro hReduced
      have hF1 : F 1 1 = 0 := by rw [hF]; norm_num [Finset.sum_range_succ]
      have hF2 : F 2 2 = 1 := by rw [hF]; norm_num [Finset.sum_range_succ]
      have hF3 : F 3 3 = 2 := by rw [hF]; norm_num [Finset.sum_range_succ]
      have hF4 : F 4 4 = 4 := by rw [hF]; norm_num [Finset.sum_range_succ]
      have hF5 : F 5 5 = 5 := by rw [hF]; norm_num [Finset.sum_range_succ]
      have hF6 : F 6 6 = 7 := by rw [hF]; norm_num [Finset.sum_range_succ]
      have hx0 := hX 0 (by norm_num)
      have hx1 := hX 1 (by norm_num)
      have hx2 := hX 2 (by norm_num)
      have hx3 := hX 3 (by norm_num)
      have hx4 := hX 4 (by norm_num)
      have hx5 := hX 5 (by norm_num)
      have hPrefix0 := hZ 0 (by norm_num)
      have hPrefix1 := hZ 1 (by norm_num)
      have hPrefix2 := hZ 2 (by norm_num)
      have hPrefix5 := hZ 5 (by norm_num)
      norm_num [Finset.sum_range_succ] at hPrefix0 hPrefix1 hPrefix2 hPrefix5
      have h01 : z 0 ≤ z 1 := by linarith
      have h12 : z 1 ≤ z 2 := by linarith
      obtain ⟨_, hG0, hSmall0, hLarge0, _, _, _, _⟩ := hLines 0 (by norm_num)
      obtain ⟨_, hG1, _, hLarge1, hMiddle1, hMiddleLarge1, hHalf1, _⟩ := hLines 1 (by norm_num)
      obtain ⟨_, hG2, _, hLarge2, _, hMiddleLarge2, hHalf2, hHalfLarge2⟩ := hLines 2 (by norm_num)
      norm_num [Finset.sum_range_succ, hF1, hF2, hF3, hF4, hF5, hF6] at hReduced
      have hFull1 := (hReduced 1 (by norm_num) (by norm_num)).1
      have hZero1 := (hReduced 1 (by norm_num) (by norm_num)).2
      have hFull2 := (hReduced 2 (by norm_num) (by norm_num)).1
      have hZero2 := (hReduced 2 (by norm_num) (by norm_num)).2
      have hFull3 := (hReduced 3 (by norm_num) (by norm_num)).1
      have hZero3 := (hReduced 3 (by norm_num) (by norm_num)).2
      have hFull4 := (hReduced 4 (by norm_num) (by norm_num)).1
      have hZero4 := (hReduced 4 (by norm_num) (by norm_num)).2
      rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · norm_num [min_def, max_def] at hFull1 hFull2 hFull3 hZero1 hZero2 hZero3
        by_cases hFirst : 1 / 24 ≤ z 0
        · have hb0 := hLarge0 hFirst
          have hb1 := hLarge1 (hFirst.trans h01)
          have hb2 := hLarge2 ((hFirst.trans h01).trans h12)
          have hCut1 := hFull1
          linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
            hFirst, hb0, hb1, hb2, hG0, hG1, hG2, hCut1]
        · have hFirstLow := lt_of_not_ge hFirst
          have hb0 := hSmall0 hFirstLow.le
          by_cases hSecond : 1 / 8 ≤ z 1
          · have hb1 := hMiddleLarge1 hSecond
            have hb2 := hMiddleLarge2 (hSecond.trans h12)
            have hCut1 := hFull1
            have hCut2 := hFull2
            linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
              hFirstLow, hSecond, hb0, hb1, hb2, hG1, hG2, hCut1, hCut2]
          · have hSecondLow := lt_of_not_ge hSecond
            by_cases hThird : 1 / 12 ≤ z 2
            · have hb1 := hMiddle1 hSecondLow.le
              have hb2 := hHalfLarge2 hThird
              have hCut1 := hFull1
              have hCut2 := hFull2
              have hCut3 := hFull3
              linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
                hFirstLow, hSecondLow, hThird, hb0, hb1, hb2, hG2, hCut1, hCut2, hCut3]
            · have hThirdLow := lt_of_not_ge hThird
              have hb1 := hHalf1 (h12.trans hThirdLow.le)
              have hb2 := hHalf2 hThirdLow.le
              have hCut1 := hZero1
              have hCut2 := hZero2
              have hCut3 := hZero3
              linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
                hFirstLow, hSecondLow, hThirdLow, hb0, hb1, hb2, hCut1, hCut2, hCut3]
      · norm_num [min_def, max_def] at hFull1 hFull2 hFull3 hFull4 hZero1 hZero2 hZero4
        by_cases hFirst : 1 / 24 ≤ z 0
        · have hb0 := hLarge0 hFirst
          have hb1 := hLarge1 (hFirst.trans h01)
          have hb2 := hLarge2 ((hFirst.trans h01).trans h12)
          have hCut1 := hFull1
          linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
            hFirst, hb0, hb1, hb2, hG0, hG1, hG2, hCut1]
        · have hFirstLow := lt_of_not_ge hFirst
          have hb0 := hSmall0 hFirstLow.le
          by_cases hSecond : 1 / 8 ≤ z 1
          · have hb1 := hMiddleLarge1 hSecond
            have hb2 := hMiddleLarge2 (hSecond.trans h12)
            have hCut1 := hFull1
            have hCut2 := hFull2
            linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
              hFirstLow, hSecond, hb0, hb1, hb2, hG1, hG2, hCut1, hCut2]
          · have hSecondLow := lt_of_not_ge hSecond
            by_cases hThird : 1 / 12 ≤ z 2
            · have hb1 := hMiddle1 hSecondLow.le
              have hb2 := hHalfLarge2 hThird
              have hCut1 := hFull1
              have hCut2 := hFull2
              have hCut3 := hFull3
              have hCut4 := hFull4
              linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
                hFirstLow, hSecondLow, hThird, hb0, hb1, hb2, hG2, hCut1, hCut2, hCut3, hCut4]
            · have hThirdLow := lt_of_not_ge hThird
              have hb1 := hHalf1 (h12.trans hThirdLow.le)
              have hb2 := hHalf2 hThirdLow.le
              have hCut1 := hZero1
              have hCut2 := hZero2
              have hCut4 := hZero4
              linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
                hFirstLow, hSecondLow, hThirdLow, hb0, hb1, hb2, hCut1, hCut2, hCut4]
theorem long_analytic_table_e_caps_and_e_c_residual_tails (F B : ℕ → ℕ → ℕ)
        (hF : ∀ d q : ℕ, F d q = ∑ a ∈ Finset.range q, ∑ k ∈ Finset.range d, (a / 2 ^ k) % 2)
        (hB : ∀ d q : ℕ, B d q = d * q - 2 * F d q)
        (Cap : ℝ → ℝ → ℝ → ℝ → Prop)
        (hCap : ∀ a h c M, Cap a h c M ↔
          ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
            (∀ r < T, 0 ≤ x r) → (∑ r ∈ Finset.range T, x r) ≤ h →
            (∀ r < T, m r ≤ 2 ^ d ∧ (m r : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (r + 1), x s) →
            (∀ ell : ℕ, 1 ≤ ell → ell ≤ 512 →
              (fun (coeff Ecut : ℕ → ℕ → ℝ) =>
                S ≤ ∑ r ∈ Finset.range T, (coeff ell (r + 1) * x r - Ecut ell (r + 1) *
                  ((B d (m r) : ℝ) / (2 : ℝ) ^ d - 2 * ((m r : ℝ) / (2 : ℝ) ^ d))))
                (fun l q => (a + (1 - c * min 1 (max 0 (2 - (q : ℝ) / (l : ℝ)))) *
                  (2 * (F q q : ℝ) / (q : ℝ))) / (q : ℝ) - 2 / ((max q l : ℕ) : ℝ))
                (fun l q => if l ≤ q then 1 / ((q : ℝ) * ((q : ℝ) + 1)) else 0)) → S ≤ M)
        (Tail : ℝ → ℝ → ℝ → ℝ → Prop)
        (hTail : ∀ a l r M, Tail a l r M ↔
          ∀ u : ℝ, l < u → u ≤ r → ∃ h c : ℝ, u ≤ h ∧ h ≤ 1 / 3 ∧ 0 ≤ c ∧ c ≤ 1 ∧
            (∀ d m : ℕ, (m : ℝ) ≤ (1 - u) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M) :
        Cap (7 / 3) (9 / 32) (13 / 20) (63 / 500) ∧ Cap (7 / 3) (3 / 10) (19 / 23) (63 / 500) ∧
        Tail (7 / 3) (3 / 13) (3 / 10) (63 / 500) ∧ Tail (7 / 3) (3 / 13) (3 / 10) (139 / 1000) := by
      classical
      have hLinearCertificate : ∀ (x z D : ℕ → ℝ) (S h c gamma : ℝ)
      (hCase : (h = 9 / 32 ∧ c = 13 / 20 ∧ gamma = 1) ∨ (h = 3 / 10 ∧ c = 19 / 23 ∧ gamma = 1 / 2))
      (hX : ∀ r < 6, 0 ≤ x r) (hZ : ∀ r < 6, z r = ∑ s ∈ Finset.range (r + 1), x s)
      (hMass : z 5 ≤ h)
      (hLines : ∀ r < 3, 0 ≤ D r ∧ gamma * (z r - 1 / 4) ≤ D r ∧
        (z r ≤ 1 / 24 → 3 * z r ≤ D r) ∧ (1 / 24 ≤ z r → (3 / 5) * (1 / 4 - z r) ≤ D r) ∧
        (z r ≤ 1 / 8 → z r ≤ D r) ∧ (1 / 8 ≤ z r → 1 / 4 - z r ≤ D r) ∧
        (z r ≤ 1 / 12 → (3 / 2) * z r ≤ D r) ∧ (1 / 12 ≤ z r → (3 / 4) * (1 / 4 - z r) ≤ D r)),
        (fun A : ℕ → ℕ → ℝ =>
        (∀ (ell : ℕ), 1 ≤ ell → ell ≤ 4 → ∀ g : ℝ, (g = gamma ∨ g = 0) →
          (fun M : ℝ =>
            S ≤ g / 16 + g * (h - 1 / 4) / 513 + M * (h - z 5) +
              (∑ r ∈ Finset.range 6, (A ell (r + 1) - g / ((max (r + 1) 4 : ℕ) : ℝ)) * x r) -
              ∑ r ∈ Finset.range 3, (if ell ≤ r + 1 then
                1 / ((((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1))) else 0) * D r)
            (5 / 12 - g / 8)) → S ≤ 63 / 500)
        (fun ell j => (7 / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (ell : ℝ)))) *
          (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j ell : ℕ) : ℝ)) := by
        intro x z D S h c gamma hCase hX hZ hMass hLines
        classical
        intro hReduced
        have hF1 : F 1 1 = 0 := by rw [hF]; norm_num [Finset.sum_range_succ]
        have hF2 : F 2 2 = 1 := by rw [hF]; norm_num [Finset.sum_range_succ]
        have hF3 : F 3 3 = 2 := by rw [hF]; norm_num [Finset.sum_range_succ]
        have hF4 : F 4 4 = 4 := by rw [hF]; norm_num [Finset.sum_range_succ]
        have hF5 : F 5 5 = 5 := by rw [hF]; norm_num [Finset.sum_range_succ]
        have hF6 : F 6 6 = 7 := by rw [hF]; norm_num [Finset.sum_range_succ]
        have hx0 := hX 0 (by norm_num)
        have hx1 := hX 1 (by norm_num)
        have hx2 := hX 2 (by norm_num)
        have hx3 := hX 3 (by norm_num)
        have hx4 := hX 4 (by norm_num)
        have hx5 := hX 5 (by norm_num)
        have hPrefix0 := hZ 0 (by norm_num)
        have hPrefix1 := hZ 1 (by norm_num)
        have hPrefix2 := hZ 2 (by norm_num)
        have hPrefix5 := hZ 5 (by norm_num)
        norm_num [Finset.sum_range_succ] at hPrefix0 hPrefix1 hPrefix2 hPrefix5
        have h01 : z 0 ≤ z 1 := by linarith
        have h12 : z 1 ≤ z 2 := by linarith
        obtain ⟨_, hG0, hSmall0, hLarge0, _, _, _, _⟩ := hLines 0 (by norm_num)
        obtain ⟨_, hG1, _, hLarge1, hMiddle1, hMiddleLarge1, hHalf1, _⟩ := hLines 1 (by norm_num)
        obtain ⟨_, hG2, _, hLarge2, _, hMiddleLarge2, hHalf2, hHalfLarge2⟩ := hLines 2 (by norm_num)
        norm_num [Finset.sum_range_succ, hF1, hF2, hF3, hF4, hF5, hF6] at hReduced
        have hFull1 := (hReduced 1 (by norm_num) (by norm_num)).1
        have hZero1 := (hReduced 1 (by norm_num) (by norm_num)).2
        have hFull2 := (hReduced 2 (by norm_num) (by norm_num)).1
        have hZero2 := (hReduced 2 (by norm_num) (by norm_num)).2
        have hFull3 := (hReduced 3 (by norm_num) (by norm_num)).1
        have hZero3 := (hReduced 3 (by norm_num) (by norm_num)).2
        have hFull4 := (hReduced 4 (by norm_num) (by norm_num)).1
        have hZero4 := (hReduced 4 (by norm_num) (by norm_num)).2
        rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · norm_num [min_def, max_def] at hFull1 hFull2 hFull3 hZero1 hZero2 hZero3
          by_cases hFirst : 1 / 24 ≤ z 0
          · have hb0 := hLarge0 hFirst
            have hb1 := hLarge1 (hFirst.trans h01)
            have hb2 := hLarge2 ((hFirst.trans h01).trans h12)
            have hCut1 := hFull1
            linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
              hFirst, hb0, hb1, hb2, hG0, hG1, hG2, hCut1]
          · have hFirstLow := lt_of_not_ge hFirst
            have hb0 := hSmall0 hFirstLow.le
            by_cases hSecond : 1 / 8 ≤ z 1
            · have hb1 := hMiddleLarge1 hSecond
              have hb2 := hMiddleLarge2 (hSecond.trans h12)
              have hCut1 := hFull1
              have hCut2 := hFull2
              linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
                hFirstLow, hSecond, hb0, hb1, hb2, hG1, hG2, hCut1, hCut2]
            · have hSecondLow := lt_of_not_ge hSecond
              by_cases hThird : 1 / 12 ≤ z 2
              · have hb1 := hMiddle1 hSecondLow.le
                have hb2 := hHalfLarge2 hThird
                have hCut1 := hFull1
                have hCut2 := hFull2
                have hCut3 := hFull3
                linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
                  hFirstLow, hSecondLow, hThird, hb0, hb1, hb2, hG2, hCut1, hCut2, hCut3]
              · have hThirdLow := lt_of_not_ge hThird
                have hb1 := hHalf1 (h12.trans hThirdLow.le)
                have hb2 := hHalf2 hThirdLow.le
                have hCut1 := hZero1
                have hCut2 := hZero2
                have hCut3 := hZero3
                linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
                  hFirstLow, hSecondLow, hThirdLow, hb0, hb1, hb2, hCut1, hCut2, hCut3]
        · norm_num [min_def, max_def] at hFull1 hFull2 hFull3 hFull4 hZero1 hZero2 hZero4
          by_cases hFirst : 1 / 24 ≤ z 0
          · have hb0 := hLarge0 hFirst
            have hb1 := hLarge1 (hFirst.trans h01)
            have hb2 := hLarge2 ((hFirst.trans h01).trans h12)
            have hCut1 := hFull1
            linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
              hFirst, hb0, hb1, hb2, hG0, hG1, hG2, hCut1]
          · have hFirstLow := lt_of_not_ge hFirst
            have hb0 := hSmall0 hFirstLow.le
            by_cases hSecond : 1 / 8 ≤ z 1
            · have hb1 := hMiddleLarge1 hSecond
              have hb2 := hMiddleLarge2 (hSecond.trans h12)
              have hCut1 := hFull1
              have hCut2 := hFull2
              linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
                hFirstLow, hSecond, hb0, hb1, hb2, hG1, hG2, hCut1, hCut2]
            · have hSecondLow := lt_of_not_ge hSecond
              by_cases hThird : 1 / 12 ≤ z 2
              · have hb1 := hMiddle1 hSecondLow.le
                have hb2 := hHalfLarge2 hThird
                have hCut1 := hFull1
                have hCut2 := hFull2
                have hCut3 := hFull3
                have hCut4 := hFull4
                linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
                  hFirstLow, hSecondLow, hThird, hb0, hb1, hb2, hG2, hCut1, hCut2, hCut3, hCut4]
              · have hThirdLow := lt_of_not_ge hThird
                have hb1 := hHalf1 (h12.trans hThirdLow.le)
                have hb2 := hHalf2 hThirdLow.le
                have hCut1 := hZero1
                have hCut2 := hZero2
                have hCut4 := hZero4
                linarith only [hx0, hx1, hx2, hx3, hx4, hx5, hPrefix0, hPrefix1, hPrefix2, hPrefix5, hMass,
                  hFirstLow, hSecondLow, hThirdLow, hb0, hb1, hb2, hCut1, hCut2, hCut4]
      have hCapE (h c gamma : ℝ)
          (hCase : (h = 9 / 32 ∧ c = 13 / 20 ∧ gamma = 1) ∨ (h = 3 / 10 ∧ c = 19 / 23 ∧ gamma = 1 / 2)) :
          Cap (7 / 3) h c (63 / 500) := by
        have hParams : 1 / 4 ≤ h ∧ h ≤ 3 / 10 ∧ 0 ≤ c ∧ c ≤ 1 ∧
            0 ≤ gamma ∧ gamma ≤ 1 ∧ (gamma ≤ 1 / 2 ∨ h ≤ 9 / 32) := by
          rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
        obtain ⟨hhLo, hhHi, hc0, hc1, hg0, hg1, hEligible⟩ := hParams
        apply (hCap _ _ _ _).mpr
        intro d T S x m hT hX hMass hZ hCuts
        let z (r : ℕ) : ℝ := (m r : ℝ) / (2 : ℝ) ^ d
        let D (r : ℕ) : ℝ := (B d (m r) : ℝ) / (2 : ℝ) ^ d - 2 * z r
        obtain ⟨hData, _, hZcap, _, hReduction⟩ :=
          long_table_e_exact_adjusted_tail_and_six_mass_reduction F B hF hB d T hT S h c
            hhLo hhHi hc0 hc1 x m hX hMass hZ hCuts
        have hLines (r : ℕ) (hr : r < 3) :
            0 ≤ D r ∧ gamma * (z r - 1 / 4) ≤ D r ∧
            (z r ≤ 1 / 24 → 3 * z r ≤ D r) ∧ (1 / 24 ≤ z r → (3 / 5) * (1 / 4 - z r) ≤ D r) ∧
            (z r ≤ 1 / 8 → z r ≤ D r) ∧ (1 / 8 ≤ z r → 1 / 4 - z r ≤ D r) ∧
            (z r ≤ 1 / 12 → (3 / 2) * z r ≤ D r) ∧ (1 / 12 ≤ z r → (3 / 4) * (1 / 4 - z r) ≤ D r) := by
          have hSmall : z r ≤ 3 / 10 := ((hData r (by omega)).2.2.1).trans hhHi
          obtain ⟨hNonneg, _, hSlope, hSlopeSharp, h1, h2, h3, h4, h5, h6⟩ :=
            long_table_e_exact_dyadic_boundary_defect_lines F B hF hB d (m r) hSmall
          refine ⟨hNonneg, ?_, h1, h2, h3, h4, h5, h6⟩
          by_cases hAbove : 1 / 4 ≤ z r
          · have hzNonneg := sub_nonneg.mpr hAbove
            rcases hEligible with hGammaSmall | hHsmall
            · exact (mul_le_mul_of_nonneg_right hGammaSmall hzNonneg).trans (by linarith)
            · exact (mul_le_mul_of_nonneg_right hg1 hzNonneg).trans
                (by simpa only [one_mul] using hSlopeSharp (((hData r (by omega)).2.2.1).trans hHsmall))
          · exact (mul_nonpos_of_nonneg_of_nonpos hg0 (by linarith)).trans hNonneg
        apply hLinearCertificate x z D S h c gamma hCase
          (fun r hr => (hData r hr).1) (fun r hr => (hData r hr).2.2.2) hZcap hLines
        intro ell hEll hEll4 g hg
        rcases hg with hgEq | hgEq
        · rw [hgEq]
          exact (hReduction gamma hg0 hg1 hEligible ell hEll hEll4).2
        · rw [hgEq]
          exact (hReduction 0 le_rfl (by norm_num) (Or.inl (by norm_num)) ell hEll hEll4).2
      have hELow := hCapE (9 / 32) (13 / 20) 1 (by norm_num)
      have hEHigh := hCapE (3 / 10) (19 / 23) (1 / 2) (by norm_num)
      obtain ⟨_, _, _, _, hRatioLow, hRatioHigh⟩ :=
        long_dyadic_boundary_quarter_identities_and_c_e_ratios F B hF hB
      have hETail : Tail (7 / 3) (3 / 13) (3 / 10) (63 / 500) := by
        apply (hTail _ _ _ _).mpr
        intro u hLower hUpper
        by_cases hFit : u ≤ 9 / 32
        · exact ⟨9 / 32, 13 / 20, hFit, by norm_num, by norm_num, by norm_num,
            hRatioLow u hLower.le, hELow⟩
        · exact ⟨3 / 10, 19 / 23, hUpper, by norm_num, by norm_num, by norm_num,
            hRatioHigh u (lt_of_not_ge hFit).le, hEHigh⟩
      refine ⟨hELow, hEHigh, hETail, ?_⟩
      apply (hTail _ _ _ _).mpr
      intro u hLower hUpper
      obtain ⟨h, c, hFit, hh, hc0, hc1, hRatio, hCapE'⟩ :=
        (hTail _ _ _ _).mp hETail u hLower hUpper
      refine ⟨h, c, hFit, hh, hc0, hc1, hRatio, (hCap _ _ _ _).mpr ?_⟩
      intro d T S x m hT hX hMass hZ hCuts
      exact ((hCap _ _ _ _).mp hCapE' d T S x m hT hX hMass hZ hCuts).trans (by norm_num)
theorem long_analytic_table_c_full_cap_and_covered (F B : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j =
          ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2)
        (hB : ∀ d j : ℕ, B d j = d * j - 2 * F d j) :
        (fun Cap : ℝ → ℝ → ℝ → ℝ → Prop =>
          (fun Covered : ℝ → ℝ → ℝ → ℝ → Prop =>
            (∀ u : ℝ, 0 ≤ u → u ≤ 1 / 3 → Cap (7 / 3) u (2 * u / (1 - u)) (139 / 1000)) ∧
            Covered (7 / 3) (1 / 3) 0 (139 / 1000))
            (fun a hmax b0 M => ∀ u beta : ℝ, 0 ≤ u → u ≤ hmax → u ≤ beta → beta ≤ 1 / 3 → b0 ≤ beta →
              ∃ h c : ℝ, 0 < h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧ 0 ≤ c ∧ c ≤ 1 ∧
                (∀ d m : ℕ, (m : ℝ) ≤ (1 - beta) * (2 : ℝ) ^ d →
                  c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M))
          (fun a h c M => ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
              (∀ i < T, 0 ≤ x i) → (∑ i ∈ Finset.range T, x i) ≤ h →
              (∀ i < T, m i ≤ 2 ^ d ∧ (m i : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (i + 1), x s) →
              (∀ ell : ℕ, 1 ≤ ell → ell ≤ 512 →
                (fun (coeff Ecut : ℕ → ℕ → ℝ) =>
                  S ≤ ∑ i ∈ Finset.range T, (coeff ell (i + 1) * x i - Ecut ell (i + 1) *
                    ((B d (m i) : ℝ) / (2 : ℝ) ^ d - 2 * ((m i : ℝ) / (2 : ℝ) ^ d))))
                  (fun l j => (a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
                    (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
                  (fun l j => if l ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0)) → S ≤ M) := by
    classical
    let Cap (a h c M : ℝ) : Prop :=
      ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
            (∀ i < T, 0 ≤ x i) → (∑ i ∈ Finset.range T, x i) ≤ h →
            (∀ i < T, m i ≤ 2 ^ d ∧ (m i : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (i + 1), x s) →
            (∀ ell : ℕ, 1 ≤ ell → ell ≤ 512 →
              (fun (coeff Ecut : ℕ → ℕ → ℝ) =>
                S ≤ ∑ i ∈ Finset.range T, (coeff ell (i + 1) * x i - Ecut ell (i + 1) *
                  ((B d (m i) : ℝ) / (2 : ℝ) ^ d - 2 * ((m i : ℝ) / (2 : ℝ) ^ d))))
                (fun l j => (a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
                  (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
                (fun l j => if l ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0)) → S ≤ M
    let Covered (a hmax b0 M : ℝ) : Prop :=
      ∀ u beta : ℝ, 0 ≤ u → u ≤ hmax → u ≤ beta → beta ≤ 1 / 3 → b0 ≤ beta →
            ∃ h c : ℝ, 0 < h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧ 0 ≤ c ∧ c ≤ 1 ∧
              (∀ d m : ℕ, (m : ℝ) ≤ (1 - beta) * (2 : ℝ) ^ d →
                c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M
    change (∀ u : ℝ, 0 ≤ u → u ≤ 1 / 3 → Cap (7 / 3) u (2 * u / (1 - u)) (139 / 1000)) ∧
      Covered (7 / 3) (1 / 3) 0 (139 / 1000)
    obtain ⟨_, hQuarter, hHalf, hRatio, _, _⟩ :=
      long_dyadic_boundary_quarter_identities_and_c_e_ratios F B hF hB
    have cRange (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 3) :
        0 ≤ 2 * u / (1 - u) ∧ 2 * u / (1 - u) ≤ 1 := by
      have hPos : 0 < 1 - u := by linarith
      exact ⟨div_nonneg (by linarith) hPos.le, (div_le_iff₀ hPos).mpr (by linarith)⟩
    have capAll (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1 / 3) :
        Cap (7 / 3) u (2 * u / (1 - u)) (139 / 1000) := by
      intro d T S x m hT hX hMass hm hAllCuts
      let D : ℝ := (2 : ℝ) ^ d
      let z (j : ℕ) : ℝ := (j : ℝ) / D
      let phi (j : ℕ) : ℝ := (B d j : ℝ) / D
      let defect (j : ℕ) : ℝ := phi j - 2 * z j
      let U (i : ℕ) : ℝ := defect (m i)
      let R : ℝ := (∑ i ∈ Finset.range T, x i) - x 0 - x 1
      let c : ℝ := 2 * u / (1 - u)
      let A (l j : ℕ) : ℝ :=
        ((7 / 3 : ℝ) + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
          (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
      let Ecut (l j : ℕ) : ℝ := if l ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0
      have hD : 0 < D := pow_pos (by norm_num) d
      have hz0 (j : ℕ) : 0 ≤ z j := div_nonneg (Nat.cast_nonneg _) hD.le
      have hZ (i : ℕ) (hi : i < T) : z (m i) = ∑ r ∈ Finset.range (i + 1), x r := (hm i hi).2
      have hzLe (i : ℕ) (hi : i < T) : z (m i) ≤ u := by
        change (m i : ℝ) / (2 : ℝ) ^ d ≤ u
        rw [(hm i hi).2]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hi))
          (fun r hr _ => hX r (Finset.mem_range.mp hr))).trans hMass
      obtain ⟨hMinor, hTwice⟩ := long_folded_profile_minorizes_dyadic_boundary F B hF hB
      have hU (i : ℕ) (hi : i < T) : 0 ≤ U i := by
        exact sub_nonneg.mpr ((hTwice 0 (z (m i)) (hz0 (m i)) ((hzLe i hi).trans hu)).trans
          (hMinor 0 d (m i) (hm i hi).1))
      have hFourDensity (j : ℕ) : z (4 * j) = 4 * z j := by
        unfold z
        push_cast
        ring
      have hDefQuarter (j : ℕ) (hj : z j ≤ 1 / 6) : 4 * defect j = phi (4 * j) := by
        have hj' : z j ≤ 1 / 4 := hj.trans (by norm_num)
        have hmReal : (j : ℝ) ≤ (1 / 4 : ℝ) * D := (div_le_iff₀ hD).mp hj'
        have hMul : 4 * (j : ℝ) ≤ D := by linarith
        change (4 : ℝ) * (j : ℝ) ≤ (2 : ℝ) ^ d at hMul
        have hmNat : 4 * j ≤ 2 ^ d := by exact_mod_cast hMul
        have hRaw : 4 * (B d j : ℝ) = 8 * (j : ℝ) + (B d (4 * j) : ℝ) := by
          exact_mod_cast hQuarter d j hmNat
        unfold defect phi z
        calc
          _ = (4 * (B d j : ℝ) - 8 * (j : ℝ)) / D := by ring
          _ = _ := by rw [hRaw]; ring
      have hSlope (j : ℕ) (hj : z j ≤ 1 / 6) : z j ≤ defect j := by
        have h := (long_dyadic_boundary_three_and_nine_fourths_small_density_bounds F B hF hB d j).1 hj
        change 3 * z j ≤ phi j at h
        unfold defect
        linarith
      have hSmall (j : ℕ) (hj : z j ≤ 1 / 24) : 3 * z j ≤ defect j := by
        have hq := hDefQuarter j (hj.trans (by norm_num))
        have h4 : z (4 * j) ≤ 1 / 6 := by rw [hFourDensity]; linarith
        have h := (long_dyadic_boundary_three_and_nine_fourths_small_density_bounds F B hF hB d (4 * j)).1 h4
        change 3 * z (4 * j) ≤ phi (4 * j) at h
        rw [hFourDensity] at h
        linarith only [hq, h]
      have hMiddle (j : ℕ) (hj0 : 1 / 24 ≤ z j) (hj1 : z j ≤ 1 / 6) : 1 / 8 ≤ defect j := by
        have hLo : 1 / 6 ≤ z (4 * j) := by rw [hFourDensity]; linarith
        have hHi : z (4 * j) ≤ 5 / 6 := by rw [hFourDensity]; linarith
        have h : (1 / 2 : ℝ) ≤ phi (4 * j) := hHalf d (4 * j) hLo hHi
        linarith only [h, hDefQuarter j hj1]
      have hLarge (i : ℕ) (hi : i < T) (hiLow : 1 / 6 ≤ z (m i)) :
          1 / 2 ≤ U i + 2 * z (m i) := by
        have hiHigh : z (m i) ≤ 5 / 6 := (hzLe i hi).trans (hu.trans (by norm_num))
        have h : (1 / 2 : ℝ) ≤ phi (m i) := hHalf d (m i) hiLow hiHigh
        unfold U defect
        linarith
      have h0 : 0 < T := by omega
      have h1 : 1 < T := by omega
      have hzFirst : z (m 0) = x 0 := by simpa [Finset.sum_range_succ] using hZ 0 h0
      have hzSecond : z (m 1) = x 0 + x 1 := by simpa [Finset.sum_range_succ] using hZ 1 h1
      have hSubCut (l : ℕ) (hl : l = 1 ∨ l = 2 ∨ l = 4) :
          S ≤ ∑ i ∈ Finset.range T, (A l (i + 1) * x i - Ecut l (i + 1) * U i) := by
        have hLower : 1 ≤ l := by rcases hl with rfl | rfl | rfl <;> norm_num
        have hUpper : l ≤ 512 := by rcases hl with rfl | rfl | rfl <;> norm_num
        exact hAllCuts l hLower hUpper
      obtain ⟨hR, hOne, hTwo, hThree⟩ :=
        long_table_c_residual_finite_cut_reduction_to_leading_masses
          F hF c S (cRange u hu0 hu).1 (cRange u hu0 hu).2 T (by omega) x U hX hU hSubCut
      have hMassR : x 0 + x 1 + R ≤ u := by unfold R; linarith only [hMass]
      have hdSmall (hx : x 0 ≤ 1 / 24) : 3 * x 0 ≤ U 0 := by
        have h := hSmall (m 0) (hzFirst.symm ▸ hx)
        simpa only [hzFirst] using h
      have hdMiddle (hlo : 1 / 24 ≤ x 0) (hhi : x 0 ≤ 1 / 6) : 1 / 8 ≤ U 0 :=
        hMiddle (m 0) (hzFirst.symm ▸ hlo) (hzFirst.symm ▸ hhi)
      have hdLarge (hx : 1 / 6 ≤ x 0) : 1 / 2 ≤ U 0 + 2 * x 0 := by
        simpa only [hzFirst] using hLarge 0 h0 (hzFirst.symm ▸ hx)
      have heSmall (hx : x 0 + x 1 ≤ 1 / 6) : x 0 + x 1 ≤ U 1 := by
        simpa only [hzSecond] using hSlope (m 1) (hzSecond.symm ▸ hx)
      have heLarge (hx : 1 / 6 ≤ x 0 + x 1) : 1 / 2 ≤ U 1 + 2 * (x 0 + x 1) := by
        simpa only [hzSecond] using hLarge 1 h1 (hzSecond.symm ▸ hx)
      have hScalar : S ≤ 5 / 36 ∧ (5 / 36 : ℝ) < 139 / 1000 :=
        long_table_c_four_region_scalar_score_bound u (x 0) (x 1) R (U 0) (U 1) S
          hu0 hu (hX 0 h0) (hX 1 h1) hR hMassR (hU 0 h0) (hU 1 h1)
          hdSmall hdMiddle hdLarge heSmall heLarge hOne hTwo hThree
      exact hScalar.1.trans hScalar.2.le
    refine ⟨capAll, ?_⟩
    intro u beta hu0 hu huBeta hBeta _
    by_cases huEq : u = 0
    · have hEarly : Cap (7 / 3) (3 / 13) 0 (139 / 1000) :=
        (long_analytic_early_unit_cut_caps_for_tables_a_b_c_e F B hF hB).2.2.2.1
      refine ⟨3 / 13, 0, by norm_num, by norm_num, by rw [huEq]; norm_num, le_rfl, zero_le_one, ?_, hEarly⟩
      intro d m hm
      simp
    · have huPos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm huEq)
      exact ⟨u, 2 * u / (1 - u), huPos, hu, le_rfl, (cRange u hu0 hu).1, (cRange u hu0 hu).2,
        hRatio u beta hu0 hu huBeta hBeta, capAll u hu0 hu⟩
theorem longcert_tree_valid_inclusive_split_box_chain_coverage (H : Nat) (t : LongCert.Tree) (low high z : Fin H → Nat) : LongCert.Tree.valid H t = true → (∀ i : Fin H, low i ≤ z i ∧ z i ≤ high i) → (∀ i k : Fin H, i.val ≤ k.val → z i ≤ z k) → LongCert.Tree.rec (fun (_weights : List (Nat × Nat)) (low0 high0 z0 : Fin H → Nat) => ∀ i : Fin H, low0 i ≤ z0 i ∧ z0 i ≤ high0 i) (fun (j s : Nat) (left right : LongCert.Tree) (ihL ihR : (Fin H → Nat) → (Fin H → Nat) → (Fin H → Nat) → Prop) (low0 high0 z0 : Fin H → Nat) => ihL low0 (fun i : Fin H => if i.val + 1 ≤ j then min (high0 i) s else high0 i) z0 ∨ ihR (fun i : Fin H => if j ≤ i.val + 1 then max (low0 i) s else low0 i) high0 z0) t low high z := by
    intro hvalid hbox hchain
    revert hchain
    revert hbox
    revert hvalid
    revert z
    revert high
    revert low
    induction t with
    | leaf weights =>
        intro low high z hvalid hbox hchain
        exact hbox
    | node j s left right ihL ihR =>
        intro low high z hvalid hbox hchain
        simp [LongCert.Tree.valid] at hvalid
        rcases hvalid with ⟨⟨⟨⟨hjpos, hjH⟩, _hs⟩, hlv⟩, hrv⟩
        let ji : Fin H := ⟨j - 1, by omega⟩
        rcases le_total (z ji) s with hzs | hsz
        · let highL : Fin H → Nat := fun i => if i.val + 1 ≤ j then min (high i) s else high i
          have hboxL : ∀ i : Fin H, low i ≤ z i ∧ z i ≤ highL i := by
            intro i
            constructor
            · exact (hbox i).1
            · dsimp [highL]
              by_cases hi : i.val + 1 ≤ j
              · simp only [if_pos hi]
                apply le_min
                · exact (hbox i).2
                · have hil : i.val ≤ ji.val := by
                    dsimp [ji]
                    omega
                  exact le_trans (hchain i ji hil) hzs
              · simp only [if_neg hi]
                exact (hbox i).2
          exact Or.inl (ihL low highL z hlv hboxL hchain)
        · let lowR : Fin H → Nat := fun i => if j ≤ i.val + 1 then max (low i) s else low i
          have hboxR : ∀ i : Fin H, lowR i ≤ z i ∧ z i ≤ high i := by
            intro i
            constructor
            · dsimp [lowR]
              by_cases hi : j ≤ i.val + 1
              · simp only [if_pos hi]
                apply max_le
                · exact (hbox i).1
                · have hji : ji.val ≤ i.val := by
                    dsimp [ji]
                    omega
                  exact le_trans hsz (hchain ji i hji)
              · simp only [if_neg hi]
                exact (hbox i).1
            · exact (hbox i).2
          exact Or.inr (ihR lowR high z hrv hboxR hchain)
theorem longcert_a01_knot_and_slack_exact (profile : ℕ → ℚ → ℚ) (hprofile0 : ∀ z : ℚ, profile 0 z = min (2 * min z (1 - z)) (1 - min z (1 - z))) (hprofilestep : ∀ (d : ℕ) (z : ℚ), profile (d + 1) z = min z (1 - z) + profile d (2 * min z (1 - z)) / 2) : LongCert.gridNum 3 1 8 = [0, 2, 3, 4] ∧ LongCert.gridNum 3 1 8 ++ [6] = [0, 2, 3, 4, 6] ∧ [(48 : ℚ) * (profile 3 0 - 2 * 0), (48 : ℚ) * (profile 3 (1 / 24) - 2 * (1 / 24)), (48 : ℚ) * (profile 3 (1 / 16) - 2 * (1 / 16)), (48 : ℚ) * (profile 3 (1 / 12) - 2 * (1 / 12)), (48 : ℚ) * (profile 3 (1 / 8) - 2 * (1 / 8))] = [0, 6, 6, 8, 6] := by
    constructor
    · rfl
    · constructor
      · rfl
      · norm_num [hprofile0, hprofilestep, min_def]
theorem long_terminal_cap_and_first_omitted_difference (F : ℕ → ℕ → ℕ) (hF : ∀ d j : ℕ, F d j = ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2) (cuts : Finset ℕ) (weight : ℕ → ℝ) (a c M : ℝ) (H T : ℕ) (aSeq : ℕ → ℝ) (x : ℕ → ℝ) (massCap : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hc1 : c ≤ 1) (hM : 0 ≤ M) (hH0 : 0 < H) (hH : H < 512) (hT : 512 ≤ T) (hIndices : ∀ l ∈ cuts, 1 ≤ l ∧ l ≤ 512) (hWeight : ∀ l ∈ cuts, 0 ≤ weight l) (hNorm : ∑ l ∈ cuts, weight l = 1) (hFloor : (a + 7) / 512 ≤ M) (hA : ∀ j : ℕ, aSeq j = ∑ l ∈ cuts, weight l * ((a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) * (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))) (hFinite : ∀ j, H < j → j ≤ 512 → aSeq j ≤ M) (hx : ∀ i, i < T → 0 ≤ x i) (hMass : ∑ i ∈ Finset.range T, x i ≤ massCap) : (∀ j, H < j → aSeq j ≤ M) ∧ (∑ i ∈ Finset.range T, x i * aSeq (i + 1) ≤ M * massCap + ∑ i ∈ Finset.range (H - 1), (aSeq (i + 1) - aSeq (i + 2)) * (∑ r ∈ Finset.range (i + 1), x r) + (aSeq H - M) * (∑ r ∈ Finset.range H, x r)) := by
    have hFiniteWeighted : ∀ j', H < j' → j' ≤ 512 →
        (∑ l ∈ cuts, weight l *
          ((a + (1 - c * min 1 (max 0 (2 - (j' : ℝ) / (l : ℝ)))) *
            (2 * (F j' j' : ℝ) / (j' : ℝ))) / (j' : ℝ) -
            2 / ((max j' l : ℕ) : ℝ))) ≤ M := by
      intro j' hj' hj'512
      rw [← hA j']
      exact hFinite j' hj' hj'512
    have hWeightedTail : ∀ j, H < j →
        (∑ l ∈ cuts, weight l *
          ((a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
            (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) -
            2 / ((max j l : ℕ) : ℝ))) ≤ M :=
      Frankl.Literature.long_real_mixture_coefficient_tail_cap_from_bit_sums
        F hF cuts weight a c M H ha hc hc1 hM hH hIndices hWeight hNorm hFloor
        hFiniteWeighted
    have htailCap : ∀ j, H < j → aSeq j ≤ M := by
      intro j hj
      rw [hA j]
      exact hWeightedTail j hj
    have htel : ∀ K : ℕ,
        (∑ i ∈ Finset.range (K + 1), x i * (aSeq (i + 1) - M)) =
          (∑ i ∈ Finset.range K,
            (aSeq (i + 1) - aSeq (i + 2)) *
              (∑ r ∈ Finset.range (i + 1), x r)) +
          (aSeq (K + 1) - M) *
            (∑ r ∈ Finset.range (K + 1), x r) := by
      intro K
      induction K with
      | zero =>
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
          ring
      | succ K ih =>
          have hL := Finset.sum_range_succ
            (fun i => x i * (aSeq (i + 1) - M)) (K + 1)
          have hR := Finset.sum_range_succ
            (fun i => (aSeq (i + 1) - aSeq (i + 2)) *
              (∑ r ∈ Finset.range (i + 1), x r)) K
          have hz := Finset.sum_range_succ x (K + 1)
          rw [hL, hR, hz, ih]
          ring
    have hHone : 1 ≤ H := by omega
    have htelH :
        (∑ i ∈ Finset.range H, x i * (aSeq (i + 1) - M)) =
          (∑ i ∈ Finset.range (H - 1),
            (aSeq (i + 1) - aSeq (i + 2)) *
              (∑ r ∈ Finset.range (i + 1), x r)) +
          (aSeq H - M) * (∑ r ∈ Finset.range H, x r) := by
      simpa [Nat.sub_add_cancel hHone] using htel (H - 1)
    have hHT : H < T := lt_of_lt_of_le hH hT
    have hHleT : H ≤ T := le_of_lt hHT
    have hsplit :
        (∑ i ∈ Finset.range T, x i * aSeq (i + 1)) =
          (∑ i ∈ Finset.range H, x i * aSeq (i + 1)) +
          (∑ i ∈ Finset.range (T - H),
            x (H + i) * aSeq (H + i + 1)) := by
      have h := Finset.sum_range_add
        (fun i => x i * aSeq (i + 1)) H (T - H)
      rw [Nat.add_sub_of_le hHleT] at h
      exact h
    have hXsplit :
        (∑ i ∈ Finset.range T, x i) =
          (∑ i ∈ Finset.range H, x i) +
          (∑ i ∈ Finset.range (T - H), x (H + i)) := by
      have h := Finset.sum_range_add x H (T - H)
      rw [Nat.add_sub_of_le hHleT] at h
      exact h
    have htailMass :
        (∑ i ∈ Finset.range (T - H), x (H + i)) ≤
          massCap - (∑ i ∈ Finset.range H, x i) := by
      linarith [hMass, hXsplit]
    have htailBound :
        (∑ i ∈ Finset.range (T - H),
          x (H + i) * aSeq (H + i + 1)) ≤
          M * (∑ i ∈ Finset.range (T - H), x (H + i)) := by
      calc
        (∑ i ∈ Finset.range (T - H),
            x (H + i) * aSeq (H + i + 1)) ≤
            (∑ i ∈ Finset.range (T - H), x (H + i) * M) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i < T - H := Finset.mem_range.mp hi
          have hiT : H + i < T := by omega
          have hxi : 0 ≤ x (H + i) := hx (H + i) hiT
          have hci : aSeq (H + i + 1) ≤ M := htailCap (H + i + 1) (by omega)
          exact mul_le_mul_of_nonneg_left hci hxi
        _ = M * (∑ i ∈ Finset.range (T - H), x (H + i)) := by
          rw [mul_comm M (∑ i ∈ Finset.range (T - H), x (H + i))]
          exact (Finset.sum_mul (Finset.range (T - H))
            (fun i => x (H + i)) M).symm
    have htailBound2 :
        (∑ i ∈ Finset.range (T - H),
          x (H + i) * aSeq (H + i + 1)) ≤
          M * (massCap - ∑ i ∈ Finset.range H, x i) :=
      le_trans htailBound (mul_le_mul_of_nonneg_left htailMass hM)
    have hbound :
        (∑ i ∈ Finset.range T, x i * aSeq (i + 1)) ≤
          (∑ i ∈ Finset.range H, x i * aSeq (i + 1)) +
            M * (massCap - ∑ i ∈ Finset.range H, x i) := by
      rw [hsplit]
      simpa only [add_comm] using
        add_le_add_left htailBound2
          (∑ i ∈ Finset.range H, x i * aSeq (i + 1))
    have hsumDiff :
        (∑ i ∈ Finset.range H, x i * (aSeq (i + 1) - M)) =
          (∑ i ∈ Finset.range H, x i * aSeq (i + 1)) -
            M * (∑ i ∈ Finset.range H, x i) := by
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib]
      have hm :
          (∑ i ∈ Finset.range H, x i * M) =
            M * (∑ i ∈ Finset.range H, x i) := by
        rw [mul_comm M (∑ i ∈ Finset.range H, x i)]
        exact (Finset.sum_mul (Finset.range H) x M).symm
      rw [hm]
    have hprefixEq :
        (∑ i ∈ Finset.range H, x i * aSeq (i + 1)) +
            M * (massCap - ∑ i ∈ Finset.range H, x i) =
          M * massCap +
            (∑ i ∈ Finset.range H, x i * (aSeq (i + 1) - M)) := by
      rw [hsumDiff]
      ring
    exact ⟨htailCap, by
      calc
        (∑ i ∈ Finset.range T, x i * aSeq (i + 1)) ≤
            (∑ i ∈ Finset.range H, x i * aSeq (i + 1)) +
              M * (massCap - ∑ i ∈ Finset.range H, x i) := hbound
        _ = M * massCap +
              (∑ i ∈ Finset.range H, x i * (aSeq (i + 1) - M)) := hprefixEq
        _ = (M * massCap +
              (∑ i ∈ Finset.range (H - 1),
                (aSeq (i + 1) - aSeq (i + 2)) *
                  (∑ r ∈ Finset.range (i + 1), x r))) +
              (aSeq H - M) * (∑ r ∈ Finset.range H, x r) := by
          rw [htelH]
          ring⟩
theorem long_cert_scan_prefix_invariant (prior : List (Option Int)) (vals : List Int) (lo hi k n : Nat) (best : Option Int) : prior.length = n → vals.length = n → ((LongCert.scan prior vals lo hi k best).length = n ∧ ∀ i : Nat, i < n → (LongCert.scan prior vals lo hi k best).getD i none = List.foldl (fun (acc : Option Int) (j : Nat) => LongCert.stepMax acc (LongCert.cell (prior.getD j none) (vals.getD j 0) lo hi (k + j))) best (List.range (i + 1))) := by
    induction prior generalizing vals n k best with
    | nil =>
        intro hp hv
        cases vals with
        | nil =>
            have hn : n = 0 := hp.symm
            subst n
            constructor
            · rfl
            · intro i hi
              omega
        | cons v vs =>
            simp only [List.length_nil, List.length_cons] at hp hv
            omega
    | cons a xs ih =>
        intro hp hv
        cases vals with
        | nil =>
            simp only [List.length_cons, List.length_nil] at hp hv
            omega
        | cons v vs =>
            simp only [List.length_cons] at hp hv
            have hvs : vs.length = xs.length := by omega
            have hn : n = xs.length + 1 := by omega
            subst n
            let z : Option Int :=
              LongCert.stepMax best (LongCert.cell a v lo hi k)
            have hsc :
                LongCert.scan (a :: xs) (v :: vs) lo hi k best =
                  z :: LongCert.scan xs vs lo hi (k + 1) z := rfl
            have hrec :=
              ih (vals := vs) (n := xs.length) (k := k + 1) (best := z) rfl hvs
            rcases hrec with ⟨hlen, hidx⟩
            let f0 : Option Int → Nat → Option Int := fun acc j =>
              LongCert.stepMax acc
                (LongCert.cell ((a :: xs).getD j none)
                  ((v :: vs).getD j 0) lo hi (k + j))
            have hzero : f0 best 0 = z := by
              have h :
                  LongCert.stepMax best (LongCert.cell a v lo hi k) = z := rfl
              simpa only [f0, List.getD_cons_zero, Nat.add_zero] using h
            have hsplit : ∀ (m : Nat) (acc : Option Int),
                List.foldl f0 acc (List.range (m + 1)) =
                  List.foldl (fun acc j => f0 acc (Nat.succ j))
                    (f0 acc 0) (List.range m) := by
              intro m acc
              rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
            have hfun :
                (fun (acc : Option Int) (j : Nat) => f0 acc (Nat.succ j)) =
                  (fun (acc : Option Int) (j : Nat) =>
                    LongCert.stepMax acc
                      (LongCert.cell (xs.getD j none) (vs.getD j 0) lo hi
                        ((k + 1) + j))) := by
              funext acc j
              have hadd : k + Nat.succ j = (k + 1) + j := by omega
              simp only [f0, List.getD_cons_succ, hadd]
            constructor
            · rw [hsc, List.length_cons, hlen]
            · intro i hin
              cases i with
              | zero =>
                  change
                    (LongCert.scan (a :: xs) (v :: vs) lo hi k best).getD 0 none =
                      List.foldl f0 best (List.range (0 + 1))
                  rw [hsc, List.getD_cons_zero]
                  rw [hsplit 0 best, hzero]
                  simp only [List.range_zero, List.foldl_nil]
              | succ d =>
                  have hd : d < xs.length := by omega
                  change
                    (LongCert.scan (a :: xs) (v :: vs) lo hi k best).getD
                        (Nat.succ d) none =
                      List.foldl f0 best (List.range (Nat.succ d + 1))
                  rw [hsc, List.getD_cons_succ, hidx d hd]
                  rw [hsplit (Nat.succ d) best, hzero]
                  rw [hfun]
theorem long_exact_table_b_three_dyadic_mixture_endpoint_caps :
        (fun Good : ℝ → ℝ → ℝ → Prop =>
          Good (3 / 5) (2 / 3) (51 / 1000) ∧
          Good (8 / 13) (2 / 3) (243 / 5000) ∧
          Good (2 / 3) (3 / 5) (23 / 500))
          (fun c gamma M => ∃ (cuts : Finset ℕ) (weight : ℕ → ℝ),
            (∀ l ∈ cuts, ∃ p : ℕ, l = 2 ^ p) ∧
            (∀ l ∈ cuts, 1 ≤ l ∧ l ≤ 512) ∧
            (∀ l ∈ cuts, 0 ≤ weight l) ∧ (∑ l ∈ cuts, weight l) = 1 ∧
            (∀ q : ℕ, (∑ l ∈ cuts, weight l *
              (((1 / 3 : ℝ) + (1 - c * (if (2 : ℕ) ^ q ≤ l then 1 else 0)) * (q : ℝ)) /
                  ((2 ^ q : ℕ) : ℝ) - (2 + gamma) / ((max (2 ^ q) l : ℕ) : ℝ))) ≤ M)) := by
    classical
    let endpoint (c gamma : ℝ) (q l : ℕ) : ℝ :=
      ((1 / 3 : ℝ) + (1 - c * (if (2 : ℕ) ^ q ≤ l then 1 else 0)) * (q : ℝ)) /
        ((2 ^ q : ℕ) : ℝ) - (2 + gamma) / ((max (2 ^ q) l : ℕ) : ℝ)
    let Good (c gamma M : ℝ) : Prop :=
      ∃ (cuts : Finset ℕ) (weight : ℕ → ℝ),
        (∀ l ∈ cuts, ∃ p : ℕ, l = 2 ^ p) ∧
        (∀ l ∈ cuts, 1 ≤ l ∧ l ≤ 512) ∧
        (∀ l ∈ cuts, 0 ≤ weight l) ∧ (∑ l ∈ cuts, weight l) = 1 ∧
        (∀ q : ℕ, (∑ l ∈ cuts, weight l * endpoint c gamma q l) ≤ M)
    change Good (3 / 5) (2 / 3) (51 / 1000) ∧
      Good (8 / 13) (2 / 3) (243 / 5000) ∧ Good (2 / 3) (3 / 5) (23 / 500)
    let cuts : Finset ℕ := {2, 4, 8, 16, 32, 64}
    have sumCuts (f : ℕ → ℝ) :
        (∑ l ∈ cuts, f l) = f 2 + (f 4 + (f 8 + (f 16 + (f 32 + f 64)))) := by
      norm_num [cuts, Finset.sum_insert, Finset.sum_singleton]
    let weights (w2 w4 w8 w16 w32 w64 : ℝ) (l : ℕ) : ℝ :=
      if l = 2 then w2 / 1000 else if l = 4 then w4 / 1000 else if l = 8 then w8 / 1000
      else if l = 16 then w16 / 1000 else if l = 32 then w32 / 1000 else if l = 64 then w64 / 1000 else 0
    have weightedSum (w2 w4 w8 w16 w32 w64 : ℝ) (f : ℕ → ℝ) :
        (∑ l ∈ cuts, weights w2 w4 w8 w16 w32 w64 l * f l) =
          (w2 * f 2 + w4 * f 4 + w8 * f 8 + w16 * f 16 + w32 * f 32 + w64 * f 64) / 1000 := by
      rw [sumCuts]
      norm_num [weights]
      ring
    have supported (l : ℕ) (hl : l ∈ cuts) :
        l = 2 ∨ l = 4 ∨ l = 8 ∨ l = 16 ∨ l = 32 ∨ l = 64 := by
      change l ∈ ({2, 4, 8, 16, 32, 64} : Finset ℕ) at hl
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hl
    have supportFacts (l : ℕ) (hl : l ∈ cuts) : (∃ p : ℕ, l = 2 ^ p) ∧ 1 ≤ l ∧ l ≤ 64 := by
      rcases supported l hl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨1, rfl⟩, by norm_num⟩
      · exact ⟨⟨2, rfl⟩, by norm_num⟩
      · exact ⟨⟨3, rfl⟩, by norm_num⟩
      · exact ⟨⟨4, rfl⟩, by norm_num⟩
      · exact ⟨⟨5, rfl⟩, by norm_num⟩
      · exact ⟨⟨6, rfl⟩, by norm_num⟩
    let tail (gamma : ℝ) (q : ℕ) : ℝ := ((1 / 3 : ℝ) + (q : ℝ) - (2 + gamma)) / (2 : ℝ) ^ q
    have tailStep (gamma : ℝ) (hGamma : gamma ≤ 1) (q : ℕ) (hq : 7 ≤ q) :
        tail gamma (q + 1) ≤ tail gamma q := by
      have hqR : (7 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      unfold tail
      rw [Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) q, mul_comm ((2 : ℝ) ^ q), ← div_div]
      exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) _)
    have tailBound (gamma M : ℝ) (hGamma : gamma ≤ 1) (hBase : tail gamma 7 ≤ M)
        (q : ℕ) (hq : 7 ≤ q) : tail gamma q ≤ M := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
      clear hq
      induction r with
      | zero => simpa only [Nat.add_zero] using hBase
      | succ r ih =>
        have h := tailStep gamma hGamma (7 + r) (by omega)
        simpa only [Nat.succ_eq_add_one, Nat.add_assoc] using h.trans ih
    have certify (c gamma M : ℝ) (weight : ℕ → ℝ) (hGamma : gamma ≤ 1)
        (hNonneg : ∀ l ∈ cuts, 0 ≤ weight l)
        (hNorm : (∑ l ∈ cuts, weight l) = 1)
        (hSmall : ∀ q < 7, (∑ l ∈ cuts, weight l * endpoint c gamma q l) ≤ M)
        (hBase : tail gamma 7 ≤ M) : Good c gamma M := by
      refine ⟨cuts, weight, fun l hl => (supportFacts l hl).1,
        fun l hl => ⟨(supportFacts l hl).2.1, (supportFacts l hl).2.2.trans (by norm_num)⟩,
        hNonneg, hNorm, ?_⟩
      intro q
      by_cases hq : q < 7
      · exact hSmall q hq
      · have hq7 : 7 ≤ q := by omega
        have hPow7 : (2 : ℕ) ^ 7 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq7
        have hPow : 64 < (2 : ℕ) ^ q := by
          norm_num at hPow7
          omega
        have hPoint (l : ℕ) (hl : l ∈ cuts) : endpoint c gamma q l = tail gamma q := by
          have hLow : l < (2 : ℕ) ^ q := (supportFacts l hl).2.2.trans_lt hPow
          simp only [endpoint, tail, ite_eq_right (not_le_of_gt hLow), mul_zero, sub_zero, one_mul,
            max_eq_left hLow.le, Nat.cast_pow, Nat.cast_ofNat, sub_div]
        calc
          _ = ∑ l ∈ cuts, weight l * tail gamma q :=
            Finset.sum_congr rfl (fun l hl => by rw [hPoint l hl])
          _ = tail gamma q := by rw [← Finset.sum_mul, hNorm, one_mul]
          _ ≤ _ := tailBound gamma M hGamma hBase q hq7
    have smallCases (q : ℕ) (hq : q < 7) :
        q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by omega
    refine ⟨?_, ?_, ?_⟩
    · refine certify (3 / 5) (2 / 3) (51 / 1000) (weights 86 124 163 214 284 129) (by norm_num) ?_ ?_ ?_ ?_
      · intro l hl
        rcases supported l hl with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weights]
      · rw [sumCuts]
        norm_num [weights]
      · intro q hq
        rw [weightedSum]
        rcases smallCases q hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [endpoint]
      · norm_num [tail]
    · refine certify (8 / 13) (2 / 3) (243 / 5000) (weights 86 120 157 207 276 154) (by norm_num) ?_ ?_ ?_ ?_
      · intro l hl
        rcases supported l hl with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weights]
      · rw [sumCuts]
        norm_num [weights]
      · intro q hq
        rw [weightedSum]
        rcases smallCases q hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [endpoint]
      · norm_num [tail]
    · refine certify (2 / 3) (3 / 5) (23 / 500) (weights 85 109 143 191 258 214) (by norm_num) ?_ ?_ ?_ ?_
      · intro l hl
        rcases supported l hl with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weights]
      · rw [sumCuts]
        norm_num [weights]
      · intro q hq
        rw [weightedSum]
        rcases smallCases q hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [endpoint]
      · norm_num [tail]
theorem long_table_d_integer_cut_expansion (Y U V : ℕ → ℝ) (c h : ℝ)
    (hPair : (c = 15 / 17 ∧ h = 5 / 16) ∨ (c = 10 / 11 ∧ h = 1 / 3))
    (hRange : ∀ q < 9, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
    (hCuts : ∀ p < 9, (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 9,
        (((if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
          if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3) * Y q -
          (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ))))
    (hV : ∀ q < 6, V q ≤ U q) :
      (c = 15 / 17 ∧ h = 5 / 16 ∧
        3877 < -2048000 * Y 0 - 640000 * Y 1 - 128000 * Y 2 + 32000 * Y 3 + 64000 * Y 4 + 56000 * Y 5 + 40000 * Y 6 + 26000 * Y 7 + 16000 * Y 8 - 768000 * V 0 - 384000 * V 1 - 192000 * V 2 - 96000 * V 3 - 48000 * V 4 - 24000 * V 5 ∧
        65909 < 2816000 * Y 0 - 22400000 * Y 1 - 2176000 * Y 2 + 544000 * Y 3 + 1088000 * Y 4 + 952000 * Y 5 + 680000 * Y 6 + 442000 * Y 7 + 272000 * Y 8 - 6528000 * V 1 - 3264000 * V 2 - 1632000 * V 3 - 816000 * V 4 - 408000 * V 5 ∧
        65909 < 2816000 * Y 0 + 2176000 * Y 1 - 13696000 * Y 2 + 544000 * Y 3 + 1088000 * Y 4 + 952000 * Y 5 + 680000 * Y 6 + 442000 * Y 7 + 272000 * Y 8 - 3264000 * V 2 - 1632000 * V 3 - 816000 * V 4 - 408000 * V 5 ∧
        65909 < 2816000 * Y 0 + 2176000 * Y 1 + 1472000 * Y 2 - 8096000 * Y 3 + 1088000 * Y 4 + 952000 * Y 5 + 680000 * Y 6 + 442000 * Y 7 + 272000 * Y 8 - 1632000 * V 3 - 816000 * V 4 - 408000 * V 5 ∧
        65909 < 2816000 * Y 0 + 2176000 * Y 1 + 1472000 * Y 2 + 928000 * Y 3 - 4672000 * Y 4 + 952000 * Y 5 + 680000 * Y 6 + 442000 * Y 7 + 272000 * Y 8 - 816000 * V 4 - 408000 * V 5 ∧
        65909 < 2816000 * Y 0 + 2176000 * Y 1 + 1472000 * Y 2 + 928000 * Y 3 + 560000 * Y 4 - 2648000 * Y 5 + 680000 * Y 6 + 442000 * Y 7 + 272000 * Y 8 - 408000 * V 5 ∧
        65909 < 2816000 * Y 0 + 2176000 * Y 1 + 1472000 * Y 2 + 928000 * Y 3 + 560000 * Y 4 + 328000 * Y 5 - 1480000 * Y 6 + 442000 * Y 7 + 272000 * Y 8 ∧
        65909 < 2816000 * Y 0 + 2176000 * Y 1 + 1472000 * Y 2 + 928000 * Y 3 + 560000 * Y 4 + 328000 * Y 5 + 188000 * Y 6 - 818000 * Y 7 + 272000 * Y 8 ∧
        65909 < 2816000 * Y 0 + 2176000 * Y 1 + 1472000 * Y 2 + 928000 * Y 3 + 560000 * Y 4 + 328000 * Y 5 + 188000 * Y 6 + 106000 * Y 7 - 448000 * Y 8) ∨
      (c = 10 / 11 ∧ h = 1 / 3 ∧
        641 < -384000 * Y 0 - 120000 * Y 1 - 24000 * Y 2 + 6000 * Y 3 + 12000 * Y 4 + 10500 * Y 5 + 7500 * Y 6 + 4875 * Y 7 + 3000 * Y 8 - 144000 * V 0 - 72000 * V 1 - 36000 * V 2 - 18000 * V 3 - 9000 * V 4 - 4500 * V 5 ∧
        7051 < 384000 * Y 0 - 2760000 * Y 1 - 264000 * Y 2 + 66000 * Y 3 + 132000 * Y 4 + 115500 * Y 5 + 82500 * Y 6 + 53625 * Y 7 + 33000 * Y 8 - 792000 * V 1 - 396000 * V 2 - 198000 * V 3 - 99000 * V 4 - 49500 * V 5 ∧
        7051 < 384000 * Y 0 + 264000 * Y 1 - 1704000 * Y 2 + 66000 * Y 3 + 132000 * Y 4 + 115500 * Y 5 + 82500 * Y 6 + 53625 * Y 7 + 33000 * Y 8 - 396000 * V 2 - 198000 * V 3 - 99000 * V 4 - 49500 * V 5 ∧
        7051 < 384000 * Y 0 + 264000 * Y 1 + 168000 * Y 2 - 1014000 * Y 3 + 132000 * Y 4 + 115500 * Y 5 + 82500 * Y 6 + 53625 * Y 7 + 33000 * Y 8 - 198000 * V 3 - 99000 * V 4 - 49500 * V 5 ∧
        7051 < 384000 * Y 0 + 264000 * Y 1 + 168000 * Y 2 + 102000 * Y 3 - 588000 * Y 4 + 115500 * Y 5 + 82500 * Y 6 + 53625 * Y 7 + 33000 * Y 8 - 99000 * V 4 - 49500 * V 5 ∧
        7051 < 384000 * Y 0 + 264000 * Y 1 + 168000 * Y 2 + 102000 * Y 3 + 60000 * Y 4 - 334500 * Y 5 + 82500 * Y 6 + 53625 * Y 7 + 33000 * Y 8 - 49500 * V 5 ∧
        7051 < 384000 * Y 0 + 264000 * Y 1 + 168000 * Y 2 + 102000 * Y 3 + 60000 * Y 4 + 34500 * Y 5 - 187500 * Y 6 + 53625 * Y 7 + 33000 * Y 8 ∧
        7051 < 384000 * Y 0 + 264000 * Y 1 + 168000 * Y 2 + 102000 * Y 3 + 60000 * Y 4 + 34500 * Y 5 + 19500 * Y 6 - 103875 * Y 7 + 33000 * Y 8 ∧
        7051 < 384000 * Y 0 + 264000 * Y 1 + 168000 * Y 2 + 102000 * Y 3 + 60000 * Y 4 + 34500 * Y 5 + 19500 * Y 6 + 10875 * Y 7 - 57000 * Y 8) := by
    let D (p q : ℕ) : ℝ := if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
      if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3
    let W (q : ℕ) : ℝ := if q < 6 then V q else 0
    have cut (p : ℕ) (hp : p < 9) : (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 9, (D p q * Y q - (if p ≤ q then (1 : ℝ) else 0) * W q) / (2 * ((2 ^ q : ℕ) : ℝ)) := by
      have hc := hCuts p hp
      change (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 9, (D p q * Y q - (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ)) at hc
      refine hc.trans_le (add_le_add (le_refl _) (Finset.sum_le_sum ?_))
      intro q hq
      have hq' := Finset.mem_range.mp hq
      have hW : W q ≤ U q := by
        change (if q < 6 then V q else 0) ≤ U q
        split
        next hq6 => exact hV q hq6
        next => exact (hRange q hq').2.2
      have he : 0 ≤ (if p ≤ q then (1 : ℝ) else 0) := by split <;> norm_num
      exact div_le_div_of_nonneg_right (sub_le_sub (le_refl _) (mul_le_mul_of_nonneg_left hW he)) (by positivity)
    have expand (f : ℕ → ℝ) : (∑ q ∈ Finset.range 9, f q) =
        f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
      have e9 : (∑ q ∈ Finset.range 9, f q) = (∑ q ∈ Finset.range 8, f q) + f 8 := Finset.sum_range_succ f 8
      have e8 : (∑ q ∈ Finset.range 8, f q) = (∑ q ∈ Finset.range 7, f q) + f 7 := Finset.sum_range_succ f 7
      have e7 : (∑ q ∈ Finset.range 7, f q) = (∑ q ∈ Finset.range 6, f q) + f 6 := Finset.sum_range_succ f 6
      have e6 : (∑ q ∈ Finset.range 6, f q) = (∑ q ∈ Finset.range 5, f q) + f 5 := Finset.sum_range_succ f 5
      have e5 : (∑ q ∈ Finset.range 5, f q) = (∑ q ∈ Finset.range 4, f q) + f 4 := Finset.sum_range_succ f 4
      have e4 : (∑ q ∈ Finset.range 4, f q) = (∑ q ∈ Finset.range 3, f q) + f 3 := Finset.sum_range_succ f 3
      have e3 : (∑ q ∈ Finset.range 3, f q) = (∑ q ∈ Finset.range 2, f q) + f 2 := Finset.sum_range_succ f 2
      have e2 : (∑ q ∈ Finset.range 2, f q) = (∑ q ∈ Finset.range 1, f q) + f 1 := Finset.sum_range_succ f 1
      have e1 : (∑ q ∈ Finset.range 1, f q) = (∑ q ∈ Finset.range 0, f q) + f 0 := Finset.sum_range_succ f 0
      rw [e9, e8, e7, e6, e5, e4, e3, e2, e1]
      simp
    have cut0 := cut 0 (by norm_num)
    have cut1 := cut 1 (by norm_num)
    have cut2 := cut 2 (by norm_num)
    have cut3 := cut 3 (by norm_num)
    have cut4 := cut 4 (by norm_num)
    have cut5 := cut 5 (by norm_num)
    have cut6 := cut 6 (by norm_num)
    have cut7 := cut 7 (by norm_num)
    have cut8 := cut 8 (by norm_num)
    rw [expand] at cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8
    norm_num [D, W] at cut0 cut1 cut2 cut3 cut4 cut5 cut6 cut7 cut8
    have finish {r b e : ℝ} (k : ℝ) (hr : (7 : ℝ) / 1000 < r) (hk : 0 < k)
        (heq : e - b = k * (r - 7 / 1000)) : b < e := by
      apply sub_pos.mp
      rw [heq]
      exact mul_pos hk (sub_pos.mpr hr)
    rcases hPair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact finish 1536000 cut0 (by norm_num) (by ring)
      · exact finish 26112000 cut1 (by norm_num) (by ring)
      · exact finish 26112000 cut2 (by norm_num) (by ring)
      · exact finish 26112000 cut3 (by norm_num) (by ring)
      · exact finish 26112000 cut4 (by norm_num) (by ring)
      · exact finish 26112000 cut5 (by norm_num) (by ring)
      · exact finish 26112000 cut6 (by norm_num) (by ring)
      · exact finish 26112000 cut7 (by norm_num) (by ring)
      · exact finish 26112000 cut8 (by norm_num) (by ring)
    · refine Or.inr ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact finish 288000 cut0 (by norm_num) (by ring)
      · exact finish 3168000 cut1 (by norm_num) (by ring)
      · exact finish 3168000 cut2 (by norm_num) (by ring)
      · exact finish 3168000 cut3 (by norm_num) (by ring)
      · exact finish 3168000 cut4 (by norm_num) (by ring)
      · exact finish 3168000 cut5 (by norm_num) (by ring)
      · exact finish 3168000 cut6 (by norm_num) (by ring)
      · exact finish 3168000 cut7 (by norm_num) (by ring)
      · exact finish 3168000 cut8 (by norm_num) (by ring)
theorem longcert_section8_split_witness_preserves_prefix_suffix_bounds (H j s : Nat) (l r : LongCert.Tree) (low high z : Fin H → Nat) (hjm1 : j - 1 < H) (hvalid : LongCert.Tree.valid H (LongCert.Tree.node j s l r) = true) (hbox : ∀ i : Fin H, low i ≤ z i ∧ z i ≤ high i) (hchain : ∀ i k : Fin H, i.val ≤ k.val → z i ≤ z k) : ((z ⟨j - 1, hjm1⟩ ≤ s) → (∀ i : Fin H, low i ≤ z i ∧ z i ≤ (if i.val + 1 ≤ j then min (high i) s else high i))) ∧ ((s ≤ z ⟨j - 1, hjm1⟩) → (∀ i : Fin H, (if j ≤ i.val + 1 then max (low i) s else low i) ≤ z i ∧ z i ≤ high i)) ∧ (z ⟨j - 1, hjm1⟩ = s → ((∀ i : Fin H, low i ≤ z i ∧ z i ≤ (if i.val + 1 ≤ j then min (high i) s else high i)) ∧ (∀ i : Fin H, (if j ≤ i.val + 1 then max (low i) s else low i) ≤ z i ∧ z i ≤ high i))) ∧ (∀ i k : Fin H, i.val ≤ k.val → z i ≤ z k) := by
    have hleft : z ⟨j - 1, hjm1⟩ ≤ s → ∀ i : Fin H, low i ≤ z i ∧ z i ≤ (if i.val + 1 ≤ j then min (high i) s else high i) := by
      intro hzs i
      constructor
      · exact (hbox i).1
      · by_cases hi : i.val + 1 ≤ j
        · rw [if_pos hi]
          have hle : i.val ≤ j - 1 := by
            simpa using Nat.sub_le_sub_right hi 1
          have hzi : z i ≤ s := le_trans (hchain i ⟨j - 1, hjm1⟩ hle) hzs
          exact le_min (hbox i).2 hzi
        · rw [if_neg hi]
          exact (hbox i).2
    have hright : s ≤ z ⟨j - 1, hjm1⟩ → ∀ i : Fin H, (if j ≤ i.val + 1 then max (low i) s else low i) ≤ z i ∧ z i ≤ high i := by
      intro hsz i
      constructor
      · by_cases hi : j ≤ i.val + 1
        · rw [if_pos hi]
          have hle : j - 1 ≤ i.val := by
            simpa using Nat.sub_le_sub_right hi 1
          have hzi : s ≤ z i := le_trans hsz (hchain ⟨j - 1, hjm1⟩ i hle)
          exact max_le (hbox i).1 hzi
        · rw [if_neg hi]
          exact (hbox i).1
      · exact (hbox i).2
    have heq : z ⟨j - 1, hjm1⟩ = s → ((∀ i : Fin H, low i ≤ z i ∧ z i ≤ (if i.val + 1 ≤ j then min (high i) s else high i)) ∧ (∀ i : Fin H, (if j ≤ i.val + 1 then max (low i) s else low i) ≤ z i ∧ z i ≤ high i)) := by
      intro hz
      constructor
      · apply hleft
        exact le_of_eq hz
      · apply hright
        exact le_of_eq hz.symm
    exact ⟨hleft, hright, heq, hchain⟩
theorem longcert_d_row_endpoint_ratio_precondition (u β : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) (hβ : max u ((7 : ℝ) / 24) ≤ β) : ∃ psi1 : ℝ → ℝ, ∃ psi2 : ℝ → ℝ, psi1 = Nat.rec (fun z : ℝ => min (2 * min z (1 - z)) (1 - min z (1 - z))) (fun (_ : ℕ) (prev : ℝ → ℝ) (z : ℝ) => min z (1 - z) + prev (2 * min z (1 - z)) / 2) LongCert.D01.depth ∧ psi2 = Nat.rec (fun z : ℝ => min (2 * min z (1 - z)) (1 - min z (1 - z))) (fun (_ : ℕ) (prev : ℝ → ℝ) (z : ℝ) => min z (1 - z) + prev (2 * min z (1 - z)) / 2) LongCert.D02.depth ∧ (u ≤ (5 : ℝ) / 16 → ((((LongCert.D01.num : ℝ) / (LongCert.D01.den : ℝ)) = (5 : ℝ) / 16 ∧ u ≤ ((LongCert.D01.num : ℝ) / (LongCert.D01.den : ℝ)) ∧ (7 : ℝ) / 24 ≤ β) ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ (∀ j : ℕ, j < (2 : ℕ) ^ LongCert.D01.depth → ∀ t : ℝ, (t = (0 : ℝ) ∨ t = (1 : ℝ) / 3 ∨ t = (1 : ℝ) / 2 ∨ t = (2 : ℝ) / 3 ∨ t = (1 : ℝ)) → 0 < (((j : ℝ) + t) / (2 : ℝ) ^ LongCert.D01.depth) → (((j : ℝ) + t) / (2 : ℝ) ^ LongCert.D01.depth) < 1 - (7 : ℝ) / 24 → c * (((j : ℝ) + t) / (2 : ℝ) ^ LongCert.D01.depth) ≤ psi1 (((j : ℝ) + t) / (2 : ℝ) ^ LongCert.D01.depth)) ∧ c * (1 - (7 : ℝ) / 24) ≤ psi1 (1 - (7 : ℝ) / 24))) ∧ ((5 : ℝ) / 16 < u → ((((LongCert.D02.num : ℝ) / (LongCert.D02.den : ℝ)) = (1 : ℝ) / 3 ∧ LongCert.D02.depth = 5 ∧ LongCert.D02.height = 24 ∧ u ≤ ((LongCert.D02.num : ℝ) / (LongCert.D02.den : ℝ)) ∧ (5 : ℝ) / 16 ≤ β) ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ (∀ j : ℕ, j < (2 : ℕ) ^ LongCert.D02.depth → ∀ t : ℝ, (t = (0 : ℝ) ∨ t = (1 : ℝ) / 3 ∨ t = (1 : ℝ) / 2 ∨ t = (2 : ℝ) / 3 ∨ t = (1 : ℝ)) → 0 < (((j : ℝ) + t) / (2 : ℝ) ^ LongCert.D02.depth) → (((j : ℝ) + t) / (2 : ℝ) ^ LongCert.D02.depth) < 1 - (5 : ℝ) / 16 → c * (((j : ℝ) + t) / (2 : ℝ) ^ LongCert.D02.depth) ≤ psi2 (((j : ℝ) + t) / (2 : ℝ) ^ LongCert.D02.depth)) ∧ c * (1 - (5 : ℝ) / 16) ≤ psi2 (1 - (5 : ℝ) / 16))) := by
    let ψ0 : ℝ → ℝ := fun z => min (2 * min z (1 - z)) (1 - min z (1 - z))
    let ψ : ℕ → ℝ → ℝ := fun d =>
      Nat.rec ψ0
        (fun (_ : ℕ) (prev : ℝ → ℝ) (z : ℝ) =>
          min z (1 - z) + prev (2 * min z (1 - z)) / 2) d
    have hψ0_self : ∀ w : ℝ, 0 ≤ w → w ≤ (2 : ℝ) / 3 → w ≤ ψ0 w := by
      intro w hw0 hw23
      by_cases hw12 : w ≤ (1 : ℝ) / 2
      · have hmin : min w (1 - w) = w := min_eq_left (by linarith)
        have hle : w ≤ min (2 * w) (1 - w) := le_min (by linarith) (by linarith)
        simpa [ψ0, hmin] using hle
      · have hwgt : (1 : ℝ) / 2 < w := lt_of_not_ge hw12
        have hmin : min w (1 - w) = 1 - w := min_eq_right (by linarith)
        have hle : w ≤ min (2 * (1 - w)) (1 - (1 - w)) := le_min (by linarith) (by linarith)
        simpa [ψ0, hmin] using hle
    have hψ0_step : ∀ y : ℝ, 0 ≤ y → y ≤ (1 : ℝ) / 2 → ψ0 y ≤ y + ψ0 (2 * y) / 2 := by
      intro y hy0 hyhalf
      by_cases hy13 : y ≤ (1 : ℝ) / 3
      · have hminy : min y (1 - y) = y := min_eq_left (by linarith)
        have hψy : ψ0 y = 2 * y := by
          have h2 : 2 * y ≤ 1 - y := by linarith
          calc
            ψ0 y = min (2 * y) (1 - y) := by simp [ψ0, hminy]
            _ = 2 * y := min_eq_left h2
        have hge : 2 * y ≤ ψ0 (2 * y) := hψ0_self (2 * y) (by linarith) (by linarith)
        rw [hψy]
        linarith
      · have hygt : (1 : ℝ) / 3 < y := lt_of_not_ge hy13
        have hminy : min y (1 - y) = y := min_eq_left (by linarith)
        have hψy : ψ0 y = 1 - y := by
          calc
            ψ0 y = min (2 * y) (1 - y) := by simp [ψ0, hminy]
            _ = 1 - y := min_eq_right (by linarith)
        have hmin2 : min (2 * y) (1 - 2 * y) = 1 - 2 * y := min_eq_right (by linarith)
        have hψ2y : ψ0 (2 * y) = 2 - 4 * y := by
          calc
            ψ0 (2 * y) = min (2 * (1 - 2 * y)) (1 - (1 - 2 * y)) := by simp [ψ0, hmin2]
            _ = 2 * (1 - 2 * y) := min_eq_left (by linarith)
            _ = 2 - 4 * y := by ring
        rw [hψy, hψ2y]
        linarith
    have hψ0_half : ∀ z : ℝ, 0 ≤ z → z ≤ (17 : ℝ) / 24 → z / 2 ≤ ψ0 z := by
      intro z hz0 hz17
      by_cases hz23 : z ≤ (2 : ℝ) / 3
      · have hge := hψ0_self z hz0 hz23
        linarith
      · have hzgt : (2 : ℝ) / 3 < z := lt_of_not_ge hz23
        have hmin : min z (1 - z) = 1 - z := min_eq_right (by linarith)
        have hle : z / 2 ≤ min (2 * (1 - z)) (1 - (1 - z)) := le_min (by linarith) (by linarith)
        simpa [ψ0, hmin] using hle
    have hψmono : ∀ (d : ℕ) (z : ℝ), 0 ≤ z → z ≤ 1 → ψ0 z ≤ ψ d z := by
      intro d
      induction d with
      | zero =>
          intro z hz0 hz1
          exact le_rfl
      | succ d ih =>
          intro z hz0 hz1
          let x := min z (1 - z)
          have hx0 : 0 ≤ x := le_min hz0 (by linarith)
          have hxhalf : x ≤ (1 : ℝ) / 2 := by
            have h1 : x ≤ z := min_le_left _ _
            have h2 : x ≤ 1 - z := min_le_right _ _
            linarith
          have hx1 : x ≤ 1 := by linarith
          have hψ0z : ψ0 z = ψ0 x := by
            have hxmin : min x (1 - x) = x := min_eq_left (by linarith)
            have hzexpr : ψ0 z = min (2 * x) (1 - x) := by simp [ψ0, x]
            have hxexpr : ψ0 x = min (2 * x) (1 - x) := by simp [ψ0, hxmin]
            rw [hzexpr, hxexpr]
          have hstep := hψ0_step x hx0 hxhalf
          have ih2 : ψ0 (2 * x) ≤ ψ d (2 * x) := ih (2 * x) (by linarith) (by linarith)
          change ψ0 z ≤ x + ψ d (2 * x) / 2
          rw [hψ0z]
          calc
            ψ0 x ≤ x + ψ0 (2 * x) / 2 := hstep
            _ ≤ x + ψ d (2 * x) / 2 := by linarith
    have hψhalf : ∀ (d : ℕ) (z : ℝ), 0 ≤ z → z ≤ (17 : ℝ) / 24 → z / 2 ≤ ψ d z := by
      intro d z hz0 hz17
      have h0 := hψ0_half z hz0 hz17
      have h1 := hψmono d z hz0 (by linarith)
      linarith
    have hD01num : LongCert.D01.num = 5 := rfl
    have hD01den : LongCert.D01.den = 16 := rfl
    have hD01ratio : ((LongCert.D01.num : ℝ) / (LongCert.D01.den : ℝ)) = (5 : ℝ) / 16 := by
      rw [hD01num, hD01den]
      norm_num
    have hD02num : LongCert.D02.num = 1 := rfl
    have hD02den : LongCert.D02.den = 3 := rfl
    have hD02depth : LongCert.D02.depth = 5 := rfl
    have hD02height : LongCert.D02.height = 24 := rfl
    have hD02ratio : ((LongCert.D02.num : ℝ) / (LongCert.D02.den : ℝ)) = (1 : ℝ) / 3 := by
      rw [hD02num, hD02den]
      norm_num
    refine ⟨ψ LongCert.D01.depth, ψ LongCert.D02.depth, rfl, rfl, ?_, ?_⟩
    · intro hu5
      have huRat : u ≤ ((LongCert.D01.num : ℝ) / (LongCert.D01.den : ℝ)) := by
        rw [hD01ratio]
        exact hu5
      have hβ7 : (7 : ℝ) / 24 ≤ β := le_trans (le_max_right u ((7 : ℝ) / 24)) hβ
      refine ⟨⟨hD01ratio, huRat, hβ7⟩, ?_⟩
      refine ⟨(1 : ℝ) / 2, by norm_num, by norm_num, ?_⟩
      constructor
      · intro j hj t ht hzpos hzlt
        let z := ((j : ℝ) + t) / (2 : ℝ) ^ LongCert.D01.depth
        change ((1 : ℝ) / 2) * z ≤ ψ LongCert.D01.depth z
        have hz0 : 0 ≤ z := le_of_lt hzpos
        have hz17 : z ≤ (17 : ℝ) / 24 := by linarith
        have h := hψhalf LongCert.D01.depth z hz0 hz17
        have hmul : ((1 : ℝ) / 2) * z = z / 2 := by ring
        rw [hmul]
        exact h
      · have hz0 : (0 : ℝ) ≤ 1 - (7 : ℝ) / 24 := by norm_num
        have hz17 : 1 - (7 : ℝ) / 24 ≤ (17 : ℝ) / 24 := by norm_num
        have h := hψhalf LongCert.D01.depth (1 - (7 : ℝ) / 24) hz0 hz17
        have hmul : ((1 : ℝ) / 2) * (1 - (7 : ℝ) / 24) = (1 - (7 : ℝ) / 24) / 2 := by ring
        rw [hmul]
        exact h
    · intro hu5gt
      have huRat : u ≤ ((LongCert.D02.num : ℝ) / (LongCert.D02.den : ℝ)) := by
        rw [hD02ratio]
        exact hu1
      have huβ : u ≤ β := le_trans (le_max_left u ((7 : ℝ) / 24)) hβ
      have hβ516 : (5 : ℝ) / 16 ≤ β := by linarith
      refine ⟨⟨hD02ratio, hD02depth, hD02height, huRat, hβ516⟩, ?_⟩
      refine ⟨(1 : ℝ) / 2, by norm_num, by norm_num, ?_⟩
      constructor
      · intro j hj t ht hzpos hzlt
        let z := ((j : ℝ) + t) / (2 : ℝ) ^ LongCert.D02.depth
        change ((1 : ℝ) / 2) * z ≤ ψ LongCert.D02.depth z
        have hz0 : 0 ≤ z := le_of_lt hzpos
        have hz17 : z ≤ (17 : ℝ) / 24 := by linarith
        have h := hψhalf LongCert.D02.depth z hz0 hz17
        have hmul : ((1 : ℝ) / 2) * z = z / 2 := by ring
        rw [hmul]
        exact h
      · have hz0 : (0 : ℝ) ≤ 1 - (5 : ℝ) / 16 := by norm_num
        have hz17 : 1 - (5 : ℝ) / 16 ≤ (17 : ℝ) / 24 := by norm_num
        have h := hψhalf LongCert.D02.depth (1 - (5 : ℝ) / 16) hz0 hz17
        have hmul : ((1 : ℝ) / 2) * (1 - (5 : ℝ) / 16) = (1 - (5 : ℝ) / 16) / 2 := by ring
        rw [hmul]
        exact h
theorem long_analytical_six_table_coverage_from_residual_ranges (F B : ℕ → ℕ → ℕ)
        (hF : ∀ d q : ℕ, F d q = ∑ a ∈ Finset.range q, ∑ k ∈ Finset.range d, (a / 2 ^ k) % 2)
        (hB : ∀ d q : ℕ, B d q = d * q - 2 * F d q)
        (Cap Covered : ℝ → ℝ → ℝ → ℝ → Prop)
        (hCap : ∀ a h c M, Cap a h c M ↔
          ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
            (∀ r < T, 0 ≤ x r) → (∑ r ∈ Finset.range T, x r) ≤ h →
            (∀ r < T, m r ≤ 2 ^ d ∧ (m r : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (r + 1), x s) →
            (∀ ell : ℕ, 1 ≤ ell → ell ≤ 512 →
              (fun (coeff Ecut : ℕ → ℕ → ℝ) =>
                S ≤ ∑ r ∈ Finset.range T, (coeff ell (r + 1) * x r - Ecut ell (r + 1) *
                  ((B d (m r) : ℝ) / (2 : ℝ) ^ d - 2 * ((m r : ℝ) / (2 : ℝ) ^ d))))
                (fun l q => (a + (1 - c * min 1 (max 0 (2 - (q : ℝ) / (l : ℝ)))) *
                  (2 * (F q q : ℝ) / (q : ℝ))) / (q : ℝ) - 2 / ((max q l : ℕ) : ℝ))
                (fun l q => if l ≤ q then 1 / ((q : ℝ) * ((q : ℝ) + 1)) else 0)) → S ≤ M)
        (hCovered : ∀ a hmax b0 M, Covered a hmax b0 M ↔
          ∀ u β : ℝ, 0 ≤ u → u ≤ hmax → u ≤ β → β ≤ 1 / 3 → b0 ≤ β →
            ∃ h c : ℝ, 0 < h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧ 0 ≤ c ∧ c ≤ 1 ∧
              (∀ d m : ℕ, (m : ℝ) ≤ (1 - β) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M)
        (Tail : ℝ → ℝ → ℝ → ℝ → Prop)
        (hTail : ∀ a l r M, Tail a l r M ↔
          ∀ u : ℝ, l < u → u ≤ r → ∃ h c : ℝ, u ≤ h ∧ h ≤ 1 / 3 ∧ 0 ≤ c ∧ c ≤ 1 ∧
            (∀ d m : ℕ, (m : ℝ) ≤ (1 - u) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M) :
        Covered (7 / 3) (3 / 10) 0 (63 / 500) ∧
        (Tail (4 / 3) (1 / 6) (1 / 3) (67 / 2000) →
          Tail (1 / 3) (1 / 6) (1 / 3) (1 / 100) →
          Cap (1 / 3) (5 / 16) (15 / 17) (7 / 1000) →
          Cap (1 / 3) (1 / 3) (10 / 11) (7 / 1000) →
          Cap (4 / 3) (7 / 24) (101 / 112) (11 / 400) →
          Covered (4 / 3) (1 / 3) 0 (67 / 2000) ∧ Covered (1 / 3) (1 / 3) 0 (1 / 100) ∧
          Covered (7 / 3) (1 / 3) 0 (139 / 1000) ∧ Covered (1 / 3) (1 / 3) (7 / 24) (7 / 1000) ∧
          Covered (7 / 3) (3 / 10) 0 (63 / 500) ∧ Covered (4 / 3) (7 / 24) (3 / 10) (11 / 400)) := by
      classical
      obtain ⟨_, _, hETail, _⟩ :=
        long_analytic_table_e_caps_and_e_c_residual_tails F B hF hB Cap hCap Tail hTail
      have hETable : Covered (7 / 3) (3 / 10) 0 (63 / 500) := by
        obtain ⟨_, _, _, hRaw⟩ := (long_analytic_early_unit_cut_caps_for_tables_a_b_c_e F B hF hB).2
        have hEarly : Cap (7 / 3) (3 / 13) 0 (63 / 500) := (hCap _ _ _ _).mpr hRaw
        apply (hCovered _ _ _ _).mpr
        intro u beta _ hUpper hub _ _
        by_cases hFit : u ≤ 3 / 13
        · exact ⟨3 / 13, 0, by norm_num, by norm_num, hFit, le_rfl, zero_le_one,
            fun _ _ _ => by simp, hEarly⟩
        · obtain ⟨h, c, hFitU, hh, hc0, hc1, hProfile, hBound⟩ :=
            (hTail _ _ _ _).mp hETail u (lt_of_not_ge hFit) hUpper
          refine ⟨h, c, (by linarith), hh, hFitU, hc0, hc1, ?_, hBound⟩
          intro d m hm
          exact hProfile d m (hm.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hub 1) (by positivity)))
      refine ⟨hETable, ?_⟩
      intro hATail hBTail hD5 hDThird hGEnd
      have hCTable : Covered (7 / 3) (1 / 3) 0 (139 / 1000) := by
        apply (hCovered _ _ _ _).mpr
        intro u beta hu0 hu hub hb hb0
        obtain ⟨h, c, hh0, hh, hFit, hc0, hc1, hProfile, hRaw⟩ :=
          (long_analytic_table_c_full_cap_and_covered F B hF hB).2 u beta hu0 hu hub hb hb0
        exact ⟨h, c, hh0, hh, hFit, hc0, hc1, hProfile, (hCap _ _ _ _).mpr hRaw⟩
      have hCTail : Tail (7 / 3) (3 / 13) (1 / 3) (139 / 1000) := by
        apply (hTail _ _ _ _).mpr
        intro u huLo huHi
        have hu0 : 0 ≤ u := by linarith
        obtain ⟨h, c, _, hh, hFit, hc0, hc1, hProfile, hBound⟩ :=
          (hCovered _ _ _ _).mp hCTable u u hu0 huHi le_rfl huHi hu0
        exact ⟨h, c, hFit, hh, hc0, hc1, hProfile, hBound⟩
      obtain ⟨hRawD, hRawG, hRawB⟩ := long_analytic_small_mass_caps_for_tables_d_g_b F B hF hB
      have hBMixed : Cap (1 / 3) (1 / 6) (27 / 71) (1 / 100) := (hCap _ _ _ _).mpr hRawB
      have hDInitial : Cap (1 / 3) (1 / 6) (15 / 17) (7 / 1000) := (hCap _ _ _ _).mpr hRawD
      have hGInitial : Cap (4 / 3) (1 / 6) (101 / 112) (11 / 400) := (hCap _ _ _ _).mpr hRawG
      obtain ⟨hATable, hBTable, _, _⟩ :=
        long_a_b_c_e_covered_from_initial_caps_and_later_tails F B hF hB Cap Covered hCap hCovered
          Tail hTail hBMixed hATail hBTail hCTail hETail
      obtain ⟨hDTable, hGTable⟩ :=
        long_d_g_covered_from_five_scalar_caps F B hF hB Cap Covered hCap hCovered
          hDInitial hD5 hDThird hGInitial hGEnd
      exact ⟨hATable, hBTable, hCTable, hDTable, hETable, hGTable⟩
theorem long_section8_cut_probability_cumulative_emix_identity (cuts : Finset ℕ) (w : ℕ → ℝ) (j : ℕ) (hj : 0 < j) (hNorm : (∑ ell ∈ cuts, w ell) = 1) : (∑ ell ∈ cuts, w ell * (if ell ≤ j then (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) else 0)) = (∑ ell ∈ cuts.filter (fun ell => ell ≤ j), w ell) / ((j : ℝ) * ((j : ℝ) + 1)) := by
    have h1 :
        (∑ ell ∈ cuts, w ell * (if ell ≤ j then (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) else 0))
          = ∑ ell ∈ cuts,
              if ell ≤ j then
                w ell * (((j : ℝ) * ((j : ℝ) + 1))⁻¹)
              else 0 := by
      apply Finset.sum_congr rfl
      intro ell _
      by_cases h : ell ≤ j <;> simp [h, one_div]
    rw [h1]
    rw [← Finset.sum_filter]
    rw [← Finset.sum_mul]
    rw [div_eq_mul_inv]
theorem long_dyadic_boundary_paired_fifth_density_bound (F B : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j =
          ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2)
        (hB : ∀ d j : ℕ, B d j = d * j - 2 * F d j) :
        (∀ d m : ℕ, m ≤ 2 ^ d →
          min ((8 / 3 : ℝ) * (m : ℝ)) ((2 / 3 : ℝ) * ((2 : ℝ) ^ d - (m : ℝ))) ≤ (B d m : ℝ)) ∧
        (∀ d m : ℕ, (m : ℝ) ≤ (4 / 5 : ℝ) * (2 : ℝ) ^ d → (2 / 3 : ℝ) * (m : ℝ) ≤ (B d m : ℝ)) ∧
        (∀ d m : ℕ,
          (fun z phi : ℝ =>
            (z ≤ 1 / 5 → (2 / 3 : ℝ) * z ≤ phi - 2 * z) ∧
            (z ≤ 5 / 24 → (3 / 5 : ℝ) * z ≤ phi - 2 * z))
            ((m : ℝ) / (2 : ℝ) ^ d) ((B d m : ℝ) / (2 : ℝ) ^ d)) := by
    classical
    have hSymm := (long_dyadic_boundary_complement_and_low_range_ratios F B hF hB).1
    obtain ⟨_, hQuarter, hHalf, _, _, _⟩ := long_dyadic_boundary_quarter_identities_and_c_e_ratios F B hF hB
    have hThreeQuarters (d m : ℕ) :
        (m : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ d → (2 / 3 : ℝ) * (m : ℝ) ≤ (B d m : ℝ) :=
      (long_dyadic_boundary_coefficient_ratios F B hF hB d m).1
    have hPaired (d m : ℕ) (hm : m ≤ 2 ^ d) :
        min ((8 / 3 : ℝ) * (m : ℝ)) ((2 / 3 : ℝ) * ((2 : ℝ) ^ d - (m : ℝ))) ≤ (B d m : ℝ) := by
      let N : ℕ := 2 ^ d
      let H (j : ℕ) : ℝ := min ((8 / 3 : ℝ) * (j : ℝ)) ((2 / 3 : ℝ) * ((N : ℝ) - (j : ℝ)))
      let slack (j : ℕ) : ℝ := (B d j : ℝ) - H j
      have hN : (N : ℝ) = (2 : ℝ) ^ d := by simp [N]
      have hNe : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      obtain ⟨k, hk, hMin⟩ := Finset.exists_min_image (Finset.range (N + 1)) slack hNe
      have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hSlack : 0 ≤ slack k := by
        by_cases hWide : N ≤ 4 * k
        · let r := N - k
          have hCastR : (r : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hkN
          have hWideR : (N : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast hWide
          have hrBound : (r : ℝ) ≤ (3 / 4 : ℝ) * (2 : ℝ) ^ d := by
            rw [hCastR, ← hN]
            linarith only [hWideR]
          have hBnd := hThreeQuarters d r hrBound
          have hEq : B d r = B d k := hSymm d k hkN
          rw [hEq, hCastR] at hBnd
          exact sub_nonneg.mpr ((min_le_right _ _).trans hBnd)
        · have hk4 : 4 * k ≤ N := by omega
          let r := N - 4 * k
          have hrN : r ≤ N := Nat.sub_le _ _
          have hCastR : (r : ℝ) = (N : ℝ) - 4 * (k : ℝ) := by
            unfold r
            rw [Nat.cast_sub hk4, Nat.cast_mul, Nat.cast_ofNat]
          have hBQuarter : 4 * (B d k : ℝ) = 8 * (k : ℝ) + (B d r : ℝ) := by
            have hBQuarterN := hQuarter d k hk4
            have hReflect : B d r = B d (4 * k) := hSymm d (4 * k) hk4
            rw [← hReflect] at hBQuarterN
            exact_mod_cast hBQuarterN
          have hHQuarter : 4 * H k = 8 * (k : ℝ) + H r := by
            by_cases h : (8 / 3 : ℝ) * (k : ℝ) ≤ (2 / 3 : ℝ) * ((N : ℝ) - (k : ℝ))
            · have hr : (2 / 3 : ℝ) * ((N : ℝ) - (r : ℝ)) ≤ (8 / 3 : ℝ) * (r : ℝ) := by
                rw [hCastR]
                linarith only [h]
              unfold H
              rw [min_eq_left h, min_eq_right hr, hCastR]
              ring
            · have hr : (8 / 3 : ℝ) * (r : ℝ) ≤ (2 / 3 : ℝ) * ((N : ℝ) - (r : ℝ)) := by
                rw [hCastR]
                linarith only [le_of_not_ge h]
              unfold H
              rw [min_eq_right (le_of_not_ge h), min_eq_left hr, hCastR]
              ring
          have hSelf : 4 * slack k = slack r := by
            unfold slack
            linarith only [hBQuarter, hHQuarter]
          have hMinR := hMin r (Finset.mem_range.mpr (Nat.lt_succ_of_le hrN))
          linarith only [hSelf, hMinR]
      have hMinM := hMin m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
      have hResult : H m ≤ (B d m : ℝ) := sub_nonneg.mp (hSlack.trans hMinM)
      simpa only [H, hN] using hResult
    have hRaw (d m : ℕ) (hm : (m : ℝ) ≤ (4 / 5 : ℝ) * (2 : ℝ) ^ d) :
        (2 / 3 : ℝ) * (m : ℝ) ≤ (B d m : ℝ) := by
      let N : ℕ := 2 ^ d
      have hN : (N : ℝ) = (2 : ℝ) ^ d := by simp [N]
      have hPos : 0 ≤ (2 : ℝ) ^ d := pow_nonneg (by norm_num) _
      have hmNat : m ≤ N := by
        have hmReal : (m : ℝ) ≤ (N : ℝ) := by rw [hN]; linarith only [hm, hPos]
        exact_mod_cast hmReal
      have hCast : ((N - m : ℕ) : ℝ) = (2 : ℝ) ^ d - (m : ℝ) := by rw [Nat.cast_sub hmNat, hN]
      have h := hPaired d (N - m) (Nat.sub_le _ _)
      rw [hSymm d m hmNat, hCast] at h
      have hMin : (2 / 3 : ℝ) * ((2 : ℝ) ^ d - ((2 : ℝ) ^ d - (m : ℝ))) ≤
          (8 / 3 : ℝ) * ((2 : ℝ) ^ d - (m : ℝ)) := by linarith only [hm]
      rw [min_eq_right hMin] at h
      linarith only [h]
    refine ⟨hPaired, hRaw, ?_⟩
    intro d m
    let N : ℝ := (2 : ℝ) ^ d
    let z : ℝ := (m : ℝ) / N
    let phi : ℝ := (B d m : ℝ) / N
    change (z ≤ 1 / 5 → (2 / 3 : ℝ) * z ≤ phi - 2 * z) ∧
      (z ≤ 5 / 24 → (3 / 5 : ℝ) * z ≤ phi - 2 * z)
    have hN : 0 < N := pow_pos (by norm_num) _
    have small (hz : z ≤ 1 / 5) : (2 / 3 : ℝ) * z ≤ phi - 2 * z := by
      have hmReal : (m : ℝ) ≤ (1 / 5 : ℝ) * N := (div_le_iff₀ hN).mp hz
      have hmNat : m ≤ 2 ^ d := by
        have h : (m : ℝ) ≤ N := by linarith only [hmReal, hN]
        change (m : ℝ) ≤ (2 : ℝ) ^ d at h
        exact_mod_cast h
      have hh := hPaired d m hmNat
      change min ((8 / 3 : ℝ) * (m : ℝ)) ((2 / 3 : ℝ) * (N - (m : ℝ))) ≤ (B d m : ℝ) at hh
      rw [min_eq_left (by linarith only [hmReal])] at hh
      have h := div_le_div_of_nonneg_right hh hN.le
      rw [mul_div_assoc] at h
      change (8 / 3 : ℝ) * z ≤ phi at h
      linarith only [h]
    refine ⟨small, ?_⟩
    intro hz
    by_cases hSmall : z ≤ 1 / 5
    · have hz0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hN.le
      linarith only [small hSmall, hz0]
    · have hzLo : 1 / 5 ≤ z := le_of_lt (lt_of_not_ge hSmall)
      have hmQuarter : 4 * m ≤ 2 ^ d := by
        have h := (div_le_iff₀ hN).mp hz
        have h4 : 4 * (m : ℝ) ≤ N := by linarith only [h, hN]
        change (4 : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ d at h4
        exact_mod_cast h4
      have hDensity : ((4 * m : ℕ) : ℝ) / (2 : ℝ) ^ d = 4 * z := by
        unfold z N
        push_cast
        ring
      have hHalf' : (1 / 2 : ℝ) ≤ (B d (4 * m) : ℝ) / N :=
        hHalf d (4 * m) (by rw [hDensity]; linarith only [hzLo]) (by rw [hDensity]; linarith only [hz])
      have hQuarterR : 4 * (B d m : ℝ) = 8 * (m : ℝ) + (B d (4 * m) : ℝ) := by
        exact_mod_cast hQuarter d m hmQuarter
      have hDef : 4 * (phi - 2 * z) = (B d (4 * m) : ℝ) / N := by
        unfold phi z
        calc
          _ = (4 * (B d m : ℝ) - 8 * (m : ℝ)) / N := by ring
          _ = _ := by rw [hQuarterR]; ring
      linarith only [hHalf', hDef, hz]
theorem long_table_d_stage_one_block_tightening (Y U : ℕ → ℝ) (c h : ℝ)
    (hPair : (c = 15 / 17 ∧ h = 5 / 16) ∨ (c = 10 / 11 ∧ h = 1 / 3))
    (hRange : ∀ q < 9, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
    (hMono : ∀ q < 8, Y q ≤ Y (q + 1))
    (hCuts : ∀ p < 9, (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 9,
        (((if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
          if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3) * Y q -
          (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ))))
    (hLift : ∀ q < 8, ∀ l h₁ a b : ℝ,
      (q = 0 ∧ l ≤ 0 ∧ Y 0 ≤ h₁) ∨ (0 < q ∧ l ≤ Y (q - 1) ∧ Y (q + 1) ≤ h₁) →
      (∀ v e : ℝ, 0 ≤ v → v ≤ 1 / 3 → l ≤ v → v ≤ h₁ → 0 ≤ e →
        (∀ k : ℕ, (2 : ℝ) ^ k * v ≤ 1 →
          min ((k : ℝ) * v) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v) ≤ e) → a * v + b ≤ e) →
      a * Y q + b ≤ U q) :
      1000 * Y 0 ≤ 6 ∧ 1000 * Y 2 ≤ 51 ∧ 1000 * Y 3 ≤ 107 ∧ 1000 * Y 4 ≤ 175 ∧
      1000 * Y 5 ≤ 257 ∧ 1000 * Y 6 ≤ 334 ∧ 1 ≤ 1000 * Y 2 ∧
      11 ≤ 1000 * Y 3 ∧ 33 ≤ 1000 * Y 4 := by
    obtain ⟨_, _, _, _, _, y6, _, _⟩ :=
      long_table_d_stage_zero_block_tightening Y U c h hPair hRange hMono hCuts
    obtain ⟨u0, u1, u2, u3, u4, u5⟩ :=
      long_table_d_first_affine_defect_improvement Y U c h hPair hRange hMono hCuts hLift
    let V (q : ℕ) : ℝ :=
      if q = 0 then 4 * Y q else if q = 1 then 2 * Y q else if q = 2 then Y q else
      if q = 3 then (26 / 100) * Y q else if q = 4 then (-14 / 100) * Y q + 344 / 10000 else U q
    have hV (q : ℕ) (hq : q < 6) : V q ≤ U q := by
      have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [V] using u0
      · simpa [V] using u1
      · simpa [V] using u2
      · simpa [V] using u3
      · simpa [V] using u4
      · simp [V]
    have hu5 := (hRange 5 (by norm_num)).2.2
    have hLast := (hRange 8 (by norm_num)).2.1
    have order0 : Y 0 ≤ Y 1 := hMono 0 (by norm_num)
    have order1 : Y 1 ≤ Y 2 := hMono 1 (by norm_num)
    have order2 : Y 2 ≤ Y 3 := hMono 2 (by norm_num)
    have order3 : Y 3 ≤ Y 4 := hMono 3 (by norm_num)
    have order6 : Y 6 ≤ Y 7 := hMono 6 (by norm_num)
    have order7 : Y 7 ≤ Y 8 := hMono 7 (by norm_num)
    have hExpanded := long_table_d_integer_cut_expansion Y U V c h hPair hRange hCuts hV
    clear hPair hRange hMono hCuts hLift hV u0 u1 u2 u3 u4
    rcases hExpanded with ⟨_, rfl, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8⟩ |
      ⟨_, rfl, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8⟩
    all_goals
      norm_num [V] at cut0 cut1 cut2 cut3 cut4 cut5
      refine ⟨?_, ?_, ?_, ?_, ?_, y6, ?_, ?_, ?_⟩
      · linarith only [cut0, cut3, cut4, cut5, cut6, order0, order1, order7, hLast, u5]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, order6, order7, hLast, hu5]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, order6, order7, hLast, hu5]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, order6, order7, hLast, hu5]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, order6, order7, hLast, hu5]
      · linarith only [cut3, cut4, cut5, cut6, cut7, cut8, order0, order1, hLast, u5]
      · linarith only [cut0, cut1, cut4, cut5, cut6, cut7, cut8, order2, hLast, u5]
      · linarith only [cut0, cut1, cut2, cut5, cut6, cut7, cut8, order3, hLast, u5]
theorem long_analytic_table_a_cap_and_tail_through_five_twentyfourths (F B : ℕ → ℕ → ℕ)
        (hF : ∀ d q : ℕ, F d q = ∑ a ∈ Finset.range q, ∑ k ∈ Finset.range d, (a / 2 ^ k) % 2)
        (hB : ∀ d q : ℕ, B d q = d * q - 2 * F d q)
        (Cap : ℝ → ℝ → ℝ → ℝ → Prop)
        (hCap : ∀ a h c M, Cap a h c M ↔
          ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
            (∀ r < T, 0 ≤ x r) → (∑ r ∈ Finset.range T, x r) ≤ h →
            (∀ r < T, m r ≤ 2 ^ d ∧ (m r : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (r + 1), x s) →
            (∀ ell : ℕ, 1 ≤ ell → ell ≤ 512 →
              (fun (coeff Ecut : ℕ → ℕ → ℝ) =>
                S ≤ ∑ r ∈ Finset.range T, (coeff ell (r + 1) * x r - Ecut ell (r + 1) *
                  ((B d (m r) : ℝ) / (2 : ℝ) ^ d - 2 * ((m r : ℝ) / (2 : ℝ) ^ d))))
                (fun l q => (a + (1 - c * min 1 (max 0 (2 - (q : ℝ) / (l : ℝ)))) *
                  (2 * (F q q : ℝ) / (q : ℝ))) / (q : ℝ) - 2 / ((max q l : ℕ) : ℝ))
                (fun l q => if l ≤ q then 1 / ((q : ℝ) * ((q : ℝ) + 1)) else 0)) → S ≤ M)
        (Tail : ℝ → ℝ → ℝ → ℝ → Prop)
        (hTail : ∀ a l r M, Tail a l r M ↔
          ∀ u : ℝ, l < u → u ≤ r → ∃ h c : ℝ, u ≤ h ∧ h ≤ 1 / 3 ∧ 0 ≤ c ∧ c ≤ 1 ∧
            (∀ d m : ℕ, (m : ℝ) ≤ (1 - u) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M) :
        Cap (4 / 3) (5 / 24) (3 / 5) (67 / 2000) ∧ Tail (4 / 3) (1 / 6) (5 / 24) (67 / 2000) := by
      classical
      let cuts : Finset ℕ := {1, 2, 4, 8, 16}
      let weight (l : ℕ) : ℝ :=
        if l = 1 then 292 / 1000 else if l = 2 then 151 / 1000 else if l = 4 then 193 / 1000
        else if l = 8 then 248 / 1000 else if l = 16 then 116 / 1000 else 0
      let endpoint (q l : ℕ) : ℝ :=
        (4 / 3 + (1 - (3 / 5) * (if (2 : ℕ) ^ q ≤ l then 1 else 0)) * (q : ℝ)) / ((2 ^ q : ℕ) : ℝ) -
          (2 + 3 / 5) / ((max (2 ^ q) l : ℕ) : ℝ)
      have hSupport (l : ℕ) (hl : l ∈ cuts) : (∃ p : ℕ, l = 2 ^ p) ∧ 1 ≤ l ∧ l ≤ 16 ∧ 0 ≤ weight l := by
        change l ∈ ({1, 2, 4, 8, 16} : Finset ℕ) at hl
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨0, rfl⟩, by norm_num [weight]⟩
        · exact ⟨⟨1, rfl⟩, by norm_num [weight]⟩
        · exact ⟨⟨2, rfl⟩, by norm_num [weight]⟩
        · exact ⟨⟨3, rfl⟩, by norm_num [weight]⟩
        · exact ⟨⟨4, rfl⟩, by norm_num [weight]⟩
      have hNorm : (∑ l ∈ cuts, weight l) = 1 := by
        norm_num [cuts, weight, Finset.sum_insert, Finset.sum_singleton]
      have hValues :
          (∑ l ∈ cuts, weight l * endpoint 0 l) = 1147 / 7500 ∧
          (∑ l ∈ cuts, weight l * endpoint 1 l) = 1151 / 7500 ∧
          (∑ l ∈ cuts, weight l * endpoint 2 l) = 9203 / 60000 ∧
          (∑ l ∈ cuts, weight l * endpoint 3 l) = 9217 / 60000 ∧
          (∑ l ∈ cuts, weight l * endpoint 4 l) = 4603 / 30000 := by
        norm_num [cuts, weight, endpoint, Finset.sum_insert, Finset.sum_singleton]
      have hStep (q : ℕ) (hq : 5 ≤ q) :
          (((q + 1 : ℕ) : ℝ) - 19 / 15) / (2 : ℝ) ^ (q + 1) ≤
            ((q : ℝ) - 19 / 15) / (2 : ℝ) ^ q := by
        have hqR : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_comm ((2 : ℝ) ^ q), ← div_div]
        exact div_le_div_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) _)
      have hDyadicTail (q : ℕ) (hq : 5 ≤ q) : ((q : ℝ) - 19 / 15) / (2 : ℝ) ^ q ≤ 31 / 200 := by
        induction q, hq using Nat.le_induction with
        | base => norm_num
        | succ q hq ih => exact (hStep q hq).trans ih
      have hEndpoint (q : ℕ) : (∑ l ∈ cuts, weight l * endpoint q l) ≤ 31 / 200 := by
        by_cases hq : q < 5
        · have hCases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
          rcases hValues with ⟨h0, h1, h2, h3, h4⟩
          rcases hCases with rfl | rfl | rfl | rfl | rfl
          · rw [h0]; norm_num
          · rw [h1]; norm_num
          · rw [h2]; norm_num
          · rw [h3]; norm_num
          · rw [h4]; norm_num
        · have hq5 : 5 ≤ q := by omega
          have hPow5 : (2 : ℕ) ^ 5 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq5
          have hPoint (l : ℕ) (hl : l ∈ cuts) : endpoint q l = ((q : ℝ) - 19 / 15) / (2 : ℝ) ^ q := by
            have hl16 := (hSupport l hl).2.2.1
            have hLow : l < (2 : ℕ) ^ q := by norm_num at hPow5; omega
            simp only [endpoint, ite_eq_right (not_le_of_gt hLow), mul_zero, sub_zero, one_mul,
              max_eq_left hLow.le, Nat.cast_pow, Nat.cast_ofNat]
            ring
          calc
            _ = ∑ l ∈ cuts, weight l * (((q : ℝ) - 19 / 15) / (2 : ℝ) ^ q) :=
              Finset.sum_congr rfl (fun l hl => by rw [hPoint l hl])
            _ = ((q : ℝ) - 19 / 15) / (2 : ℝ) ^ q := by rw [← Finset.sum_mul, hNorm, one_mul]
            _ ≤ _ := hDyadicTail q hq5
      have hCapA : Cap (4 / 3) (5 / 24) (3 / 5) (67 / 2000) := by
        apply (hCap _ _ _ _).mpr
        intro d T S x m hT hX hMass hm hAllCuts
        let R := Finset.range T
        let N : ℝ := (2 : ℝ) ^ d
        let X : ℝ := ∑ i ∈ R, x i
        let z (i : ℕ) : ℝ := (m i : ℝ) / N
        let D (i : ℕ) : ℝ := (B d (m i) : ℝ) / N - 2 * z i
        let A (l j : ℕ) : ℝ :=
          (4 / 3 + (1 - (3 / 5) * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
            (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
        have hZ (i : ℕ) (hi : i < T) : z i = ∑ r ∈ Finset.range (i + 1), x r := (hm i hi).2
        have hUpper (i : ℕ) (hi : i < T) : z i ≤ 5 / 24 := by
          rw [hZ i hi]
          exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hi))
            (fun k hk _ => hX k (Finset.mem_range.mp hk))).trans hMass
        have hDefect (i : ℕ) (hi : i < T) : (3 / 5) * z i ≤ D i := by
          have hUpperI := hUpper i hi
          by_cases hLow : z i ≤ 1 / 6
          · have hb := (long_dyadic_boundary_three_and_nine_fourths_small_density_bounds F B hF hB d (m i)).1 hLow
            have hz0 : 0 ≤ z i := by dsimp [z, N]; positivity
            change 3 * z i ≤ (B d (m i) : ℝ) / N at hb
            dsimp only [D]
            linarith
          · have hSmall : z i ≤ 3 / 10 := by linarith
            have hEnvelope : min (3 * z i) (min (1 / 8) (3 * (1 / 4 - z i))) ≤ D i :=
              (long_table_e_exact_dyadic_boundary_defect_lines F B hF hB d (m i) hSmall).2.1
            have hLowBound : (1 / 8 : ℝ) ≤ D i :=
              (le_min (by linarith) (le_min le_rfl (by linarith))).trans hEnvelope
            linarith
        have hDyadic (l : ℕ) (hl : l ∈ cuts) : ∃ p : ℕ, l = 2 ^ p := (hSupport l hl).1
        have hWeight (l : ℕ) (hl : l ∈ cuts) : 0 ≤ weight l := (hSupport l hl).2.2.2
        have hIndices (l : ℕ) (hl : l ∈ cuts) : 1 ≤ l ∧ l ≤ 512 :=
          ⟨(hSupport l hl).2.1, (hSupport l hl).2.2.1.trans (by norm_num)⟩
        have hMix (j : ℕ) (hj : 1 ≤ j) (_hjT : j ≤ T) :
            (∑ l ∈ cuts, weight l * (A l j - (3 / 5) / ((max j l : ℕ) : ℝ))) ≤ 31 / 200 :=
          long_dyadic_endpoint_tests_bound_adjusted_cut_mixture F hF (4 / 3) (3 / 5) (3 / 5) (31 / 200)
            (by norm_num) (by norm_num) (by norm_num) cuts weight hDyadic hWeight hEndpoint j hj
        have hCut (l : ℕ) (hl : l ∈ cuts) : S ≤ ∑ i ∈ R,
            (A l (i + 1) * x i - if l ≤ i + 1 then
              D i / (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) + 1)) else 0) := by
          have hc := hAllCuts l (hIndices l hl).1 (hIndices l hl).2
          refine hc.trans_eq ?_
          apply Finset.sum_congr rfl
          intro i _
          by_cases hli : l ≤ i + 1
          · simp only [A, D, z, N, ite_eq_left hli]
            ring
          · simp only [A, D, z, N, ite_eq_right hli, zero_mul, sub_zero]
        have hScore : S ≤ (31 / 200 + (3 / 5) / ((T : ℝ) + 1)) * X :=
          long_mixture_linear_defect_criterion_with_exact_finite_remainder T (by omega)
            cuts weight (fun l hl => ⟨(hIndices l hl).1, (hIndices l hl).2.trans hT⟩)
            hWeight hNorm x z D A (3 / 5) (31 / 200) S (by norm_num) hX hZ hDefect hCut hMix
        have h513 : (513 : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast (show 513 ≤ T + 1 by omega)
        have hRem : (3 / 5 : ℝ) / ((T : ℝ) + 1) ≤ (3 / 5 : ℝ) / 513 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) h513
        have hX0 : 0 ≤ X := Finset.sum_nonneg (fun i hi => hX i (Finset.mem_range.mp hi))
        calc
          S ≤ (31 / 200 + (3 / 5) / ((T : ℝ) + 1)) * X := hScore
          _ ≤ (31 / 200 + (3 / 5) / 513) * X := mul_le_mul_of_nonneg_right (add_le_add le_rfl hRem) hX0
          _ ≤ (31 / 200 + (3 / 5) / 513) * (5 / 24) := mul_le_mul_of_nonneg_left hMass (by norm_num)
          _ ≤ _ := by norm_num
      refine ⟨hCapA, (hTail _ _ _ _).mpr ?_⟩
      intro u huLo huHi
      have hRatio := (long_dyadic_boundary_complement_and_low_range_ratios F B hF hB).2.2.2
      refine ⟨5 / 24, 3 / 5, huHi, by norm_num, by norm_num, by norm_num, ?_, hCapA⟩
      intro d m hm
      exact hRatio d m (hm.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left huLo.le 1) (by positivity)))
theorem psi_integer_normalization_eq_real_recurrence (t S q : Nat) (hS : 0 < S) (ht : t ≤ S) : (fun (Q : Nat → Nat) (psi : ℝ → ℝ) => ((Q t : ℝ) / ((S : ℝ) * ((2 : ℝ) ^ q)) = psi ((t : ℝ) / (S : ℝ))) ∧ (0 < t → psi ((t : ℝ) / (S : ℝ)) / ((t : ℝ) / (S : ℝ)) = (Q t : ℝ) / ((t : ℝ) * ((2 : ℝ) ^ q)))) (Nat.rec (fun u : Nat => min (2 * min u (S - u)) (S - min u (S - u))) (fun n (prev : Nat → Nat) u => ((2 : Nat) ^ (n + 1)) * min u (S - u) + prev (2 * min u (S - u))) q) (Nat.rec (fun z : ℝ => min (2 * min z (1 - z)) (1 - min z (1 - z))) (fun _ (prev : ℝ → ℝ) z => min z (1 - z) + prev (2 * min z (1 - z)) / 2) q) := by
    have hSpos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS
    have hSne : (S : ℝ) ≠ 0 := ne_of_gt hSpos
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hmulDiv : ∀ (a x : ℝ), a ≠ 0 → a * (x / a) = x := by
      intro a x ha
      rw [div_eq_mul_inv]
      calc
        a * (x * a⁻¹) = x * (a * a⁻¹) := by ring
        _ = x * 1 := by rw [mul_inv_cancel₀ ha]
        _ = x := by rw [mul_one]
    have hdivMul : ∀ (a x : ℝ), a ≠ 0 → (a * x) / a = x := by
      intro a x ha
      rw [div_eq_mul_inv]
      calc
        (a * x) * a⁻¹ = x * (a * a⁻¹) := by ring
        _ = x * 1 := by rw [mul_inv_cancel₀ ha]
        _ = x := by rw [mul_one]
    have hminDiv : ∀ a b : Nat,
        ((min a b : Nat) : ℝ) / (S : ℝ) =
          min ((a : ℝ) / (S : ℝ)) ((b : ℝ) / (S : ℝ)) := by
      intro a b
      rcases le_total a b with hab | hba
      · have hdiv : (a : ℝ) / (S : ℝ) ≤ (b : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) (le_of_lt hSpos)
        rw [Nat.min_eq_left hab, min_eq_left hdiv]
      · have hdiv : (b : ℝ) / (S : ℝ) ≤ (a : ℝ) / (S : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr hba) (le_of_lt hSpos)
        rw [Nat.min_eq_right hba, min_eq_right hdiv]
    have hsubDiv : ∀ a : Nat, a ≤ S →
        (1 : ℝ) - (a : ℝ) / (S : ℝ) = ((S - a : Nat) : ℝ) / (S : ℝ) := by
      intro a ha
      rw [Nat.cast_sub ha, sub_div, div_self hSne]
    have hfold : ∀ u : Nat, u ≤ S →
        min ((u : ℝ) / (S : ℝ)) (1 - (u : ℝ) / (S : ℝ)) =
          ((min u (S - u) : Nat) : ℝ) / (S : ℝ) := by
      intro u hu
      rw [hsubDiv u hu]
      exact (hminDiv u (S - u)).symm
    have htwoDiv : ∀ a : Nat,
        (2 : ℝ) * ((a : ℝ) / (S : ℝ)) = ((2 * a : Nat) : ℝ) / (S : ℝ) := by
      intro a
      rw [Nat.cast_mul]
      simp only [div_eq_mul_inv]
      ring
    let Q : Nat → Nat → Nat := fun n =>
      Nat.rec (motive := fun _ : Nat => Nat → Nat)
        (fun u : Nat => min (2 * min u (S - u)) (S - min u (S - u)))
        (fun n (prev : Nat → Nat) (u : Nat) =>
          ((2 : Nat) ^ (n + 1)) * min u (S - u) + prev (2 * min u (S - u))) n
    let psi : Nat → ℝ → ℝ := fun n =>
      Nat.rec (motive := fun _ : Nat => ℝ → ℝ)
        (fun z : ℝ => min (2 * min z (1 - z)) (1 - min z (1 - z)))
        (fun _ (prev : ℝ → ℝ) (z : ℝ) =>
          min z (1 - z) + prev (2 * min z (1 - z)) / 2) n
    have hMain : ∀ n : Nat, ∀ u : Nat, u ≤ S →
        ((Q n u : Nat) : ℝ) =
          (S : ℝ) * (2 : ℝ) ^ n * psi n ((u : ℝ) / (S : ℝ)) := by
      intro n
      induction n with
      | zero =>
        intro u hu
        change ((min (2 * min u (S - u)) (S - min u (S - u)) : Nat) : ℝ) =
          (S : ℝ) * (2 : ℝ) ^ (0 : Nat) *
            min (2 * min ((u : ℝ) / (S : ℝ)) (1 - (u : ℝ) / (S : ℝ)))
                (1 - min ((u : ℝ) / (S : ℝ)) (1 - (u : ℝ) / (S : ℝ)))
        have hmS : min u (S - u) ≤ S :=
          le_trans (Nat.min_le_right u (S - u)) (Nat.sub_le S u)
        rw [pow_zero, mul_one]
        rw [hfold u hu]
        rw [htwoDiv (min u (S - u))]
        rw [hsubDiv (min u (S - u)) hmS]
        rw [← hminDiv (2 * min u (S - u)) (S - min u (S - u))]
        exact (hmulDiv (S : ℝ)
          ((min (2 * min u (S - u)) (S - min u (S - u)) : Nat) : ℝ) hSne).symm
      | succ n ih =>
        intro u hu
        let m := min u (S - u)
        have hm1 : m ≤ u := Nat.min_le_left u (S - u)
        have hm2 : m ≤ S - u := Nat.min_le_right u (S - u)
        have hm2S : 2 * m ≤ S := by
          have hcalc : m + m ≤ S := by
            calc
              m + m ≤ u + m := Nat.add_le_add_right hm1 m
              _ = m + u := Nat.add_comm u m
              _ ≤ (S - u) + u := Nat.add_le_add_right hm2 u
              _ = S := Nat.sub_add_cancel hu
          rw [two_mul]
          exact hcalc
        change ((((2 : Nat) ^ (n + 1)) * m + Q n (2 * m) : Nat) : ℝ) =
          (S : ℝ) * (2 : ℝ) ^ (n + 1) *
            (min ((u : ℝ) / (S : ℝ)) (1 - (u : ℝ) / (S : ℝ)) +
              psi n (2 * min ((u : ℝ) / (S : ℝ)) (1 - (u : ℝ) / (S : ℝ))) / 2)
        rw [hfold u hu]
        rw [htwoDiv m]
        let P : ℝ := psi n (((2 * m : Nat) : ℝ) / (S : ℝ))
        have hihP : ((Q n (2 * m) : Nat) : ℝ) =
            (S : ℝ) * (2 : ℝ) ^ n * P := ih (2 * m) hm2S
        change ((((2 : Nat) ^ (n + 1)) * m + Q n (2 * m) : Nat) : ℝ) =
          (S : ℝ) * (2 : ℝ) ^ (n + 1) *
            ((m : ℝ) / (S : ℝ) + P / 2)
        rw [Nat.cast_add, hihP]
        rw [Nat.cast_mul, Nat.cast_pow]
        norm_num
        have hScancel : (S : ℝ) * ((m : ℝ) / (S : ℝ)) = (m : ℝ) :=
          hmulDiv (S : ℝ) (m : ℝ) hSne
        have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) * (2 : ℝ) ^ n := by
          rw [pow_succ]
          ring
        calc
          ((2 : ℝ) ^ (n + 1)) * (m : ℝ) +
              (S : ℝ) * (2 : ℝ) ^ n * P
            = ((2 : ℝ) ^ (n + 1)) *
                  ((S : ℝ) * ((m : ℝ) / (S : ℝ))) +
                (S : ℝ) * (2 : ℝ) ^ n * P := by
                  rw [hScancel]
          _ = ((2 : ℝ) ^ (n + 1)) *
                  ((S : ℝ) * ((m : ℝ) / (S : ℝ))) +
                (S : ℝ) * ((2 : ℝ) ^ (n + 1)) * (P / 2) := by
                  rw [hpow]
                  ring
          _ = (S : ℝ) * ((2 : ℝ) ^ (n + 1)) *
                (((m : ℝ) / (S : ℝ)) + P / 2) := by
                  ring
    change (((Q q t : Nat) : ℝ) / ((S : ℝ) * (2 : ℝ) ^ q) = psi q ((t : ℝ) / (S : ℝ)) ∧
      (0 < t → psi q ((t : ℝ) / (S : ℝ)) / ((t : ℝ) / (S : ℝ)) =
        ((Q q t : Nat) : ℝ) / ((t : ℝ) * (2 : ℝ) ^ q)))
    have hQt := hMain q t ht
    have h2qne : (2 : ℝ) ^ q ≠ 0 := pow_ne_zero q h2ne
    constructor
    · rw [hQt]
      exact hdivMul ((S : ℝ) * (2 : ℝ) ^ q)
        (psi q ((t : ℝ) / (S : ℝ))) (mul_ne_zero hSne h2qne)
    · intro htpos
      rw [hQt]
      have htne : (t : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr htpos)
      have htSne : ((t : ℝ) / (S : ℝ)) ≠ 0 := div_ne_zero htne hSne
      have hprodTS : ((t : ℝ) / (S : ℝ)) * ((S : ℝ) * (t : ℝ)⁻¹) = 1 := by
        rw [div_eq_mul_inv]
        calc
          ((t : ℝ) * (S : ℝ)⁻¹) * ((S : ℝ) * (t : ℝ)⁻¹)
            = ((t : ℝ) * (t : ℝ)⁻¹) * ((S : ℝ)⁻¹ * (S : ℝ)) := by ring
          _ = (1 : ℝ) * (1 : ℝ) := by
                rw [mul_comm (S : ℝ)⁻¹ (S : ℝ)]
                rw [mul_inv_cancel₀ htne, mul_inv_cancel₀ hSne]
          _ = 1 := by rw [mul_one]
      have hinvTS : ((t : ℝ) / (S : ℝ))⁻¹ = (S : ℝ) * (t : ℝ)⁻¹ := by
        calc
          ((t : ℝ) / (S : ℝ))⁻¹
            = ((t : ℝ) / (S : ℝ))⁻¹ * 1 := by rw [mul_one]
          _ = ((t : ℝ) / (S : ℝ))⁻¹ *
                (((t : ℝ) / (S : ℝ)) * ((S : ℝ) * (t : ℝ)⁻¹)) := by
                  rw [← hprodTS]
          _ = (((t : ℝ) / (S : ℝ)) * ((t : ℝ) / (S : ℝ))⁻¹) *
                ((S : ℝ) * (t : ℝ)⁻¹) := by ring
          _ = 1 * ((S : ℝ) * (t : ℝ)⁻¹) := by
                rw [mul_inv_cancel₀ htSne]
          _ = (S : ℝ) * (t : ℝ)⁻¹ := by rw [one_mul]
      have hTBne : (t : ℝ) * (2 : ℝ) ^ q ≠ 0 :=
        mul_ne_zero htne h2qne
      have hprodTB :
          ((t : ℝ) * (2 : ℝ) ^ q) *
            ((t : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹) = 1 := by
        calc
          ((t : ℝ) * (2 : ℝ) ^ q) *
              ((t : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹)
            = ((t : ℝ) * (t : ℝ)⁻¹) *
                ((2 : ℝ) ^ q * ((2 : ℝ) ^ q)⁻¹) := by ring
          _ = (1 : ℝ) * (1 : ℝ) := by
                rw [mul_inv_cancel₀ htne, mul_inv_cancel₀ h2qne]
          _ = 1 := by rw [mul_one]
      have hinvTB :
          ((t : ℝ) * (2 : ℝ) ^ q)⁻¹ =
            (t : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹ := by
        calc
          ((t : ℝ) * (2 : ℝ) ^ q)⁻¹
            = ((t : ℝ) * (2 : ℝ) ^ q)⁻¹ * 1 := by rw [mul_one]
          _ = ((t : ℝ) * (2 : ℝ) ^ q)⁻¹ *
                (((t : ℝ) * (2 : ℝ) ^ q) *
                  ((t : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹)) := by rw [← hprodTB]
          _ = (((t : ℝ) * (2 : ℝ) ^ q) *
                  ((t : ℝ) * (2 : ℝ) ^ q)⁻¹) *
                ((t : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹) := by ring
          _ = 1 * ((t : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹) := by
                rw [mul_inv_cancel₀ hTBne]
          _ = (t : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹ := by rw [one_mul]
      have hL' :
          psi q ((t : ℝ) / (S : ℝ)) / ((t : ℝ) / (S : ℝ)) =
            psi q ((t : ℝ) / (S : ℝ)) * ((S : ℝ) * (t : ℝ)⁻¹) := by
        calc
          psi q ((t : ℝ) / (S : ℝ)) / ((t : ℝ) / (S : ℝ)) =
              psi q ((t : ℝ) / (S : ℝ)) * ((t : ℝ) / (S : ℝ))⁻¹ :=
                div_eq_mul_inv _ _
          _ = psi q ((t : ℝ) / (S : ℝ)) * ((S : ℝ) * (t : ℝ)⁻¹) := by
                rw [hinvTS]
      have hR' :
          ((S : ℝ) * (2 : ℝ) ^ q * psi q ((t : ℝ) / (S : ℝ))) /
              ((t : ℝ) * (2 : ℝ) ^ q) =
            ((S : ℝ) * (2 : ℝ) ^ q * psi q ((t : ℝ) / (S : ℝ))) *
              ((t : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹) := by
        calc
          ((S : ℝ) * (2 : ℝ) ^ q * psi q ((t : ℝ) / (S : ℝ))) /
              ((t : ℝ) * (2 : ℝ) ^ q) =
              ((S : ℝ) * (2 : ℝ) ^ q * psi q ((t : ℝ) / (S : ℝ))) *
                ((t : ℝ) * (2 : ℝ) ^ q)⁻¹ :=
                  div_eq_mul_inv _ _
          _ = ((S : ℝ) * (2 : ℝ) ^ q * psi q ((t : ℝ) / (S : ℝ))) *
                ((t : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹) := by
                  rw [hinvTB]
      rw [hL', hR']
      calc
        psi q ((t : ℝ) / (S : ℝ)) * ((S : ℝ) * (t : ℝ)⁻¹)
          = (S : ℝ) * psi q ((t : ℝ) / (S : ℝ)) * (t : ℝ)⁻¹ := by ring
        _ = (S : ℝ) * psi q ((t : ℝ) / (S : ℝ)) * (t : ℝ)⁻¹ * 1 := by rw [mul_one]
        _ = (S : ℝ) * psi q ((t : ℝ) / (S : ℝ)) * (t : ℝ)⁻¹ *
              ((2 : ℝ) ^ q * ((2 : ℝ) ^ q)⁻¹) := by
                rw [← mul_inv_cancel₀ h2qne]
        _ = ((S : ℝ) * (2 : ℝ) ^ q * psi q ((t : ℝ) / (S : ℝ))) *
              ((t : ℝ)⁻¹ * ((2 : ℝ) ^ q)⁻¹) := by ring
theorem long_gridnum_knot_membership_iff (q h den n : Nat) (hden : 0 < den) : n ∈ LongCert.gridNum q h den ↔ ∃ i t : Nat, i < 2 ^ q ∧ (t = 0 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 6) ∧ n = 6 * i + t ∧ n < 6 * 2 ^ q ∧ n * den < h * (6 * 2 ^ q) := by
    constructor
    · intro hn
      simp [LongCert.gridNum, List.mem_filter, List.mem_range] at hn
      simp only [and_assoc] at hn
      rcases hn with ⟨hrange, hres1, hres5, hcross⟩
      have htlt : n % 6 < 6 := Nat.mod_lt n (by norm_num)
      have htvals : n % 6 = 0 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 6 := by
        omega
      have hdm := Nat.div_add_mod n 6
      have hn_eq : n = 6 * (n / 6) + n % 6 := by
        omega
      have hi : n / 6 < 2 ^ q := by
        omega
      exact ⟨n / 6, n % 6, hi, htvals, hn_eq, hrange, hcross⟩
    · rintro ⟨i, t, hi, ht, hn_eq, hrange, hcross⟩
      subst n
      unfold LongCert.gridNum
      apply List.mem_filter.mpr
      constructor
      · exact List.mem_range.mpr hrange
      · have hsix : (6 * i) % 6 = 0 := by
          rw [Nat.mul_mod]
          norm_num
        have hmod : (6 * i + t) % 6 = t % 6 := by
          rw [Nat.add_mod, hsix]
          simp
        rw [hmod]
        rcases ht with rfl | rfl | rfl | rfl | rfl
        · simpa using hcross
        · simpa using hcross
        · simpa using hcross
        · simpa using hcross
        · simpa using hcross
theorem long_g01_inherited_ratio_profile_and_cap_interface (profile : ℕ → ℚ → ℚ) (top δ : ℚ) (hprofile0 : ∀ z : ℚ, profile 0 z = min (2 * min z (1 - z)) (1 - min z (1 - z))) (hprofilestep : ∀ (d : ℕ) (z : ℚ), profile (d + 1) z = min z (1 - z) + profile d (2 * min z (1 - z)) / 2) (hδ : 0 ≤ δ) (hcap : top + δ ≤ (11 : ℚ) / 400) : ((LongCert.G01.num : ℚ) / (LongCert.G01.den : ℚ) = (7 : ℚ) / 24 ∧ LongCert.G01.depth = 5 ∧ (0 : ℚ) < (LongCert.G01.num : ℚ) / (LongCert.G01.den : ℚ) ∧ (LongCert.G01.num : ℚ) / (LongCert.G01.den : ℚ) ≤ (1 : ℚ) / 3 ∧ (LongCert.G01.num : ℚ) / (LongCert.G01.den : ℚ) < (3 : ℚ) / 10 ∧ (0 : ℚ) ≤ (3 : ℚ) / 10 ∧ (3 : ℚ) / 10 ≤ (1 : ℚ) / 3 ∧ (1 : ℚ) - (3 : ℚ) / 10 = (7 : ℚ) / 10) ∧ (∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ (∀ i ∈ (LongCert.gridNum LongCert.G01.depth 7 10).toFinset, 0 < i → c * ((i : ℚ) / ((6 * 2 ^ LongCert.G01.depth : ℕ) : ℚ)) ≤ profile LongCert.G01.depth ((i : ℚ) / ((6 * 2 ^ LongCert.G01.depth : ℕ) : ℚ))) ∧ c * ((7 : ℚ) / 10) ≤ profile LongCert.G01.depth ((7 : ℚ) / 10) ∧ (c = 1 ∨ (∃ i ∈ (LongCert.gridNum LongCert.G01.depth 7 10).toFinset, 0 < i ∧ profile LongCert.G01.depth ((i : ℚ) / ((6 * 2 ^ LongCert.G01.depth : ℕ) : ℚ)) = c * ((i : ℚ) / ((6 * 2 ^ LongCert.G01.depth : ℕ) : ℚ))) ∨ profile LongCert.G01.depth ((7 : ℚ) / 10) = c * ((7 : ℚ) / 10))) ∧ top ≤ (11 : ℚ) / 400 := by
  have hnonneg : ∀ (d : ℕ) (z : ℚ), 0 ≤ z → z ≤ 1 → 0 ≤ profile d z := by
    intro d
    induction d with
    | zero =>
        intro z hz0 hz1
        rw [hprofile0 z]
        have hx0 : 0 ≤ min z (1 - z) := le_min hz0 (by linarith)
        have hx1 : min z (1 - z) ≤ 1 := le_trans (min_le_left z (1 - z)) hz1
        exact le_min (by linarith) (by linarith)
    | succ d ih =>
        intro z hz0 hz1
        rw [hprofilestep d z]
        have hx0 : 0 ≤ min z (1 - z) := le_min hz0 (by linarith)
        have hxz : min z (1 - z) ≤ z := min_le_left z (1 - z)
        have hx1z : min z (1 - z) ≤ 1 - z := min_le_right z (1 - z)
        have hxh : min z (1 - z) ≤ (1 : ℚ) / 2 := by linarith
        have h2x0 : 0 ≤ 2 * min z (1 - z) := by linarith
        have h2x1 : 2 * min z (1 - z) ≤ 1 := by linarith
        have hp : 0 ≤ profile d (2 * min z (1 - z)) := ih (2 * min z (1 - z)) h2x0 h2x1
        linarith
  have hpos : ∀ (d : ℕ) (z : ℚ), 0 < z → z < 1 → 0 < profile d z := by
    intro d
    induction d with
    | zero =>
        intro z hz0 hz1
        rw [hprofile0 z]
        have hx0 : 0 < min z (1 - z) := lt_min hz0 (by linarith)
        have hxle : min z (1 - z) ≤ (1 : ℚ) / 2 := by
          have hxz : min z (1 - z) ≤ z := min_le_left z (1 - z)
          have hx1z : min z (1 - z) ≤ 1 - z := min_le_right z (1 - z)
          linarith
        exact lt_min (by linarith) (by linarith)
    | succ d ih =>
        intro z hz0 hz1
        rw [hprofilestep d z]
        have hx0 : 0 < min z (1 - z) := lt_min hz0 (by linarith)
        have hxle : min z (1 - z) ≤ (1 : ℚ) / 2 := by
          have hxz : min z (1 - z) ≤ z := min_le_left z (1 - z)
          have hx1z : min z (1 - z) ≤ 1 - z := min_le_right z (1 - z)
          linarith
        have h2x0 : 0 ≤ 2 * min z (1 - z) := by linarith
        have h2x1 : 2 * min z (1 - z) ≤ 1 := by linarith
        have hp : 0 ≤ profile d (2 * min z (1 - z)) := hnonneg d (2 * min z (1 - z)) h2x0 h2x1
        linarith
  have hnumden : ((LongCert.G01.num : ℚ) / (LongCert.G01.den : ℚ)) = (7 : ℚ) / 24 := rfl
  have hdepth : LongCert.G01.depth = 5 := rfl
  let D : ℕ := 6 * 2 ^ LongCert.G01.depth
  have hDpos : (0 : ℚ) < (D : ℚ) := by
    dsimp [D]
    rw [hdepth]
    norm_num
  have hgridz : ∀ i, i ∈ (LongCert.gridNum LongCert.G01.depth 7 10).toFinset → 0 < i → 0 < (i : ℚ) / (D : ℚ) ∧ (i : ℚ) / (D : ℚ) < 1 := by
    intro i hi hi_pos
    have hmemList : i ∈ LongCert.gridNum LongCert.G01.depth 7 10 := by simpa using hi
    dsimp [LongCert.gridNum] at hmemList
    have hmem := List.mem_filter.mp hmemList
    have hi_lt_nat : i < D := by
      dsimp [D]
      exact List.mem_range.mp hmem.1
    constructor
    · exact div_pos (by exact_mod_cast hi_pos) hDpos
    · exact (div_lt_one hDpos).mpr (by exact_mod_cast hi_lt_nat)
  let S : Finset ℕ := (LongCert.gridNum LongCert.G01.depth 7 10).toFinset.filter (fun i => 0 < i)
  let r : ℕ → ℚ := fun i => profile LongCert.G01.depth ((i : ℚ) / (D : ℚ)) / ((i : ℚ) / (D : ℚ))
  let e : ℚ := profile LongCert.G01.depth ((7 : ℚ) / 10) / ((7 : ℚ) / 10)
  let T : Finset ℚ := insert e (S.image r)
  have heT : e ∈ T := by
    dsimp [T]
    exact Finset.mem_insert.mpr (Or.inl rfl)
  have hTne : T.Nonempty := ⟨e, heT⟩
  have hTpos : ∀ x ∈ T, 0 < x := by
    intro x hx
    have hx' : x = e ∨ x ∈ S.image r := Finset.mem_insert.mp hx
    rcases hx' with hxe | hximg
    · rw [hxe]
      dsimp [e]
      exact div_pos (hpos LongCert.G01.depth ((7 : ℚ) / 10) (by norm_num) (by norm_num)) (by norm_num)
    · rcases Finset.mem_image.mp hximg with ⟨i, hiS, hri⟩
      rw [← hri]
      dsimp [r]
      have hiS' := Finset.mem_filter.mp hiS
      have hz := hgridz i hiS'.1 hiS'.2
      exact div_pos (hpos LongCert.G01.depth ((i : ℚ) / (D : ℚ)) hz.1 hz.2) hz.1
  let m : ℚ := T.min' hTne
  have hmpos : 0 < m := hTpos m (Finset.min'_mem T hTne)
  let c : ℚ := min (1 : ℚ) m
  have hcpos : 0 < c := by
    dsimp [c]
    exact lt_min (by norm_num) hmpos
  have hc_le_one : c ≤ 1 := by
    dsimp [c]
    exact min_le_left (1 : ℚ) m
  have hc_le_m : c ≤ m := by
    dsimp [c]
    exact min_le_right (1 : ℚ) m
  have hgrid_le : ∀ i, i ∈ (LongCert.gridNum LongCert.G01.depth 7 10).toFinset → 0 < i → c * ((i : ℚ) / ((6 * 2 ^ LongCert.G01.depth : ℕ) : ℚ)) ≤ profile LongCert.G01.depth ((i : ℚ) / ((6 * 2 ^ LongCert.G01.depth : ℕ) : ℚ)) := by
    intro i hi_grid hi_pos
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi_grid, hi_pos⟩
    have hriT : r i ∈ T := by
      dsimp [T]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, hiS, rfl⟩))
    have hm_le : m ≤ r i := Finset.min'_le T (r i) hriT
    have hc_le : c ≤ r i := le_trans hc_le_m hm_le
    have hz := hgridz i hi_grid hi_pos
    have hmul := mul_le_mul_of_nonneg_right hc_le (le_of_lt hz.1)
    have hcancel : r i * ((i : ℚ) / (D : ℚ)) = profile LongCert.G01.depth ((i : ℚ) / (D : ℚ)) := by
      dsimp [r]
      exact div_mul_cancel₀ _ (ne_of_gt hz.1)
    rw [hcancel] at hmul
    simpa [D] using hmul
  have hend_le : c * ((7 : ℚ) / 10) ≤ profile LongCert.G01.depth ((7 : ℚ) / 10) := by
    have hm_le : m ≤ e := Finset.min'_le T e heT
    have hc_le : c ≤ e := le_trans hc_le_m hm_le
    have hmul := mul_le_mul_of_nonneg_right hc_le (by norm_num : (0 : ℚ) ≤ (7 : ℚ) / 10)
    have hcancel : e * ((7 : ℚ) / 10) = profile LongCert.G01.depth ((7 : ℚ) / 10) := by
      dsimp [e]
      exact div_mul_cancel₀ _ (by norm_num)
    rw [hcancel] at hmul
    exact hmul
  have hm_mem : m ∈ T := Finset.min'_mem T hTne
  have hc_attain : c = 1 ∨ (∃ i ∈ (LongCert.gridNum LongCert.G01.depth 7 10).toFinset, 0 < i ∧ profile LongCert.G01.depth ((i : ℚ) / ((6 * 2 ^ LongCert.G01.depth : ℕ) : ℚ)) = c * ((i : ℚ) / ((6 * 2 ^ LongCert.G01.depth : ℕ) : ℚ))) ∨ profile LongCert.G01.depth ((7 : ℚ) / 10) = c * ((7 : ℚ) / 10) := by
    by_cases hc1 : c = 1
    · exact Or.inl hc1
    · have hmlt : m < 1 := by
        by_contra hnot
        have h1m : 1 ≤ m := le_of_not_gt hnot
        have hc_eq : c = 1 := by
          dsimp [c]
          exact min_eq_left h1m
        exact hc1 hc_eq
      have hcm : c = m := by
        dsimp [c]
        exact min_eq_right (le_of_lt hmlt)
      rcases Finset.mem_insert.mp hm_mem with hme | hmi
      · have hce : c = e := by rw [hcm, hme]
        have hend_eq : profile LongCert.G01.depth ((7 : ℚ) / 10) = c * ((7 : ℚ) / 10) := by
          have hcancel : e * ((7 : ℚ) / 10) = profile LongCert.G01.depth ((7 : ℚ) / 10) := by
            dsimp [e]
            exact div_mul_cancel₀ _ (by norm_num)
          rw [hce]
          exact hcancel.symm
        exact Or.inr (Or.inr hend_eq)
      · rcases Finset.mem_image.mp hmi with ⟨i, hiS, hri⟩
        have hiS' := Finset.mem_filter.mp hiS
        have hi_grid := hiS'.1
        have hi_pos := hiS'.2
        have hz := hgridz i hi_grid hi_pos
        have hcancel : r i * ((i : ℚ) / (D : ℚ)) = profile LongCert.G01.depth ((i : ℚ) / (D : ℚ)) := by
          dsimp [r]
          exact div_mul_cancel₀ _ (ne_of_gt hz.1)
        have hgrid_eq_D : profile LongCert.G01.depth ((i : ℚ) / (D : ℚ)) = c * ((i : ℚ) / (D : ℚ)) := by
          rw [← hcancel]
          rw [hri]
          rw [← hcm]
        have hgrid_eq : profile LongCert.G01.depth ((i : ℚ) / ((6 * 2 ^ LongCert.G01.depth : ℕ) : ℚ)) = c * ((i : ℚ) / ((6 * 2 ^ LongCert.G01.depth : ℕ) : ℚ)) := by
          simpa [D] using hgrid_eq_D
        exact Or.inr (Or.inl ⟨i, hi_grid, hi_pos, hgrid_eq⟩)
  constructor
  · rw [hnumden, hdepth]
    norm_num
  constructor
  · exact ⟨c, hcpos, hc_le_one, hgrid_le, hend_le, hc_attain⟩
  · linarith
theorem longcert_a02_grid_slack_and_ratio_exact (profile : ℕ → ℚ → ℚ) (hprofile0 : ∀ z : ℚ, profile 0 z = min (2 * min z (1 - z)) (1 - min z (1 - z))) (hprofilestep : ∀ (d : ℕ) (z : ℚ), profile (d + 1) z = min z (1 - z) + profile d (2 * min z (1 - z)) / 2) : LongCert.A02.num = 3 ∧ LongCert.A02.den = 16 ∧ LongCert.A02.depth = 4 ∧ LongCert.A02.height = 16 ∧ LongCert.gridNum 4 3 16 = [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16] ∧ LongCert.gridNum 4 3 16 ++ [18] = [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18] ∧ [(96 : ℚ) * (profile 4 ((0 : ℚ) / 96) - 2 * ((0 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((2 : ℚ) / 96) - 2 * ((2 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((3 : ℚ) / 96) - 2 * ((3 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((4 : ℚ) / 96) - 2 * ((4 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((6 : ℚ) / 96) - 2 * ((6 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((8 : ℚ) / 96) - 2 * ((8 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((9 : ℚ) / 96) - 2 * ((9 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((10 : ℚ) / 96) - 2 * ((10 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((12 : ℚ) / 96) - 2 * ((12 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((14 : ℚ) / 96) - 2 * ((14 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((15 : ℚ) / 96) - 2 * ((15 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((16 : ℚ) / 96) - 2 * ((16 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((18 : ℚ) / 96) - 2 * ((18 : ℚ) / 96))] = [(0 : ℚ), 8, 9, 12, 12, 16, 15, 16, 12, 16, 15, 16, 12] ∧ (∀ i : ℕ, i ∈ LongCert.gridNum 4 7 8 ++ [84] → 0 < i → ((3 : ℚ) / 7) * ((i : ℚ) / 96) ≤ profile 4 ((i : ℚ) / 96)) ∧ profile 4 ((84 : ℚ) / 96) = ((3 : ℚ) / 7) * ((84 : ℚ) / 96) := by
    have hA_num : LongCert.A02.num = 3 := rfl
    have hA_den : LongCert.A02.den = 16 := rfl
    have hA_depth : LongCert.A02.depth = 4 := rfl
    have hA_height : LongCert.A02.height = 16 := rfl
    have hgrid1 : LongCert.gridNum 4 3 16 = [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16] := rfl
    have hgrid2 : LongCert.gridNum 4 3 16 ++ [18] = [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18] := by
      rw [hgrid1]
      rfl
    have hnonneg : ∀ (d : ℕ) (u : ℚ), 0 ≤ u → u ≤ 1 → 0 ≤ profile d u := by
      intro d
      induction d with
      | zero =>
          intro u hu0 hu1
          rw [hprofile0 u]
          have hx0 : 0 ≤ min u (1 - u) := le_min hu0 (by linarith)
          have hx1 : min u (1 - u) ≤ 1 := le_trans (min_le_left u (1 - u)) hu1
          have h2x0 : 0 ≤ 2 * min u (1 - u) := by linarith
          have h1x0 : 0 ≤ 1 - min u (1 - u) := by linarith
          exact le_min h2x0 h1x0
      | succ d ih =>
          intro u hu0 hu1
          rw [hprofilestep d u]
          have hx0 : 0 ≤ min u (1 - u) := le_min hu0 (by linarith)
          have hxle : 2 * min u (1 - u) ≤ 1 := by
            linarith [min_le_left u (1 - u), min_le_right u (1 - u)]
          have h2x0 : 0 ≤ 2 * min u (1 - u) := by linarith
          have hprev : 0 ≤ profile d (2 * min u (1 - u)) := ih _ h2x0 hxle
          linarith
    have hsymm : ∀ (d : ℕ) (u : ℚ), profile d u = profile d (1 - u) := by
      intro d
      induction d with
      | zero =>
          intro u
          rw [hprofile0 u, hprofile0 (1 - u)]
          have hmin : min (1 - u) (1 - (1 - u)) = min u (1 - u) := by
            rw [show (1 : ℚ) - (1 - u) = u by ring]
            exact min_comm (1 - u) u
          rw [hmin]
      | succ d ih =>
          intro u
          rw [hprofilestep d u, hprofilestep d (1 - u)]
          have hmin : min (1 - u) (1 - (1 - u)) = min u (1 - u) := by
            rw [show (1 : ℚ) - (1 - u) = u by ring]
            exact min_comm (1 - u) u
          rw [hmin]
    have hcaseA : ∀ w : ℚ, (1 : ℚ) / 8 ≤ w → w ≤ (1 : ℚ) / 4 →
        ((3 : ℚ) / 7) * (1 - w) ≤ profile 4 w := by
      intro w hw1 hw2
      have h4 : profile 4 w = w + profile 3 (2 * w) / 2 := by
        rw [hprofilestep 3 w]
        rw [min_eq_left (by linarith)]
      have h3 : profile 3 (2 * w) = 2 * w + profile 2 (4 * w) / 2 := by
        rw [hprofilestep 2 (2 * w)]
        have hm : min (2 * w) (1 - 2 * w) = 2 * w := min_eq_left (by linarith)
        rw [hm]
        rw [show 2 * (2 * w) = 4 * w by ring]
      have h2 : profile 2 (4 * w) = (1 - 4 * w) + profile 1 (2 * (1 - 4 * w)) / 2 := by
        rw [hprofilestep 1 (4 * w)]
        have hm : min (4 * w) (1 - 4 * w) = 1 - 4 * w := min_eq_right (by linarith)
        rw [hm]
      have harg0 : 0 ≤ 2 * (1 - 4 * w) := by linarith
      have harg1 : 2 * (1 - 4 * w) ≤ 1 := by linarith
      have hp1non : 0 ≤ profile 1 (2 * (1 - 4 * w)) := hnonneg 1 _ harg0 harg1
      have hlow : w + (1 : ℚ) / 4 ≤ profile 4 w := by
        linarith [h4, h3, h2, hp1non]
      linarith [hlow, hw1]
    have hcaseB : ∀ w : ℚ, (1 : ℚ) / 4 ≤ w → w ≤ (1 : ℚ) / 2 →
        ((3 : ℚ) / 7) * (1 - w) ≤ profile 4 w := by
      intro w hw1 hw2
      have h4 : profile 4 w = w + profile 3 (2 * w) / 2 := by
        rw [hprofilestep 3 w]
        rw [min_eq_left (by linarith)]
      have h3 : profile 3 (2 * w) = (1 - 2 * w) + profile 2 (2 * (1 - 2 * w)) / 2 := by
        rw [hprofilestep 2 (2 * w)]
        have hm : min (2 * w) (1 - 2 * w) = 1 - 2 * w := min_eq_right (by linarith)
        rw [hm]
      have harg0 : 0 ≤ 2 * (1 - 2 * w) := by linarith
      have harg1 : 2 * (1 - 2 * w) ≤ 1 := by linarith
      have hp2non : 0 ≤ profile 2 (2 * (1 - 2 * w)) := hnonneg 2 _ harg0 harg1
      have hlow : (1 : ℚ) / 2 ≤ profile 4 w := by
        linarith [h4, h3, hp2non]
      linarith [hlow, hw1]
    have hratio : ∀ z : ℚ, 0 < z → z ≤ (7 : ℚ) / 8 →
        ((3 : ℚ) / 7) * z ≤ profile 4 z := by
      intro z hz0 hzmax
      by_cases hzsmall : z ≤ (1 : ℚ) / 2
      · have h4 : profile 4 z = z + profile 3 (2 * z) / 2 := by
          rw [hprofilestep 3 z]
          rw [min_eq_left (by linarith)]
        have harg0 : 0 ≤ 2 * z := by linarith
        have harg1 : 2 * z ≤ 1 := by linarith
        have hp3non : 0 ≤ profile 3 (2 * z) := hnonneg 3 _ harg0 harg1
        have hzle : z ≤ profile 4 z := by linarith [h4, hp3non]
        linarith
      · have hzbig : (1 : ℚ) / 2 < z := lt_of_not_ge hzsmall
        let w : ℚ := 1 - z
        have hw1 : (1 : ℚ) / 8 ≤ w := by dsimp [w]; linarith
        have hw2 : w ≤ (1 : ℚ) / 2 := by dsimp [w]; linarith
        have hsym : profile 4 z = profile 4 w := by
          dsimp [w]
          exact hsymm 4 z
        have hrewrite : ((3 : ℚ) / 7) * z = ((3 : ℚ) / 7) * (1 - w) := by
          dsimp [w]
          ring
        rw [hrewrite, hsym]
        by_cases hwq : w ≤ (1 : ℚ) / 4
        · exact hcaseA w hw1 hwq
        · have hwq' : (1 : ℚ) / 4 ≤ w := le_of_lt (lt_of_not_ge hwq)
          exact hcaseB w hwq' hw2
    have hbound84 : ∀ i : ℕ, i ∈ LongCert.gridNum 4 7 8 ++ [84] → i ≤ 84 := by
      intro i hi
      have h := hi
      simp [LongCert.gridNum] at h
      omega
    have huniv : ∀ i : ℕ, i ∈ LongCert.gridNum 4 7 8 ++ [84] → 0 < i →
        ((3 : ℚ) / 7) * ((i : ℚ) / 96) ≤ profile 4 ((i : ℚ) / 96) := by
      intro i hi hpos
      have hi84 := hbound84 i hi
      have hz0 : (0 : ℚ) < (i : ℚ) / 96 := by
        have hiq : (0 : ℚ) < (i : ℚ) := by exact_mod_cast hpos
        linarith
      have hzle : (i : ℚ) / 96 ≤ (7 : ℚ) / 8 := by
        have hiq : (i : ℚ) ≤ 84 := by exact_mod_cast hi84
        linarith
      exact hratio ((i : ℚ) / 96) hz0 hzle
    have hvec : [(96 : ℚ) * (profile 4 ((0 : ℚ) / 96) - 2 * ((0 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((2 : ℚ) / 96) - 2 * ((2 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((3 : ℚ) / 96) - 2 * ((3 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((4 : ℚ) / 96) - 2 * ((4 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((6 : ℚ) / 96) - 2 * ((6 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((8 : ℚ) / 96) - 2 * ((8 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((9 : ℚ) / 96) - 2 * ((9 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((10 : ℚ) / 96) - 2 * ((10 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((12 : ℚ) / 96) - 2 * ((12 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((14 : ℚ) / 96) - 2 * ((14 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((15 : ℚ) / 96) - 2 * ((15 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((16 : ℚ) / 96) - 2 * ((16 : ℚ) / 96)), (96 : ℚ) * (profile 4 ((18 : ℚ) / 96) - 2 * ((18 : ℚ) / 96))] = [(0 : ℚ), 8, 9, 12, 12, 16, 15, 16, 12, 16, 15, 16, 12] := by
      norm_num [hprofile0, hprofilestep, min_def]
    have heq : profile 4 ((84 : ℚ) / 96) = ((3 : ℚ) / 7) * ((84 : ℚ) / 96) := by
      norm_num [hprofile0, hprofilestep, min_def]
    exact ⟨hA_num, hA_den, hA_depth, hA_height, hgrid1, hgrid2, hvec, huniv, heq⟩
theorem long_table_d_second_affine_defect_improvement (Y U : ℕ → ℝ) (c h : ℝ)
    (hPair : (c = 15 / 17 ∧ h = 5 / 16) ∨ (c = 10 / 11 ∧ h = 1 / 3))
    (hRange : ∀ q < 9, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
    (hMono : ∀ q < 8, Y q ≤ Y (q + 1))
    (hCuts : ∀ p < 9, (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 9,
        (((if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
          if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3) * Y q -
          (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ))))
    (hLift : ∀ q < 8, ∀ l h₁ a b : ℝ,
      (q = 0 ∧ l ≤ 0 ∧ Y 0 ≤ h₁) ∨ (0 < q ∧ l ≤ Y (q - 1) ∧ Y (q + 1) ≤ h₁) →
      (∀ v e : ℝ, 0 ≤ v → v ≤ 1 / 3 → l ≤ v → v ≤ h₁ → 0 ≤ e →
        (∀ k : ℕ, (2 : ℝ) ^ k * v ≤ 1 →
          min ((k : ℝ) * v) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v) ≤ e) → a * v + b ≤ e) →
      a * Y q + b ≤ U q) :
      (560 / 100) * Y 0 ≤ U 0 ∧ (245 / 100) * Y 1 ≤ U 1 ∧ (133 / 100) * Y 2 ≤ U 2 ∧
      (81 / 100) * Y 3 + 71 / 10000 ≤ U 3 ∧
      (-23 / 100) * Y 4 + 557 / 10000 ≤ U 4 ∧ (-46 / 100) * Y 5 + 1140 / 10000 ≤ U 5 := by
    obtain ⟨y0, y2, y3, y4, y5, y6, low2, low3, low4⟩ :=
      long_table_d_stage_one_block_tightening Y U c h hPair hRange hMono hCuts hLift
    have y0' : Y 0 ≤ 6 / 1000 := by linarith only [y0]
    have y2' : Y 2 ≤ 51 / 1000 := by linarith only [y2]
    have y3' : Y 3 ≤ 107 / 1000 := by linarith only [y3]
    have y4' : Y 4 ≤ 175 / 1000 := by linarith only [y4]
    have y5' : Y 5 ≤ 257 / 1000 := by linarith only [y5]
    have y6' : Y 6 ≤ 334 / 1000 := by linarith only [y6]
    have low2' : 1 / 1000 ≤ Y 2 := by linarith only [low2]
    have low3' : 11 / 1000 ≤ Y 3 := by linarith only [low3]
    have low4' : 33 / 1000 ≤ Y 4 := by linarith only [low4]
    have affine_between (a b c d l r v : ℝ) (hl : l ≤ v) (hr : v ≤ r)
        (hLeft : a * l + b ≤ c * l + d) (hRight : a * r + b ≤ c * r + d) : a * v + b ≤ c * v + d := by
      by_cases hs : a ≤ c
      · have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)
        nlinarith only [hLeft, hp]
      · have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hr)
        nlinarith only [hRight, hp]
    have from_envelope (v e l r a b : ℝ) (k : ℕ) (hl : l ≤ v) (hr : v ≤ r)
        (hCap : (2 : ℝ) ^ k * r ≤ 1)
        (hLeft : a * l + b ≤ min ((k : ℝ) * l) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * l))
        (hRight : a * r + b ≤ min ((k : ℝ) * r) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * r))
        (hEnv : ∀ i : ℕ, (2 : ℝ) ^ i * v ≤ 1 →
          min ((i : ℝ) * v) (1 / (2 : ℝ) ^ i + ((i : ℝ) - 3) * v) ≤ e) : a * v + b ≤ e := by
      have hvCap := (mul_le_mul_of_nonneg_left hr (show 0 ≤ (2 : ℝ) ^ k by positivity)).trans hCap
      have h₁ : a * v + b ≤ (k : ℝ) * v := by
        simpa only [add_zero] using affine_between a b (k : ℝ) 0 l r v hl hr
          (by simpa only [add_zero] using hLeft.trans (min_le_left _ _))
          (by simpa only [add_zero] using hRight.trans (min_le_left _ _))
      have h₂ : a * v + b ≤ 1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v := by
        simpa only [add_comm] using affine_between a b ((k : ℝ) - 3) (1 / (2 : ℝ) ^ k) l r v hl hr
          (by simpa only [add_comm] using hLeft.trans (min_le_right _ _))
          (by simpa only [add_comm] using hRight.trans (min_le_right _ _))
      exact (le_min h₁ h₂).trans (hEnv k hvCap)
    have u0 : (560 / 100) * Y 0 + 0 ≤ U 0 := by
      apply hLift 0 (by norm_num) 0 (6 / 1000) (560 / 100) 0 (Or.inl ⟨rfl, le_rfl, y0'⟩)
      intro v e hv0 _ _ hv _ hEnv
      exact from_envelope v e 0 (6 / 1000) (560 / 100) 0 6 hv0 hv
        (by norm_num) (by norm_num) (by norm_num) hEnv
    have u1 : (245 / 100) * Y 1 + 0 ≤ U 1 := by
      apply hLift 1 (by norm_num) 0 (51 / 1000) (245 / 100) 0
        (Or.inr ⟨by norm_num, (hRange 0 (by norm_num)).1, y2'⟩)
      intro v e hv0 _ _ hv _ hEnv
      exact from_envelope v e 0 (51 / 1000) (245 / 100) 0 3 hv0 hv
        (by norm_num) (by norm_num) (by norm_num) hEnv
    have u2 : (133 / 100) * Y 2 + 0 ≤ U 2 := by
      apply hLift 2 (by norm_num) 0 (107 / 1000) (133 / 100) 0
        (Or.inr ⟨by norm_num, (hRange 1 (by norm_num)).1, y3'⟩)
      intro v e hv0 _ _ hv _ hEnv
      exact from_envelope v e 0 (107 / 1000) (133 / 100) 0 2 hv0 hv
        (by norm_num) (by norm_num) (by norm_num) hEnv
    have u3 : (81 / 100) * Y 3 + 71 / 10000 ≤ U 3 := by
      apply hLift 3 (by norm_num) (1 / 1000) (175 / 1000) (81 / 100) (71 / 10000)
        (Or.inr ⟨by norm_num, low2', y4'⟩)
      intro v e _ _ hvLow hvHigh _ hEnv
      by_cases h8 : v ≤ 1 / 256
      · exact from_envelope v e (1 / 1000) (1 / 256) (81 / 100) (71 / 10000) 8 hvLow h8
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · by_cases h3 : v ≤ 1 / 8
        · exact from_envelope v e (1 / 256) (1 / 8) (81 / 100) (71 / 10000) 3 (le_of_not_ge h8) h3
            (by norm_num) (by norm_num) (by norm_num) hEnv
        · exact from_envelope v e (1 / 8) (175 / 1000) (81 / 100) (71 / 10000) 1 (le_of_not_ge h3) hvHigh
            (by norm_num) (by norm_num) (by norm_num) hEnv
    have u4 : (-23 / 100) * Y 4 + 557 / 10000 ≤ U 4 := by
      apply hLift 4 (by norm_num) (11 / 1000) (257 / 1000) (-23 / 100) (557 / 10000)
        (Or.inr ⟨by norm_num, low3', y5'⟩)
      intro v e _ _ hvLow _ he hEnv
      by_cases h5 : v ≤ 1 / 32
      · exact from_envelope v e (11 / 1000) (1 / 32) (-23 / 100) (557 / 10000) 5 hvLow h5
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · by_cases h2 : v ≤ 1 / 4
        · exact from_envelope v e (1 / 32) (1 / 4) (-23 / 100) (557 / 10000) 2 (le_of_not_ge h5) h2
            (by norm_num) (by norm_num) (by norm_num) hEnv
        · linarith only [h2, he]
    have u5 : (-46 / 100) * Y 5 + 1140 / 10000 ≤ U 5 := by
      apply hLift 5 (by norm_num) (33 / 1000) (334 / 1000) (-46 / 100) (1140 / 10000)
        (Or.inr ⟨by norm_num, low4', y6'⟩)
      intro v e _ _ hvLow _ he hEnv
      by_cases h3 : v ≤ 1 / 8
      · exact from_envelope v e (33 / 1000) (1 / 8) (-46 / 100) (1140 / 10000) 3 hvLow h3
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · by_cases h2 : v ≤ 1 / 4
        · exact from_envelope v e (1 / 8) (1 / 4) (-46 / 100) (1140 / 10000) 2 (le_of_not_ge h3) h2
            (by norm_num) (by norm_num) (by norm_num) hEnv
        · linarith only [h2, he]
    exact ⟨by simpa only [add_zero] using u0, by simpa only [add_zero] using u1,
      by simpa only [add_zero] using u2, u3, u4, u5⟩
theorem long_integer_block_reciprocal_chord_summation (L R : ℕ) (hL : 1 ≤ L) (hLR : L < R) (x A u : ℕ → ℝ) :
        (fun (I : Finset ℕ) (z p : ℕ → ℝ) (H : ℝ) =>
          (fun w : ℕ → ℝ =>
            (fun Y U : ℝ =>
              0 < H ∧ (∀ j ∈ I, 0 ≤ w j) ∧ (∑ j ∈ I, w j) = 1 ∧
              ((∀ j ∈ I, 0 ≤ x (j - 1)) →
                (∀ j ∈ I, (fun t : ℝ => (j : ℝ) * A j ≤
                  (1 - t) * (L : ℝ) * A L + t * (R : ℝ) * A R)
                    (((j : ℝ) - (L : ℝ)) / ((R : ℝ) - (L : ℝ)))) →
                ∀ δ : ℝ, (∑ j ∈ I, (A j * x (j - 1) - δ * p j * u j)) ≤
                  A R * z (R - 1) - A L * z (L - 1) + (A L - A R) * Y - δ * H * U) ∧
              (∀ m b : ℝ, (∀ j ∈ I, m * z j + b ≤ u j) → m * Y + b ≤ U) ∧
              (∀ lo hi : ℝ, (∀ j ∈ I, lo ≤ z j ∧ z j ≤ hi) → lo ≤ Y ∧ Y ≤ hi))
              (∑ j ∈ I, w j * z j) (∑ j ∈ I, w j * u j))
            (fun j => p j / H))
          (Finset.Ico L R) (fun j => ∑ r ∈ Finset.range j, x r)
          (fun j => 1 / ((j : ℝ) * ((j : ℝ) + 1))) ((1 : ℝ) / (L : ℝ) - 1 / (R : ℝ)) := by
      classical
      let I := Finset.Ico L R
      let z (j : ℕ) := ∑ r ∈ Finset.range j, x r
      let p (j : ℕ) : ℝ := 1 / ((j : ℝ) * ((j : ℝ) + 1))
      let H : ℝ := 1 / (L : ℝ) - 1 / (R : ℝ)
      let w (j : ℕ) := p j / H
      let Y := ∑ j ∈ I, w j * z j
      let U := ∑ j ∈ I, w j * u j
      let gap := A L - A R
      let C (j : ℕ) := A R + ((1 / (j : ℝ) - 1 / (R : ℝ)) / H) * gap
      have hL0 : 0 < (L : ℝ) := by exact_mod_cast hL
      have hLRReal : (L : ℝ) < (R : ℝ) := by exact_mod_cast hLR
      have hR0 : 0 < (R : ℝ) := hL0.trans hLRReal
      have hWidth : 0 < (R : ℝ) - (L : ℝ) := sub_pos.mpr hLRReal
      have hj0 (j : ℕ) (hj : j ∈ I) : 0 < (j : ℝ) := by
        have hjL : L ≤ j := (Finset.mem_Ico.mp hj).1
        exact hL0.trans_le (by exact_mod_cast hjL)
      have hReciprocal (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
          (1 / a - 1 / b) * (a * b) = b - a := by
        calc
          _ = (1 / a * a) * b - (1 / b * b) * a := by ring
          _ = _ := by rw [div_mul_cancel₀ _ ha, div_mul_cancel₀ _ hb, one_mul, one_mul]
      have hWidthEq : H * ((L : ℝ) * (R : ℝ)) = (R : ℝ) - (L : ℝ) :=
        hReciprocal L R (ne_of_gt hL0) (ne_of_gt hR0)
      have hH : 0 < H := by
        by_contra! hNonpos
        have h := mul_nonpos_of_nonpos_of_nonneg hNonpos (mul_nonneg hL0.le hR0.le)
        rw [hWidthEq] at h
        exact (not_le_of_gt hWidth) h
      have telescope (f : ℕ → ℝ) (v : ℕ) (hv : L ≤ v) :
          (∑ j ∈ Finset.Ico L v, (f j - f (j + 1))) = f L - f v := by
        induction v with
        | zero =>
          have he : L = 0 := by omega
          rw [he]
          simp
        | succ v ih =>
          by_cases h : L ≤ v
          · have hSplit : Finset.Ico L (v + 1) = insert v (Finset.Ico L v) := by
              ext j
              simp only [Finset.mem_Ico, Finset.mem_insert]
              omega
            have hvnot : v ∉ Finset.Ico L v := by simp [Finset.mem_Ico]
            change (∑ j ∈ Finset.Ico L (v + 1), (f j - f (j + 1))) = f L - f (v + 1)
            rw [hSplit, Finset.sum_insert hvnot, ih h]
            ring
          · have he : L = v + 1 := by omega
            change (∑ j ∈ Finset.Ico L (v + 1), (f j - f (j + 1))) = f L - f (v + 1)
            rw [he]
            simp
      have hW (j : ℕ) (_hj : j ∈ I) : 0 ≤ w j := div_nonneg (by dsimp [p]; positivity) hH.le
      have hPDiff (j : ℕ) (hj : j ∈ I) :
          p j = 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
        have hJ := hj0 j hj
        have hJ1 : 0 < (j : ℝ) + 1 := by positivity
        dsimp only [p]
        rw [Nat.cast_add, Nat.cast_one]
        apply (div_eq_iff (mul_ne_zero (ne_of_gt hJ) (ne_of_gt hJ1))).mpr
        rw [hReciprocal _ _ (ne_of_gt hJ) (ne_of_gt hJ1)]
        ring
      have hWSum : (∑ j ∈ I, w j) = 1 := by
        calc
          _ = ∑ j ∈ I, (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) / H :=
            Finset.sum_congr rfl (fun j hj => by dsimp only [w]; rw [hPDiff j hj])
          _ = (∑ j ∈ I, (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ))) / H := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
          _ = H / H := by rw [telescope (fun j => 1 / (j : ℝ)) R hLR.le]
          _ = 1 := div_self (ne_of_gt hH)
      have hConst (b : ℝ) : (∑ j ∈ I, w j * b) = b := by rw [← Finset.sum_mul, hWSum, one_mul]
      have hZDiff (j : ℕ) (hj : j ∈ I) : z j - z (j - 1) = x (j - 1) := by
        have hjL : L ≤ j := (Finset.mem_Ico.mp hj).1
        have h : z ((j - 1) + 1) = z (j - 1) + x (j - 1) := Finset.sum_range_succ x (j - 1)
        rw [show j - 1 + 1 = j by omega] at h
        linarith only [h]
      have hCLeft : C L = A L := by
        change A R + H / H * gap = A L
        rw [div_self (ne_of_gt hH), one_mul]
        dsimp only [gap]
        ring
      have hCRight : C R = A R := by simp [C]
      have hCDiff (j : ℕ) (hj : j ∈ I) : C j - C (j + 1) = w j * gap := by
        dsimp only [C, w]
        rw [hPDiff j hj]
        ring
      have hChordIdentity (j : ℕ) (hj : j ∈ I) :
          (fun t : ℝ => (j : ℝ) * C j =
            (1 - t) * (L : ℝ) * A L + t * (R : ℝ) * A R)
              (((j : ℝ) - (L : ℝ)) / ((R : ℝ) - (L : ℝ))) := by
        let t := ((j : ℝ) - (L : ℝ)) / ((R : ℝ) - (L : ℝ))
        change (j : ℝ) * C j = (1 - t) * (L : ℝ) * A L + t * (R : ℝ) * A R
        have hT : t * ((R : ℝ) - (L : ℝ)) = (j : ℝ) - (L : ℝ) :=
          div_mul_cancel₀ _ (ne_of_gt hWidth)
        have hDen : H * (R : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hH) (ne_of_gt hR0)
        have hPart : ((1 / (j : ℝ) - 1 / (R : ℝ)) / H) * (j : ℝ) = (1 - t) * (L : ℝ) := by
          calc
            _ = ((R : ℝ) - (j : ℝ)) / (H * (R : ℝ)) := by
              apply (eq_div_iff_mul_eq hDen).mpr
              calc
                _ = ((1 / (j : ℝ) - 1 / (R : ℝ)) / H * H) * ((j : ℝ) * (R : ℝ)) := by ring
                _ = _ := by
                  rw [div_mul_cancel₀ _ (ne_of_gt hH), hReciprocal _ _ (ne_of_gt (hj0 j hj)) (ne_of_gt hR0)]
            _ = _ := by
              apply (div_eq_iff hDen).mpr
              calc
                _ = ((R : ℝ) - (L : ℝ)) - ((j : ℝ) - (L : ℝ)) := by ring
                _ = (1 - t) * ((R : ℝ) - (L : ℝ)) := by rw [← hT]; ring
                _ = _ := by rw [← hWidthEq]; ring
        have hJ : (j : ℝ) = (1 - t) * (L : ℝ) + t * (R : ℝ) := by
          calc
            _ = (L : ℝ) + t * ((R : ℝ) - (L : ℝ)) := by rw [hT]; ring
            _ = _ := by ring
        calc
          _ = (j : ℝ) * A R + (((1 / (j : ℝ) - 1 / (R : ℝ)) / H) * (j : ℝ)) * gap := by
            dsimp only [C]
            ring
          _ = ((1 - t) * (L : ℝ) + t * (R : ℝ)) * A R + (1 - t) * (L : ℝ) * gap := by
            rw [hPart, hJ]
          _ = _ := by dsimp only [gap]; ring
      have hSummand (j : ℕ) (hj : j ∈ I) : C j * x (j - 1) =
          (C (j + 1) * z j - C j * z (j - 1)) + gap * (w j * z j) := by
        calc
          _ = C j * (z j - z (j - 1)) := by rw [hZDiff j hj]
          _ = (C (j + 1) * z j - C j * z (j - 1)) + (C j - C (j + 1)) * z j := by ring
          _ = _ := by rw [hCDiff j hj]; ring
      have hTelescoped :
          (∑ j ∈ I, (C (j + 1) * z j - C j * z (j - 1))) = C R * z (R - 1) - C L * z (L - 1) := by
        let f (j : ℕ) := -(C j * z (j - 1))
        calc
          _ = ∑ j ∈ I, (f j - f (j + 1)) := by
            apply Finset.sum_congr rfl
            intro j _
            have hr : j + 1 - 1 = j := by omega
            dsimp only [f]
            rw [hr]
            ring
          _ = f L - f R := telescope f R hLR.le
          _ = _ := by dsimp only [f]; ring
      have hBlockSum : (∑ j ∈ I, C j * x (j - 1)) = A R * z (R - 1) - A L * z (L - 1) + gap * Y := by
        calc
          _ = ∑ j ∈ I, ((C (j + 1) * z j - C j * z (j - 1)) + gap * (w j * z j)) :=
            Finset.sum_congr rfl hSummand
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hTelescoped, hCLeft, hCRight]
      have hCorrection (δ : ℝ) : (∑ j ∈ I, δ * p j * u j) = δ * H * U := by
        change _ = δ * H * ∑ j ∈ I, w j * u j
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        have hP : w j * H = p j := div_mul_cancel₀ _ (ne_of_gt hH)
        calc
          _ = δ * (w j * H) * u j := by rw [hP]
          _ = _ := by ring
      refine ⟨hH, hW, hWSum, ?_, ?_, ?_⟩
      · intro hx hChord δ
        change (∑ j ∈ I, (A j * x (j - 1) - δ * p j * u j)) ≤
          A R * z (R - 1) - A L * z (L - 1) + gap * Y - δ * H * U
        have hPoint (j : ℕ) (hj : j ∈ I) : A j ≤ C j := by
          have h := (hChord j hj).trans_eq (hChordIdentity j hj).symm
          by_contra! hOpp
          exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hOpp (hj0 j hj))
        calc
          _ ≤ ∑ j ∈ I, (C j * x (j - 1) - δ * p j * u j) :=
            Finset.sum_le_sum (fun j hj => sub_le_sub_right (mul_le_mul_of_nonneg_right (hPoint j hj) (hx j hj)) _)
          _ = _ := by rw [Finset.sum_sub_distrib, hBlockSum, hCorrection]
      · intro m b h
        change m * Y + b ≤ U
        calc
          m * Y + b = ∑ j ∈ I, w j * (m * z j + b) := by
            symm
            calc
              _ = ∑ j ∈ I, (m * (w j * z j) + w j * b) :=
                Finset.sum_congr rfl (fun _ _ => by ring)
              _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hConst]
          _ ≤ U := Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (h j hj) (hW j hj))
      · intro lo hi h
        change lo ≤ Y ∧ Y ≤ hi
        constructor
        · rw [← hConst lo]
          exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (h j hj).1 (hW j hj))
        · rw [← hConst hi]
          exact Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (h j hj).2 (hW j hj))
theorem long_analytic_table_b_caps_and_covered_through_five_twentyfourths (F B : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j =
          ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2)
        (hB : ∀ d j : ℕ, B d j = d * j - 2 * F d j) :
        (fun Cap : ℝ → ℝ → ℝ → ℝ → Prop =>
          (fun Covered : ℝ → ℝ → ℝ → ℝ → Prop =>
            Cap (1 / 3) (3 / 16) (3 / 5) (1 / 100) ∧
            Cap (1 / 3) (1 / 5) (8 / 13) (1 / 100) ∧
            Cap (1 / 3) (5 / 24) (2 / 3) (1 / 100) ∧
            Covered (1 / 3) (5 / 24) 0 (1 / 100))
            (fun a hmax b0 M => ∀ u beta : ℝ, 0 ≤ u → u ≤ hmax → u ≤ beta → beta ≤ 1 / 3 → b0 ≤ beta →
              ∃ h c : ℝ, 0 < h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧ 0 ≤ c ∧ c ≤ 1 ∧
                (∀ d m : ℕ, (m : ℝ) ≤ (1 - beta) * (2 : ℝ) ^ d →
                  c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M))
          (fun a h c M => ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
              (∀ i < T, 0 ≤ x i) → (∑ i ∈ Finset.range T, x i) ≤ h →
              (∀ i < T, m i ≤ 2 ^ d ∧ (m i : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (i + 1), x s) →
              (∀ ell : ℕ, 1 ≤ ell → ell ≤ 512 →
                (fun (coeff Ecut : ℕ → ℕ → ℝ) =>
                  S ≤ ∑ i ∈ Finset.range T, (coeff ell (i + 1) * x i - Ecut ell (i + 1) *
                    ((B d (m i) : ℝ) / (2 : ℝ) ^ d - 2 * ((m i : ℝ) / (2 : ℝ) ^ d))))
                  (fun l j => (a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
                    (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
                  (fun l j => if l ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0)) → S ≤ M) := by
    classical
    let Cap (a h c M : ℝ) : Prop :=
      ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
            (∀ i < T, 0 ≤ x i) → (∑ i ∈ Finset.range T, x i) ≤ h →
            (∀ i < T, m i ≤ 2 ^ d ∧ (m i : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (i + 1), x s) →
            (∀ ell : ℕ, 1 ≤ ell → ell ≤ 512 →
              (fun (coeff Ecut : ℕ → ℕ → ℝ) =>
                S ≤ ∑ i ∈ Finset.range T, (coeff ell (i + 1) * x i - Ecut ell (i + 1) *
                  ((B d (m i) : ℝ) / (2 : ℝ) ^ d - 2 * ((m i : ℝ) / (2 : ℝ) ^ d))))
                (fun l j => (a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
                  (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
                (fun l j => if l ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0)) → S ≤ M
    let Covered (a hmax b0 M : ℝ) : Prop :=
      ∀ u beta : ℝ, 0 ≤ u → u ≤ hmax → u ≤ beta → beta ≤ 1 / 3 → b0 ≤ beta →
            ∃ h c : ℝ, 0 < h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧ 0 ≤ c ∧ c ≤ 1 ∧
              (∀ d m : ℕ, (m : ℝ) ≤ (1 - beta) * (2 : ℝ) ^ d →
                c * (m : ℝ) ≤ (B d m : ℝ)) ∧ Cap a h c M
    let Good (c gamma M : ℝ) : Prop :=
      ∃ (cuts : Finset ℕ) (weight : ℕ → ℝ),
        (∀ l ∈ cuts, ∃ p : ℕ, l = 2 ^ p) ∧
        (∀ l ∈ cuts, 1 ≤ l ∧ l ≤ 512) ∧
        (∀ l ∈ cuts, 0 ≤ weight l) ∧ (∑ l ∈ cuts, weight l) = 1 ∧
        (∀ q : ℕ, (∑ l ∈ cuts, weight l *
          (((1 / 3 : ℝ) + (1 - c * (if (2 : ℕ) ^ q ≤ l then 1 else 0)) * (q : ℝ)) /
              ((2 ^ q : ℕ) : ℝ) - (2 + gamma) / ((max (2 ^ q) l : ℕ) : ℝ))) ≤ M)
    change Cap (1 / 3) (3 / 16) (3 / 5) (1 / 100) ∧
      Cap (1 / 3) (1 / 5) (8 / 13) (1 / 100) ∧
      Cap (1 / 3) (5 / 24) (2 / 3) (1 / 100) ∧
      Covered (1 / 3) (5 / 24) 0 (1 / 100)
    have capOfMix (h c gamma M : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hGamma : 0 ≤ gamma) (hM : 0 ≤ M)
        (hBudget : (M + gamma / 513) * h ≤ 1 / 100) (good : Good c gamma M)
        (hSlope : ∀ d m : ℕ, (m : ℝ) / (2 : ℝ) ^ d ≤ h →
          gamma * ((m : ℝ) / (2 : ℝ) ^ d) ≤ (B d m : ℝ) / (2 : ℝ) ^ d - 2 * ((m : ℝ) / (2 : ℝ) ^ d)) :
        Cap (1 / 3) h c (1 / 100) := by
      intro d T S x m hT hX hMass hm hAllCuts
      obtain ⟨cuts, weight, hDyadic, hIndices, hWeight, hNorm, hEndpoint⟩ := good
      let R := Finset.range T
      let D : ℝ := (2 : ℝ) ^ d
      let X : ℝ := ∑ i ∈ R, x i
      let z (i : ℕ) : ℝ := (m i : ℝ) / D
      let u (i : ℕ) : ℝ := (B d (m i) : ℝ) / D - 2 * z i
      let A (l j : ℕ) : ℝ :=
        ((1 / 3 : ℝ) + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
          (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
      have hZ (i : ℕ) (hi : i < T) : z i = ∑ r ∈ Finset.range (i + 1), x r := (hm i hi).2
      have hDefect (i : ℕ) (hi : i < T) : gamma * z i ≤ u i := by
        apply hSlope d (m i)
        change z i ≤ h
        rw [hZ i hi]
        exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_of_lt hi))
          (fun k hk _ => hX k (Finset.mem_range.mp hk))).trans hMass
      have hMix : ∀ j : ℕ, 1 ≤ j → j ≤ T →
          (∑ l ∈ cuts, weight l * (A l j - gamma / ((max j l : ℕ) : ℝ))) ≤ M := by
        intro j hj hjT
        exact long_dyadic_endpoint_tests_bound_adjusted_cut_mixture F hF (1 / 3) c gamma M hc0 hc1
          hGamma cuts weight hDyadic hWeight hEndpoint j hj
      have hCut (l : ℕ) (hl : l ∈ cuts) : S ≤ ∑ i ∈ R,
          (A l (i + 1) * x i - if l ≤ i + 1 then
            u i / (((i + 1 : ℕ) : ℝ) * (((i + 1 : ℕ) : ℝ) + 1)) else 0) := by
        have h := hAllCuts l (hIndices l hl).1 (hIndices l hl).2
        refine h.trans_eq ?_
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hli : l ≤ i + 1
        · simp only [A, u, z, D, ite_eq_left hli]
          ring
        · simp only [A, u, z, D, ite_eq_right hli, zero_mul, sub_zero]
      have hScore : S ≤ (M + gamma / ((T : ℝ) + 1)) * X :=
        long_mixture_linear_defect_criterion_with_exact_finite_remainder T (by omega)
          cuts weight (fun l hl => ⟨(hIndices l hl).1, (hIndices l hl).2.trans hT⟩)
          hWeight hNorm x z u A gamma M S hGamma hX hZ hDefect hCut hMix
      have h513 : (513 : ℝ) ≤ (T : ℝ) + 1 := by exact_mod_cast (show 513 ≤ T + 1 by omega)
      have hInv : (1 : ℝ) / ((T : ℝ) + 1) ≤ 1 / 513 := one_div_le_one_div_of_le (by norm_num) h513
      have hRem : gamma / ((T : ℝ) + 1) ≤ gamma / 513 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hInv hGamma
      have hX0 : 0 ≤ X := Finset.sum_nonneg (fun i hi => hX i (Finset.mem_range.mp hi))
      have hSlope0 : 0 ≤ M + gamma / 513 := add_nonneg hM (div_nonneg hGamma (by norm_num))
      calc
        S ≤ (M + gamma / ((T : ℝ) + 1)) * X := hScore
        _ ≤ (M + gamma / 513) * X := mul_le_mul_of_nonneg_right (add_le_add le_rfl hRem) hX0
        _ ≤ (M + gamma / 513) * h := mul_le_mul_of_nonneg_left hMass hSlope0
        _ ≤ 1 / 100 := hBudget
    have witnesses : Good (3 / 5) (2 / 3) (51 / 1000) ∧
        Good (8 / 13) (2 / 3) (243 / 5000) ∧ Good (2 / 3) (3 / 5) (23 / 500) :=
      long_exact_table_b_three_dyadic_mixture_endpoint_caps
    have paired := long_dyadic_boundary_paired_fifth_density_bound F B hF hB
    have cap316 : Cap (1 / 3) (3 / 16) (3 / 5) (1 / 100) := by
      refine capOfMix (3 / 16) (3 / 5) (2 / 3) (51 / 1000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) witnesses.1 ?_
      intro d m hz
      exact (paired.2.2 d m).1 (hz.trans (by norm_num))
    have cap15 : Cap (1 / 3) (1 / 5) (8 / 13) (1 / 100) :=
      capOfMix (1 / 5) (8 / 13) (2 / 3) (243 / 5000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) witnesses.2.1
        (fun d m hz => (paired.2.2 d m).1 hz)
    have cap524 : Cap (1 / 3) (5 / 24) (2 / 3) (1 / 100) :=
      capOfMix (5 / 24) (2 / 3) (3 / 5) (23 / 500)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) witnesses.2.2
        (fun d m hz => (paired.2.2 d m).2 hz)
    have lower := long_dyadic_boundary_complement_and_low_range_ratios F B hF hB
    have ratio316 : ∀ d m : ℕ, (m : ℝ) ≤ (1 - (3 / 16 : ℝ)) * (2 : ℝ) ^ d →
        (8 / 13 : ℝ) * (m : ℝ) ≤ (B d m : ℝ) :=
      lower.2.1 (3 / 16) (8 / 13) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [min_def])
    have ratio15 : ∀ d m : ℕ, (m : ℝ) ≤ (1 - (1 / 5 : ℝ)) * (2 : ℝ) ^ d →
        (2 / 3 : ℝ) * (m : ℝ) ≤ (B d m : ℝ) := by
      intro d m hm
      exact paired.2.1 d m (by simpa only [show (1 - 1 / 5 : ℝ) = 4 / 5 by norm_num] using hm)
    have liftRatio (b beta c : ℝ) (hb : b ≤ beta)
        (hRatio : ∀ d m : ℕ, (m : ℝ) ≤ (1 - b) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ)) :
        ∀ d m : ℕ, (m : ℝ) ≤ (1 - beta) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ) := by
      intro d m hm
      exact hRatio d m (hm.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hb 1) (pow_nonneg (by norm_num) _)))
    refine ⟨cap316, cap15, cap524, ?_⟩
    intro u beta hu0 hu huBeta hBeta _
    by_cases hu980 : u ≤ 9 / 80
    · have hEarly : Cap (1 / 3) (9 / 80) 0 (1 / 100) :=
        (long_analytic_early_unit_cut_caps_for_tables_a_b_c_e F B hF hB).2.2.1
      exact ⟨9 / 80, 0, by norm_num, by norm_num, hu980, le_rfl, zero_le_one,
        fun d m _ => by simp, hEarly⟩
    by_cases hu16 : u ≤ 1 / 6
    · have hEarly : Cap (1 / 3) (1 / 6) (27 / 71) (1 / 100) :=
        (long_analytic_small_mass_caps_for_tables_d_g_b F B hF hB).2.2
      exact ⟨1 / 6, 27 / 71, by norm_num, by norm_num, hu16, by norm_num, by norm_num,
        liftRatio (9 / 80) beta (27 / 71) ((le_of_not_ge hu980).trans huBeta) lower.2.2.1, hEarly⟩
    by_cases hu316 : u ≤ 3 / 16
    · exact ⟨3 / 16, 3 / 5, by norm_num, by norm_num, hu316, by norm_num, by norm_num,
        liftRatio (1 / 6) beta (3 / 5) ((le_of_not_ge hu16).trans huBeta) lower.2.2.2, cap316⟩
    by_cases hu15 : u ≤ 1 / 5
    · exact ⟨1 / 5, 8 / 13, by norm_num, by norm_num, hu15, by norm_num, by norm_num,
        liftRatio (3 / 16) beta (8 / 13) ((le_of_not_ge hu316).trans huBeta) ratio316, cap15⟩
    exact ⟨5 / 24, 2 / 3, by norm_num, by norm_num, hu, by norm_num, by norm_num,
      liftRatio (1 / 5) beta (2 / 3) ((le_of_not_ge hu15).trans huBeta) ratio15, cap524⟩
theorem section8_pointwise_cut_indicator_identity (w : List (Nat × Nat)) (j : Nat) (hg : LongCert.goodCuts w = true) (hIdx : List.Nodup (w.map (fun p : Nat × Nat => p.1))) (hj : 1 ≤ j) (p : Nat × Nat) (hp : p ∈ List.toFinset w) (hell : 0 < p.1) : ((p.2 : ℚ) * min (1 : ℚ) (max (0 : ℚ) (2 - (j : ℚ) / (p.1 : ℚ))) = (p.2 : ℚ) - (if p.1 ≤ j - 1 then (p.2 : ℚ) else (0 : ℚ)) + 2 * ((if p.1 ≤ j - 1 then (p.2 : ℚ) else (0 : ℚ)) - (if p.1 ≤ (j - 1) / 2 then (p.2 : ℚ) else (0 : ℚ))) - (j : ℚ) * ((if p.1 ≤ j - 1 then (p.2 : ℚ) / (p.1 : ℚ) else (0 : ℚ)) - (if p.1 ≤ (j - 1) / 2 then (p.2 : ℚ) / (p.1 : ℚ) else (0 : ℚ)))) := by
    have hqpos : (0 : ℚ) < (p.1 : ℚ) := by exact_mod_cast hell
    by_cases hmid : p.1 ≤ (j - 1) / 2
    · have hlow : p.1 ≤ j - 1 := by omega
      have htwo : 2 * p.1 ≤ j := by omega
      have hc : (2 : ℚ) ≤ (j : ℚ) / (p.1 : ℚ) := by
        rw [le_div_iff₀ hqpos]
        exact_mod_cast htwo
      have hsub : 2 - (j : ℚ) / (p.1 : ℚ) ≤ 0 := by linarith
      rw [max_eq_left hsub, min_eq_right (by norm_num : (0 : ℚ) ≤ 1)]
      simp only [if_pos hmid, if_pos hlow]
      ring_nf
    · by_cases hup : p.1 ≤ j - 1
      · have htwo : j ≤ 2 * p.1 := by omega
        have hone : p.1 ≤ j := by omega
        have hc2 : (j : ℚ) / (p.1 : ℚ) ≤ 2 := by
          rw [div_le_iff₀ hqpos]
          exact_mod_cast htwo
        have hc1 : (1 : ℚ) ≤ (j : ℚ) / (p.1 : ℚ) := by
          have hcast : (p.1 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hone
          rw [le_div_iff₀ hqpos]
          simpa using hcast
        have hnonneg : 0 ≤ 2 - (j : ℚ) / (p.1 : ℚ) := by linarith
        have hleone : 2 - (j : ℚ) / (p.1 : ℚ) ≤ 1 := by linarith
        rw [max_eq_right hnonneg, min_eq_right hleone]
        simp only [if_neg hmid, if_pos hup]
        ring_nf
      · have hjle : j ≤ p.1 := by omega
        have hc1 : (j : ℚ) / (p.1 : ℚ) ≤ 1 := by
          have hcast : (j : ℚ) ≤ (p.1 : ℚ) := by exact_mod_cast hjle
          rw [div_le_iff₀ hqpos]
          simpa using hcast
        have hge : (1 : ℚ) ≤ 2 - (j : ℚ) / (p.1 : ℚ) := by linarith
        have hnonneg : 0 ≤ 2 - (j : ℚ) / (p.1 : ℚ) := by linarith
        rw [max_eq_right hnonneg, min_eq_left hge]
        simp only [if_neg hmid, if_neg hup]
        ring_nf
theorem long_aligned_dyadic_block_popcount_identity_and_increment_bounds (F : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j =
          ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2) :
        (fun f : ℕ → ℕ =>
          (∀ p k s : ℕ, s ≤ 2 ^ k →
            2 * f (p * 2 ^ k + s) + 2 * s * f p =
              2 * 2 ^ k * f p + k * p * 2 ^ k + 2 * s * f (p + 1) + 2 * f s) ∧
          (∀ p : ℕ, 1 ≤ p → f p + 1 ≤ f (p + 1) ∧ f (p + 1) ≤ f p + (p + 1)))
          (fun j => F j j) := by
    let f (j : ℕ) := F j j
    change (∀ p k s : ℕ, s ≤ 2 ^ k →
        2 * f (p * 2 ^ k + s) + 2 * s * f p =
          2 * 2 ^ k * f p + k * p * 2 ^ k + 2 * s * f (p + 1) + 2 * f s) ∧
      (∀ p : ℕ, 1 ≤ p → f p + 1 ≤ f (p + 1) ∧ f (p + 1) ≤ f p + (p + 1))
    obtain ⟨hEven, hOdd, hSplit, hWidth⟩ := long_popcount_prefix_parity_and_cube_split_bound F hF
    have powUpper (n : ℕ) : n ≤ (2 : ℕ) ^ n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        have hPos : 0 < (2 : ℕ) ^ n := pow_pos (by norm_num) _
        omega
    have same (d j : ℕ) (hjd : j ≤ d) : F d j = f j :=
      hWidth d j (hjd.trans (powUpper d))
    have even (r : ℕ) : f (2 * r) = 2 * f r + r := by
      calc
        _ = F (2 * r + 1) (2 * r) := (same _ _ (by omega)).symm
        _ = 2 * F (2 * r) r + r := hEven (2 * r) r
        _ = _ := by rw [same (2 * r) r (by omega)]
    have odd (r : ℕ) : f (2 * r + 1) = f r + f (r + 1) + r := by
      calc
        _ = F (2 * r + 1 + 1) (2 * r + 1) := (same _ _ (by omega)).symm
        _ = F (2 * r + 1) r + F (2 * r + 1) (r + 1) + r := hOdd (2 * r + 1) r
        _ = _ := by rw [same (2 * r + 1) r (by omega), same (2 * r + 1) (r + 1) (by omega)]
    have fZero : f 0 = 0 := by simp [f, hF]
    have fOne : f 1 = 0 := by simp [f, hF]
    have hBlock (p k s : ℕ) (hs : s ≤ 2 ^ k) :
        2 * f (p * 2 ^ k + s) + 2 * s * f p =
          2 * 2 ^ k * f p + k * p * 2 ^ k + 2 * s * f (p + 1) + 2 * f s := by
      induction k generalizing s with
      | zero =>
        have hCases : s = 0 ∨ s = 1 := by simp at hs; omega
        rcases hCases with rfl | rfl <;> simp [fZero, fOne, add_comm]
      | succ k ih =>
        let D : ℕ := 2 ^ k
        have hPow : (2 : ℕ) ^ (k + 1) = 2 * D := by rw [pow_succ]; exact Nat.mul_comm _ _
        change s ≤ 2 ^ (k + 1) at hs
        change 2 * f (p * 2 ^ (k + 1) + s) + 2 * s * f p =
          2 * 2 ^ (k + 1) * f p + (k + 1) * p * 2 ^ (k + 1) + 2 * s * f (p + 1) + 2 * f s
        rw [hPow] at hs ⊢
        have hParity : ∃ r : ℕ, s = 2 * r ∨ s = 2 * r + 1 := ⟨s / 2, by omega⟩
        obtain ⟨r, rfl | rfl⟩ := hParity
        · have hr : r ≤ D := by omega
          have hSmall := ih r hr
          change 2 * f (p * D + r) + 2 * r * f p =
            2 * D * f p + k * p * D + 2 * r * f (p + 1) + 2 * f r at hSmall
          rw [show p * (2 * D) + 2 * r = 2 * (p * D + r) by ring, even (p * D + r), even r]
          ring_nf at hSmall ⊢
          omega
        · have hr : r ≤ D := by omega
          have hrNext : r + 1 ≤ D := by omega
          have hSmall := ih r hr
          have hNext := ih (r + 1) hrNext
          change 2 * f (p * D + r) + 2 * r * f p =
            2 * D * f p + k * p * D + 2 * r * f (p + 1) + 2 * f r at hSmall
          change 2 * f (p * D + (r + 1)) + 2 * (r + 1) * f p =
            2 * D * f p + k * p * D + 2 * (r + 1) * f (p + 1) + 2 * f (r + 1) at hNext
          rw [show p * (2 * D) + (2 * r + 1) = 2 * (p * D + r) + 1 by ring, odd (p * D + r), odd r]
          rw [show p * D + r + 1 = p * D + (r + 1) by omega]
          ring_nf at hSmall hNext ⊢
          omega
    refine ⟨hBlock, ?_⟩
    intro p hp
    have hLower := hSplit (p + 1) p 1 (powUpper (p + 1))
    rw [same (p + 1) p (by omega), same (p + 1) 1 (by omega),
      min_eq_right hp, fOne, add_zero] at hLower
    have hLast : (∑ k ∈ Finset.range (p + 1), (p / 2 ^ k) % 2) ≤ p + 1 := by
      calc
        _ ≤ ∑ k ∈ Finset.range (p + 1), (1 : ℕ) := by
          apply Finset.sum_le_sum
          intro k hk
          have h := Nat.mod_lt (p / 2 ^ k) (by norm_num : 0 < (2 : ℕ))
          omega
        _ = _ := by simp
    have hStep : f (p + 1) = f p + ∑ k ∈ Finset.range (p + 1), (p / 2 ^ k) % 2 := by
      change F (p + 1) (p + 1) = _
      rw [hF (p + 1) (p + 1), Finset.sum_range_succ, ← hF (p + 1) p, same (p + 1) p (by omega)]
    exact ⟨hLower, hStep.le.trans (Nat.add_le_add_left hLast _)⟩
theorem longcert_a04_grid_ratio_exact (profile : Nat → ℚ → ℚ) (hprofile0 : ∀ z : ℚ, profile 0 z = min (2 * min z (1 - z)) (1 - min z (1 - z))) (hprofilestep : ∀ (d : Nat) (z : ℚ), profile (d + 1) z = min z (1 - z) + profile d (2 * min z (1 - z)) / 2) : LongCert.A04.num = 11 ∧ LongCert.A04.den = 48 ∧ LongCert.A04.depth = 4 ∧ LongCert.A04.height = 16 ∧ LongCert.gridNum 4 11 48 = [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21] ∧ (∀ i : Nat, i ∈ LongCert.gridNum 4 1 1 → 0 < i → i ≤ 76 → ((2 : ℚ) / 3) * ((i : ℚ) / 96) ≤ profile 4 ((i : ℚ) / 96)) ∧ profile 4 (3 / 4) = (1 : ℚ) / 2 ∧ profile 4 (19 / 24) = (13 : ℚ) / 24 := by
    have hnum : LongCert.A04.num = 11 := rfl
    have hden : LongCert.A04.den = 48 := rfl
    have hdepth : LongCert.A04.depth = 4 := rfl
    have hheight : LongCert.A04.height = 16 := rfl
    have hgrid : LongCert.gridNum 4 11 48 = [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21] := rfl
    have hnonneg_min : ∀ (d : Nat) (z : ℚ), 0 ≤ z → z ≤ 1 →
        0 ≤ profile d z ∧ min z (1 - z) ≤ profile d z := by
      intro d
      induction d with
      | zero =>
          intro z hz0 hz1
          have hx0 : 0 ≤ min z (1 - z) := le_min hz0 (by linarith)
          have hxhalf : min z (1 - z) ≤ (1 : ℚ) / 2 := by
            rcases le_total z ((1 : ℚ) / 2) with hz | hz
            · exact le_trans (min_le_left z (1 - z)) hz
            · have h1z : 1 - z ≤ (1 : ℚ) / 2 := by linarith
              exact le_trans (min_le_right z (1 - z)) h1z
          rw [hprofile0 z]
          constructor
          · exact le_min (by linarith) (by linarith)
          · exact le_min (by linarith) (by linarith)
      | succ d ih =>
          intro z hz0 hz1
          have hx0 : 0 ≤ min z (1 - z) := le_min hz0 (by linarith)
          have hxhalf : min z (1 - z) ≤ (1 : ℚ) / 2 := by
            rcases le_total z ((1 : ℚ) / 2) with hz | hz
            · exact le_trans (min_le_left z (1 - z)) hz
            · have h1z : 1 - z ≤ (1 : ℚ) / 2 := by linarith
              exact le_trans (min_le_right z (1 - z)) h1z
          have h2x0 : 0 ≤ 2 * min z (1 - z) := by linarith
          have h2x1 : 2 * min z (1 - z) ≤ 1 := by linarith
          have hp := ih (2 * min z (1 - z)) h2x0 h2x1
          rw [hprofilestep d z]
          constructor
          · have hq : 0 ≤ profile d (2 * min z (1 - z)) / 2 := by linarith [hp.1]
            linarith
          · have hq : 0 ≤ profile d (2 * min z (1 - z)) / 2 := by linarith [hp.1]
            linarith
    have hsymm : ∀ (d : Nat) (z : ℚ), profile d z = profile d (1 - z) := by
      intro d
      induction d with
      | zero =>
          intro z
          rw [hprofile0 z, hprofile0 (1 - z)]
          have hsub : 1 - (1 - z) = z := by ring
          rw [hsub, min_comm (1 - z) z]
      | succ d ih =>
          intro z
          rw [hprofilestep d z, hprofilestep d (1 - z)]
          have hsub : 1 - (1 - z) = z := by ring
          have hmin : min (1 - z) (1 - (1 - z)) = min z (1 - z) := by
            rw [hsub, min_comm (1 - z) z]
          rw [hmin]
    have hp0_ge : ∀ u : ℚ, 0 ≤ u → u ≤ (2 : ℚ) / 3 → u ≤ profile 0 u := by
      intro u hu0 hu23
      rw [hprofile0 u]
      by_cases hhalf : u ≤ (1 : ℚ) / 2
      · have hmin : min u (1 - u) = u := min_eq_left (by linarith)
        rw [hmin]
        exact le_min (by linarith) (by linarith)
      · have hhalf' : (1 : ℚ) / 2 ≤ u := le_of_not_ge hhalf
        have hmin : min u (1 - u) = 1 - u := min_eq_right (by linarith)
        rw [hmin]
        exact le_min (by linarith) (by linarith)
    have hp2_ge : ∀ w : ℚ, 0 ≤ w → w ≤ (1 : ℚ) / 6 → 3 * w ≤ profile 2 w := by
      intro w hw0 hw16
      have hmin1 : min w (1 - w) = w := min_eq_left (by linarith)
      rw [hprofilestep 1 w, hmin1]
      have hmin2 : min (2 * w) (1 - 2 * w) = 2 * w := min_eq_left (by linarith)
      rw [hprofilestep 0 (2 * w), hmin2]
      have h4w0 : 0 ≤ 4 * w := by linarith
      have h4w23 : 4 * w ≤ (2 : ℚ) / 3 := by linarith
      have h0 := hp0_ge (4 * w) h4w0 h4w23
      have harg : 2 * (2 * w) = 4 * w := by ring
      rw [harg]
      linarith
    have hp3_ge : ∀ y : ℚ, (5 : ℚ) / 12 ≤ y → y ≤ (1 : ℚ) / 2 →
        (3 : ℚ) / 2 - 2 * y ≤ profile 3 y := by
      intro y hy0 hy1
      have hmin : min y (1 - y) = y := min_eq_left (by linarith)
      rw [hprofilestep 2 y, hmin]
      have hw0 : 0 ≤ 1 - 2 * y := by linarith
      have hw16 : 1 - 2 * y ≤ (1 : ℚ) / 6 := by linarith
      have hw := hp2_ge (1 - 2 * y) hw0 hw16
      rw [hsymm 2 (2 * y)]
      linarith
    have hp4_ge : ∀ x : ℚ, (5 : ℚ) / 24 ≤ x → x ≤ (1 : ℚ) / 2 →
        ((2 : ℚ) / 3) * (1 - x) ≤ profile 4 x := by
      intro x hxlo hxhi
      have hmin : min x (1 - x) = x := min_eq_left (by linarith)
      rw [hprofilestep 3 x, hmin]
      by_cases hxq : x ≤ (1 : ℚ) / 4
      · have hy0 : (5 : ℚ) / 12 ≤ 2 * x := by linarith
        have hy1 : 2 * x ≤ (1 : ℚ) / 2 := by linarith
        have h3 := hp3_ge (2 * x) hy0 hy1
        linarith
      · have hxq' : (1 : ℚ) / 4 ≤ x := le_of_not_ge hxq
        have h2x0 : 0 ≤ 2 * x := by linarith
        have h2x1 : 2 * x ≤ 1 := by linarith
        have hlow := (hnonneg_min 3 (2 * x) h2x0 h2x1).2
        have hmin2 : min (2 * x) (1 - 2 * x) = 1 - 2 * x := min_eq_right (by linarith)
        rw [hmin2] at hlow
        linarith
    have hmain : ∀ z : ℚ, 0 < z → z ≤ (19 : ℚ) / 24 →
        ((2 : ℚ) / 3) * z ≤ profile 4 z := by
      intro z hz0 hzup
      by_cases hzsmall : z ≤ (1 : ℚ) / 2
      · have hlow := (hnonneg_min 4 z (le_of_lt hz0) (by linarith)).2
        have hmin : min z (1 - z) = z := min_eq_left (by linarith)
        rw [hmin] at hlow
        linarith
      · have hzbig : (1 : ℚ) / 2 < z := lt_of_not_ge hzsmall
        rw [hsymm 4 z]
        have hxlo : (5 : ℚ) / 24 ≤ 1 - z := by linarith
        have hxhi : 1 - z ≤ (1 : ℚ) / 2 := by linarith
        have h4 := hp4_ge (1 - z) hxlo hxhi
        have harg : 1 - (1 - z) = z := by ring
        rw [harg] at h4
        exact h4
    have hp34 : profile 4 ((3 : ℚ) / 4) = (1 : ℚ) / 2 := by
      norm_num [hprofilestep, hprofile0, min_def]
    have hp19 : profile 4 ((19 : ℚ) / 24) = (13 : ℚ) / 24 := by
      norm_num [hprofilestep, hprofile0, min_def]
    have hratio : ∀ i : Nat, i ∈ LongCert.gridNum 4 1 1 → 0 < i → i ≤ 76 →
        ((2 : ℚ) / 3) * ((i : ℚ) / 96) ≤ profile 4 ((i : ℚ) / 96) := by
      intro i hi hpos hle
      have hiq0 : (0 : ℚ) < (i : ℚ) := by exact_mod_cast hpos
      have hzpos : (0 : ℚ) < (i : ℚ) / 96 := div_pos hiq0 (by norm_num)
      have hiqle : (i : ℚ) ≤ 76 := by exact_mod_cast hle
      have hzle : (i : ℚ) / 96 ≤ (19 : ℚ) / 24 := by linarith
      exact hmain ((i : ℚ) / 96) hzpos hzle
    exact ⟨hnum, ⟨hden, ⟨hdepth, ⟨hheight, ⟨hgrid, ⟨hratio, ⟨hp34, hp19⟩⟩⟩⟩⟩⟩⟩
theorem long_cut_tau_split_weight_identity (w : List (Nat × Nat)) (j : Nat) (hg : LongCert.goodCuts w = true) (hIdx : List.Nodup (w.map (fun p => p.1))) (hj : 1 ≤ j) : Finset.sum (List.toFinset w) (fun p => (p.2 : ℚ) * min (1 : ℚ) (max (0 : ℚ) (2 - (j : ℚ) / (p.1 : ℚ)))) = (LongCert.weightTotal w : ℚ) - Finset.sum (Finset.filter (fun p => p.1 ≤ j - 1) (List.toFinset w)) (fun p => (p.2 : ℚ)) + 2 * (Finset.sum (Finset.filter (fun p => p.1 ≤ j - 1) (List.toFinset w)) (fun p => (p.2 : ℚ)) - Finset.sum (Finset.filter (fun p => p.1 ≤ (j - 1) / 2) (List.toFinset w)) (fun p => (p.2 : ℚ))) - (j : ℚ) * (Finset.sum (Finset.filter (fun p => p.1 ≤ j - 1) (List.toFinset w)) (fun p => (p.2 : ℚ) / (p.1 : ℚ)) - Finset.sum (Finset.filter (fun p => p.1 ≤ (j - 1) / 2) (List.toFinset w)) (fun p => (p.2 : ℚ) / (p.1 : ℚ))) := by
    let S : Finset (Nat × Nat) := List.toFinset w
    have hAll : w.all (fun p : Nat × Nat => 0 < p.1 && p.1 ≤ 512 && 0 < p.2) = true := by
      have h := hg
      unfold LongCert.goodCuts at h
      exact (Bool.and_eq_true_iff.mp h).2
    have hgall : ∀ p ∈ w, 0 < p.1 ∧ p.1 ≤ 512 ∧ 0 < p.2 := by
      intro p hp
      have hpred := List.all_eq_true.mp hAll p hp
      simpa [Bool.and_eq_true, and_assoc] using hpred
    have hwNodup : w.Nodup :=
      List.Nodup.of_map (fun p : Nat × Nat => p.1) hIdx
    have hsumToFinset : ∀ (l : List (Nat × Nat)), l.Nodup → ∀ f : Nat × Nat → ℚ,
        (List.toFinset l).sum f = (l.map f).sum := by
      intro l
      induction l with
      | nil =>
          intro hl f
          simp
      | cons a t ih =>
          intro hl f
          have hnot : a ∉ t := (List.nodup_cons.mp hl).1
          have ht : t.Nodup := (List.nodup_cons.mp hl).2
          have hmem : a ∉ List.toFinset t := by
            rw [List.mem_toFinset]
            exact hnot
          rw [List.toFinset_cons, Finset.sum_insert hmem, ih ht f]
          simp
    have hcastList : ∀ l : List Nat,
        (l.map (fun n : Nat => (n : ℚ))).sum = (l.sum : ℚ) := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
          rw [List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, ih]
    have hmap : w.map (fun p : Nat × Nat => (p.2 : ℚ)) =
        (w.map Prod.snd).map (fun n : Nat => (n : ℚ)) := by
      induction w with
      | nil => rfl
      | cons a t ih =>
          simp [ih]
    have hWeightSum : S.sum (fun p : Nat × Nat => (p.2 : ℚ)) =
        (LongCert.weightTotal w : ℚ) := by
      change (List.toFinset w).sum (fun p : Nat × Nat => (p.2 : ℚ)) = _
      rw [hsumToFinset w hwNodup (fun p : Nat × Nat => (p.2 : ℚ)), hmap,
        hcastList (w.map Prod.snd)]
      rfl
    have hpoint : ∀ p ∈ S,
        (p.2 : ℚ) * min (1 : ℚ) (max (0 : ℚ) (2 - (j : ℚ) / (p.1 : ℚ))) =
        (p.2 : ℚ) - (if p.1 ≤ j - 1 then (p.2 : ℚ) else 0)
          + 2 * ((if p.1 ≤ j - 1 then (p.2 : ℚ) else 0) -
                 (if p.1 ≤ (j - 1) / 2 then (p.2 : ℚ) else 0))
          - (j : ℚ) * ((if p.1 ≤ j - 1 then (p.2 : ℚ) / (p.1 : ℚ) else 0) -
                       (if p.1 ≤ (j - 1) / 2 then (p.2 : ℚ) / (p.1 : ℚ) else 0)) := by
      intro p hp
      have hpw : p ∈ w := List.mem_toFinset.mp hp
      have hellpos : 0 < p.1 := (hgall p hpw).1
      exact Frankl.Literature.section8_pointwise_cut_indicator_identity w j hg hIdx hj p hp hellpos
    have hsumPoint := Finset.sum_congr rfl (fun p hp => hpoint p hp)
    have hAfilt :
        S.sum (fun p : Nat × Nat => if p.1 ≤ j - 1 then (p.2 : ℚ) else 0) =
        (S.filter (fun p : Nat × Nat => p.1 ≤ j - 1)).sum (fun p => (p.2 : ℚ)) := by
      rw [Finset.sum_filter]
    have hBfilt :
        S.sum (fun p : Nat × Nat => if p.1 ≤ (j - 1) / 2 then (p.2 : ℚ) else 0) =
        (S.filter (fun p : Nat × Nat => p.1 ≤ (j - 1) / 2)).sum (fun p => (p.2 : ℚ)) := by
      rw [Finset.sum_filter]
    have hRAfilt :
        S.sum (fun p : Nat × Nat => if p.1 ≤ j - 1 then (p.2 : ℚ) / (p.1 : ℚ) else 0) =
        (S.filter (fun p : Nat × Nat => p.1 ≤ j - 1)).sum (fun p => (p.2 : ℚ) / (p.1 : ℚ)) := by
      rw [Finset.sum_filter]
    have hRBfilt :
        S.sum (fun p : Nat × Nat => if p.1 ≤ (j - 1) / 2 then (p.2 : ℚ) / (p.1 : ℚ) else 0) =
        (S.filter (fun p : Nat × Nat => p.1 ≤ (j - 1) / 2)).sum (fun p => (p.2 : ℚ) / (p.1 : ℚ)) := by
      rw [Finset.sum_filter]
    calc
      S.sum (fun p : Nat × Nat =>
        (p.2 : ℚ) * min (1 : ℚ) (max (0 : ℚ) (2 - (j : ℚ) / (p.1 : ℚ))))
        = S.sum (fun p : Nat × Nat =>
            (p.2 : ℚ) - (if p.1 ≤ j - 1 then (p.2 : ℚ) else 0)
              + 2 * ((if p.1 ≤ j - 1 then (p.2 : ℚ) else 0) -
                     (if p.1 ≤ (j - 1) / 2 then (p.2 : ℚ) else 0))
              - (j : ℚ) * ((if p.1 ≤ j - 1 then (p.2 : ℚ) / (p.1 : ℚ) else 0) -
                           (if p.1 ≤ (j - 1) / 2 then (p.2 : ℚ) / (p.1 : ℚ) else 0))) := hsumPoint
      _ = S.sum (fun p : Nat × Nat => (p.2 : ℚ))
            - S.sum (fun p : Nat × Nat => if p.1 ≤ j - 1 then (p.2 : ℚ) else 0)
            + 2 * (S.sum (fun p : Nat × Nat => if p.1 ≤ j - 1 then (p.2 : ℚ) else 0)
                - S.sum (fun p : Nat × Nat => if p.1 ≤ (j - 1) / 2 then (p.2 : ℚ) else 0))
            - (j : ℚ) * (S.sum (fun p : Nat × Nat => if p.1 ≤ j - 1 then (p.2 : ℚ) / (p.1 : ℚ) else 0)
                - S.sum (fun p : Nat × Nat => if p.1 ≤ (j - 1) / 2 then (p.2 : ℚ) / (p.1 : ℚ) else 0)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (LongCert.weightTotal w : ℚ)
            - (S.filter (fun p : Nat × Nat => p.1 ≤ j - 1)).sum (fun p => (p.2 : ℚ))
            + 2 * ((S.filter (fun p : Nat × Nat => p.1 ≤ j - 1)).sum (fun p => (p.2 : ℚ))
                - (S.filter (fun p : Nat × Nat => p.1 ≤ (j - 1) / 2)).sum (fun p => (p.2 : ℚ)))
            - (j : ℚ) * ((S.filter (fun p : Nat × Nat => p.1 ≤ j - 1)).sum (fun p => (p.2 : ℚ) / (p.1 : ℚ))
                - (S.filter (fun p : Nat × Nat => p.1 ≤ (j - 1) / 2)).sum (fun p => (p.2 : ℚ) / (p.1 : ℚ))) := by
          rw [hWeightSum, hAfilt, hBfilt, hRAfilt, hRBfilt]
theorem long_table_d_stage_two_block_tightening (Y U : ℕ → ℝ) (c h : ℝ)
    (hPair : (c = 15 / 17 ∧ h = 5 / 16) ∨ (c = 10 / 11 ∧ h = 1 / 3))
    (hRange : ∀ q < 9, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
    (hMono : ∀ q < 8, Y q ≤ Y (q + 1))
    (hCuts : ∀ p < 9, (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 9,
        (((if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
          if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3) * Y q -
          (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ))))
    (hLift : ∀ q < 8, ∀ l h₁ a b : ℝ,
      (q = 0 ∧ l ≤ 0 ∧ Y 0 ≤ h₁) ∨ (0 < q ∧ l ≤ Y (q - 1) ∧ Y (q + 1) ≤ h₁) →
      (∀ v e : ℝ, 0 ≤ v → v ≤ 1 / 3 → l ≤ v → v ≤ h₁ → 0 ≤ e →
        (∀ k : ℕ, (2 : ℝ) ^ k * v ≤ 1 →
          min ((k : ℝ) * v) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v) ≤ e) → a * v + b ≤ e) →
      a * Y q + b ≤ U q) :
      1000 * Y 0 ≤ 4 ∧ 1000 * Y 2 ≤ 39 ∧ 1000 * Y 3 ≤ 87 ∧ 1000 * Y 4 ≤ 159 ∧
      1000 * Y 5 ≤ 235 ∧ 1000 * Y 6 ≤ 313 ∧ 3 ≤ 1000 * Y 2 ∧
      17 ≤ 1000 * Y 3 ∧ 46 ≤ 1000 * Y 4 := by
    obtain ⟨u0, u1, u2, u3, u4, u5⟩ :=
      long_table_d_second_affine_defect_improvement Y U c h hPair hRange hMono hCuts hLift
    let V (q : ℕ) : ℝ :=
      if q = 0 then (560 / 100) * Y q else if q = 1 then (245 / 100) * Y q else
      if q = 2 then (133 / 100) * Y q else if q = 3 then (81 / 100) * Y q + 71 / 10000 else
      if q = 4 then (-23 / 100) * Y q + 557 / 10000 else (-46 / 100) * Y q + 1140 / 10000
    have hV (q : ℕ) (hq : q < 6) : V q ≤ U q := by
      have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [V] using u0
      · simpa [V] using u1
      · simpa [V] using u2
      · simpa [V] using u3
      · simpa [V] using u4
      · simpa [V] using u5
    have hLast := (hRange 8 (by norm_num)).2.1
    have order0 : Y 0 ≤ Y 1 := hMono 0 (by norm_num)
    have order1 : Y 1 ≤ Y 2 := hMono 1 (by norm_num)
    have order2 : Y 2 ≤ Y 3 := hMono 2 (by norm_num)
    have order6 : Y 6 ≤ Y 7 := hMono 6 (by norm_num)
    have order7 : Y 7 ≤ Y 8 := hMono 7 (by norm_num)
    have hExpanded := long_table_d_integer_cut_expansion Y U V c h hPair hRange hCuts hV
    clear hPair hRange hMono hCuts hLift hV u0 u1 u2 u3 u4 u5
    rcases hExpanded with ⟨_, rfl, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8⟩ |
      ⟨_, rfl, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8⟩
    · norm_num [V] at cut0 cut1 cut2 cut3 cut4 cut5
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith only [cut0, cut3, cut4, cut5, cut6, order0, order1, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, order6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, order6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, order6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, order6, order7, hLast]
      · linarith only [order6, order7, hLast]
      · linarith only [cut0, cut3, cut4, cut5, cut6, cut7, order0, order1, hLast]
      · linarith only [cut0, cut1, cut4, cut5, cut6, cut7, cut8, order2, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut5, cut6, cut7, cut8, hLast]
    · norm_num [V] at cut0 cut1 cut2 cut3 cut4 cut5
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith only [cut0, cut3, cut4, cut5, cut6, cut7, order0, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut3, cut4, cut5, cut6, cut7, cut8, order1, hLast]
      · linarith only [cut0, cut1, cut2, cut4, cut5, cut6, cut7, cut8, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut5, cut6, cut7, cut8, hLast]
theorem long_integer_knot_aggregate_cut_interpolation (T p n : ℕ) (hT : 512 ≤ T) (hp : p < n) (P : ℕ → ℕ)
        (hFirst : P 0 = 1) (hLast : P n = 512) (hMono : StrictMonoOn P (Set.Icc 0 n))
        (x A u : ℕ → ℝ) (hx : ∀ r < T, 0 ≤ x r) (hu : ∀ j : ℕ, 1 ≤ j → j ≤ T → 0 ≤ u j)
        (hTail : ∀ j : ℕ, 512 ≤ j → j ≤ T → A j ≤ A 512)
        (hChord : ∀ q < n, ∀ j ∈ Finset.Ico (P q) (P (q + 1)),
          (fun t : ℝ => (j : ℝ) * A j ≤ (1 - t) * (P q : ℝ) * A (P q) + t * (P (q + 1) : ℝ) * A (P (q + 1)))
            (((j : ℝ) - (P q : ℝ)) / ((P (q + 1) : ℝ) - (P q : ℝ)))) :
        (fun (z H : ℕ → ℝ) =>
          (fun w : ℕ → ℕ → ℝ =>
            (fun Y U : ℕ → ℝ =>
              (∑ r ∈ Finset.range T,
                (A (r + 1) * x r - (if P p ≤ r + 1 then
                  1 / ((((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1))) else 0) * u (r + 1))) ≤
              A 512 * z T + ∑ q ∈ Finset.range n,
                ((A (P q) - A (P (q + 1))) * Y q - (if p ≤ q then (1 : ℝ) else 0) * H q * U q))
              (fun q => ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * z j)
              (fun q => ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * u j))
            (fun q j => (1 / ((j : ℝ) * ((j : ℝ) + 1))) / H q))
          (fun j => ∑ r ∈ Finset.range j, x r)
          (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)) := by
      classical
      let z (j : ℕ) := ∑ r ∈ Finset.range j, x r
      let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
      let w (q j : ℕ) : ℝ := (1 / ((j : ℝ) * ((j : ℝ) + 1))) / H q
      let block (q : ℕ) := Finset.Ico (P q) (P (q + 1))
      let Y (q : ℕ) := ∑ j ∈ block q, w q j * z j
      let U (q : ℕ) := ∑ j ∈ block q, w q j * u j
      let delta (q : ℕ) : ℝ := if p ≤ q then 1 else 0
      let term (q : ℕ) := (A (P q) - A (P (q + 1))) * Y q - delta q * H q * U q
      let score (r : ℕ) := A (r + 1) * x r - (if P p ≤ r + 1 then
        1 / ((((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1))) else 0) * u (r + 1)
      change (∑ r ∈ Finset.range T, score r) ≤ A 512 * z T + ∑ q ∈ Finset.range n, term q
      have hStrict {a b : ℕ} (hab : a < b) (hb : b ≤ n) : P a < P b :=
        hMono ⟨Nat.zero_le _, hab.le.trans hb⟩ ⟨Nat.zero_le _, hb⟩ hab
      have hOrder {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : P a ≤ P b := by
        rcases lt_or_eq_of_le hab with h | rfl
        · exact (hStrict h hb).le
        · exact le_rfl
      have hPositive (q : ℕ) (hq : q ≤ n) : 1 ≤ P q := by
        rw [← hFirst]
        exact hOrder (Nat.zero_le q) hq
      have split_sum (f : ℕ → ℝ) (m n : ℕ) (hmn : m ≤ n) :
          (∑ r ∈ Finset.range n, f r) = (∑ r ∈ Finset.range m, f r) +
            ∑ j ∈ Finset.Ico (m + 1) (n + 1), f (j - 1) := by
        induction n with
        | zero =>
          have hm : m = 0 := by omega
          rw [hm]
          simp
        | succ n ih =>
          change m ≤ n + 1 at hmn
          change (∑ r ∈ Finset.range (n + 1), f r) = (∑ r ∈ Finset.range m, f r) +
            ∑ j ∈ Finset.Ico (m + 1) (n + 1 + 1), f (j - 1)
          by_cases h : m ≤ n
          · have hSplit : Finset.Ico (m + 1) (n + 1 + 1) = insert (n + 1) (Finset.Ico (m + 1) (n + 1)) := by
              ext j
              simp only [Finset.mem_Ico, Finset.mem_insert]
              omega
            have hOut : n + 1 ∉ Finset.Ico (m + 1) (n + 1) := by simp [Finset.mem_Ico]
            rw [Finset.sum_range_succ, ih h, hSplit, Finset.sum_insert hOut]
            simp only [Nat.add_sub_cancel]
            ring
          · have hm : m = n + 1 := by omega
            rw [hm]
            simp
      have hIndicator (q j : ℕ) (hq : q < n) (hj : j ∈ block q) :
          (if P p ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0) =
            delta q * (1 / ((j : ℝ) * ((j : ℝ) + 1))) := by
        have hj' := Finset.mem_Ico.mp hj
        by_cases h : p ≤ q
        · have hpj := (hOrder h hq.le).trans hj'.1
          simp only [delta, ite_eq_left h, ite_eq_left hpj, one_mul]
        · have hUpper : P (q + 1) ≤ P p := hOrder (by omega) hp.le
          have hpj : ¬P p ≤ j := not_le_of_gt (hj'.2.trans_le hUpper)
          simp only [delta, ite_eq_right h, ite_eq_right hpj, zero_mul]
      have hBlock (q : ℕ) (hq : q < n) :
          (∑ j ∈ block q, score (j - 1)) ≤
            A (P (q + 1)) * z (P (q + 1) - 1) - A (P q) * z (P q - 1) + term q := by
        have hL : 1 ≤ P q := hPositive q hq.le
        have hStep : P q < P (q + 1) := hStrict (Nat.lt_succ_self q) (by omega)
        have hEnd : P (q + 1) ≤ T := by
          have h := hOrder (by omega : q + 1 ≤ n) (le_refl n)
          rw [hLast] at h
          exact h.trans hT
        have hMass (j : ℕ) (hj : j ∈ block q) : 0 ≤ x (j - 1) := by
          have hjT := (Finset.mem_Ico.mp hj).2.trans_le hEnd
          exact hx (j - 1) (by omega)
        have hRewrite : (∑ j ∈ block q, score (j - 1)) =
            ∑ j ∈ block q, (A j * x (j - 1) - delta q * (1 / ((j : ℝ) * ((j : ℝ) + 1))) * u j) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj0 := hL.trans (Finset.mem_Ico.mp hj).1
          have hjSucc : j - 1 + 1 = j := by omega
          dsimp only [score]
          rw [hjSucc, hIndicator q j hq hj]
        rw [hRewrite]
        have hSingle := (long_integer_block_reciprocal_chord_summation (P q) (P (q + 1)) hL hStep x A u).2.2.2.1
          hMass (hChord q hq) (delta q)
        change (∑ j ∈ block q, (A j * x (j - 1) - delta q * (1 / ((j : ℝ) * ((j : ℝ) + 1))) * u j)) ≤
          A (P (q + 1)) * z (P (q + 1) - 1) - A (P q) * z (P q - 1) +
            (A (P q) - A (P (q + 1))) * Y q - delta q * H q * U q at hSingle
        exact hSingle.trans_eq (by dsimp only [term]; ring)
      have hPrefix (b : ℕ) (hb : b ≤ n) :
          (∑ r ∈ Finset.range (P b - 1), score r) ≤
            A (P b) * z (P b - 1) + ∑ q ∈ Finset.range b, term q := by
        induction b with
        | zero => simp [hFirst, z]
        | succ b ih =>
          change b + 1 ≤ n at hb
          change (∑ r ∈ Finset.range (P (b + 1) - 1), score r) ≤
            A (P (b + 1)) * z (P (b + 1) - 1) + ∑ q ∈ Finset.range (b + 1), term q
          have hSize : P b - 1 ≤ P (b + 1) - 1 := Nat.sub_le_sub_right (hOrder (by omega) hb) 1
          have hs := split_sum score (P b - 1) (P (b + 1) - 1) hSize
          have hb0 : P b - 1 + 1 = P b := by have h := hPositive b (by omega); omega
          have hb1 : P (b + 1) - 1 + 1 = P (b + 1) := by have h := hPositive (b + 1) hb; omega
          rw [hb0, hb1] at hs
          rw [hs, Finset.sum_range_succ]
          have hPrev := ih (by omega)
          have hNext := hBlock b (by omega)
          change (∑ r ∈ Finset.range (P b - 1), score r) + (∑ j ∈ block b, score (j - 1)) ≤ _
          linarith only [hPrev, hNext]
      have hHead : (∑ r ∈ Finset.range 511, score r) ≤ A 512 * z 511 + ∑ q ∈ Finset.range n, term q := by
        simpa only [hLast] using hPrefix n le_rfl
      have hTailTerm (j : ℕ) (hj : j ∈ Finset.Ico 512 (T + 1)) : score (j - 1) ≤ A 512 * x (j - 1) := by
        obtain ⟨hl, hh⟩ := Finset.mem_Ico.mp hj
        have hju : j ≤ T := by omega
        have hjx : j - 1 < T := by omega
        have hjSucc : j - 1 + 1 = j := by omega
        have hCoeff := mul_le_mul_of_nonneg_right (hTail j hl hju) (hx (j - 1) hjx)
        have hWeight : 0 ≤ (if P p ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0) := by
          split <;> positivity
        have hNonneg := mul_nonneg hWeight (hu j (by omega) hju)
        dsimp only [score]
        rw [hjSucc]
        linarith only [hCoeff, hNonneg]
      have hTailMass : (∑ j ∈ Finset.Ico 512 (T + 1), x (j - 1)) = z T - z 511 := by
        have h := split_sum x 511 T (by omega)
        change z T = z 511 + ∑ j ∈ Finset.Ico 512 (T + 1), x (j - 1) at h
        linarith only [h]
      have hTailSum : (∑ j ∈ Finset.Ico 512 (T + 1), score (j - 1)) ≤ A 512 * (z T - z 511) := by
        calc
          _ ≤ ∑ j ∈ Finset.Ico 512 (T + 1), A 512 * x (j - 1) := Finset.sum_le_sum hTailTerm
          _ = _ := by rw [← Finset.mul_sum, hTailMass]
      calc
        _ = (∑ r ∈ Finset.range 511, score r) + ∑ j ∈ Finset.Ico 512 (T + 1), score (j - 1) :=
          split_sum score 511 T (by omega)
        _ ≤ (A 512 * z 511 + ∑ q ∈ Finset.range n, term q) + A 512 * (z T - z 511) :=
          add_le_add hHead hTailSum
        _ = _ := by ring
theorem long_analytic_integer_row_combination_cancellation_and_range_evaluation :
        (fun Eval : List ℝ → List ℤ → ℝ =>
          (fun Valid : List ℝ → List ℤ → Prop =>
            (∀ (X : List ℝ) (a b : List ℤ) (r s : ℕ), a.length = X.length → b.length = X.length →
              (fun C : List ℤ =>
                C.length = X.length ∧ Eval X C = (r : ℝ) * Eval X a + (s : ℝ) * Eval X b)
                (List.zipWith (fun i j => (r : ℤ) * i + (s : ℤ) * j) a b)) ∧
            (∀ (X : List ℝ) (a b : List ℤ) (r s : ℕ), Valid X a → Valid X b →
              (fun C : List ℤ =>
                Valid X C ∧
                  ((0 < r ∧ 0 < Eval X a) ∨ (0 < s ∧ 0 < Eval X b) → 0 < Eval X C))
                (List.zipWith (fun i j => (r : ℤ) * i + (s : ℤ) * j) a b)) ∧
            (∀ (X : List ℝ) (c C : List ℤ) (d : ℕ), 0 < d →
              c.map (fun k => (d : ℤ) * k) = C → Valid X C →
              Valid X c ∧ (0 < Eval X C → 0 < Eval X c)) ∧
            (∀ X : List ℝ, Valid X (List.replicate X.length (0 : ℤ))) ∧
            (∀ (n : ℕ) (c : ℕ → ℤ) (x : ℕ → ℝ),
              (∑ i ∈ Finset.range n, (c i : ℝ) * x i) =
                Eval ((List.range n).map x) ((List.range n).map c)) ∧
            (∀ (X Y : List ℝ) (a b : List ℤ), a.length = X.length →
              Eval (X ++ Y) (a ++ b) = Eval X a + Eval Y b))
            (fun X c => c.length = X.length ∧ 0 ≤ Eval X c))
          (fun X c => (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x) c X).sum) := by
    let Eval (X : List ℝ) (c : List ℤ) : ℝ := (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x) c X).sum
    let Valid (X : List ℝ) (c : List ℤ) : Prop := c.length = X.length ∧ 0 ≤ Eval X c
    let mix (r s : ℕ) (a b : List ℤ) := List.zipWith (fun i j => (r : ℤ) * i + (s : ℤ) * j) a b
    have combine (X : List ℝ) (a b : List ℤ) (r s : ℕ) (ha : a.length = X.length)
        (hb : b.length = X.length) :
        (mix r s a b).length = X.length ∧
          Eval X (mix r s a b) = (r : ℝ) * Eval X a + (s : ℝ) * Eval X b := by
      induction X generalizing a b with
      | nil =>
        cases a with
        | nil =>
          cases b with
          | nil => simp [mix, Eval]
          | cons j b => simp at hb
        | cons i a => simp at ha
      | cons x X ih =>
        cases a with
        | nil => simp at ha
        | cons i a =>
          cases b with
          | nil => simp at hb
          | cons j b =>
            have ha' : a.length = X.length := by simpa using ha
            have hb' : b.length = X.length := by simpa using hb
            obtain ⟨hl, he⟩ := ih a b ha' hb'
            constructor
            · change (mix r s a b).length + 1 = X.length + 1
              rw [hl]
            · change (((r : ℤ) * i + (s : ℤ) * j : ℤ) : ℝ) * x + Eval X (mix r s a b) =
                (r : ℝ) * ((i : ℝ) * x + Eval X a) + (s : ℝ) * ((j : ℝ) * x + Eval X b)
              rw [he]
              push_cast
              ring
    have validMix (X : List ℝ) (a b : List ℤ) (r s : ℕ)
        (ha : Valid X a) (hb : Valid X b) :
        Valid X (mix r s a b) ∧
          ((0 < r ∧ 0 < Eval X a) ∨ (0 < s ∧ 0 < Eval X b) → 0 < Eval X (mix r s a b)) := by
      obtain ⟨hl, he⟩ := combine X a b r s ha.1 hb.1
      have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
      have hs : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
      have hRa := mul_nonneg hr ha.2
      have hSb := mul_nonneg hs hb.2
      refine ⟨⟨hl, he ▸ add_nonneg hRa hSb⟩, ?_⟩
      rw [he]
      rintro (⟨hr', ha'⟩ | ⟨hs', hb'⟩)
      · exact add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr hr') ha') hSb
      · exact add_pos_of_nonneg_of_pos hRa (mul_pos (Nat.cast_pos.mpr hs') hb')
    have scaleEval (X : List ℝ) (c : List ℤ) (d : ℕ) :
        Eval X (c.map (fun k => (d : ℤ) * k)) = (d : ℝ) * Eval X c := by
      induction c generalizing X with
      | nil => simp [Eval]
      | cons i c ih =>
        cases X with
        | nil => simp [Eval]
        | cons x X =>
          change (((d : ℤ) * i : ℤ) : ℝ) * x + Eval X (c.map (fun k => (d : ℤ) * k)) =
            (d : ℝ) * ((i : ℝ) * x + Eval X c)
          rw [ih X]
          push_cast
          ring
    have cancel (X : List ℝ) (c C : List ℤ) (d : ℕ) (hd : 0 < d)
        (hmap : c.map (fun k => (d : ℤ) * k) = C) (hV : Valid X C) :
        Valid X c ∧ (0 < Eval X C → 0 < Eval X c) := by
      have hLen : c.length = X.length := by simpa only [← hmap, List.length_map] using hV.1
      have hEval : Eval X C = (d : ℝ) * Eval X c := hmap ▸ scaleEval X c d
      have hdR : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
      refine ⟨⟨hLen, ?_⟩, ?_⟩
      · have hNonneg : 0 ≤ Eval X C := hV.2
        rw [hEval] at hNonneg
        by_contra hn
        exact (not_lt_of_ge hNonneg) (mul_neg_of_pos_of_neg hdR (lt_of_not_ge hn))
      · intro hPos
        rw [hEval] at hPos
        by_contra hn
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hdR.le (le_of_not_gt hn))) hPos
    have zeroEval (X : List ℝ) : Eval X (List.replicate X.length (0 : ℤ)) = 0 := by
      induction X with
      | nil => rfl
      | cons x X ih =>
        change ((0 : ℤ) : ℝ) * x + Eval X (List.replicate X.length (0 : ℤ)) = 0
        simp only [Int.cast_zero, zero_mul, zero_add, ih]
    have appendEval (X Y : List ℝ) (a b : List ℤ) (ha : a.length = X.length) :
        Eval (X ++ Y) (a ++ b) = Eval X a + Eval Y b := by
      induction X generalizing a with
      | nil =>
        cases a with
        | nil => simp [Eval]
        | cons i a => simp at ha
      | cons x X ih =>
        cases a with
        | nil => simp at ha
        | cons i a =>
          have ha' : a.length = X.length := by simpa using ha
          change (i : ℝ) * x + Eval (X ++ Y) (a ++ b) = ((i : ℝ) * x + Eval X a) + Eval Y b
          rw [ih a ha', add_assoc]
    have bridge (n : ℕ) (c : ℕ → ℤ) (x : ℕ → ℝ) :
        (∑ i ∈ Finset.range n, (c i : ℝ) * x i) = Eval ((List.range n).map x) ((List.range n).map c) := by
      induction n with
      | zero => simp [Eval]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, List.range_succ]
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [appendEval ((List.range n).map x) [x n] ((List.range n).map c) [c n] (by simp)]
        simp [Eval]
    have zeroValid (X : List ℝ) : Valid X (List.replicate X.length (0 : ℤ)) :=
      ⟨by simp, (zeroEval X).ge⟩
    exact ⟨combine, validMix, cancel, zeroValid, bridge, appendEval⟩
theorem longcert_a08_grid_slack_and_ratio_exact (profile : ℕ → ℚ → ℚ) (hprofile0 : ∀ z : ℚ, profile 0 z = min (2 * min z (1 - z)) (1 - min z (1 - z))) (hprofilestep : ∀ (d : ℕ) (z : ℚ), profile (d + 1) z = min z (1 - z) + profile d (2 * min z (1 - z)) / 2) : LongCert.A07.num = 97 ∧ LongCert.A07.den = 384 ∧ LongCert.A08.num = 49 ∧ LongCert.A08.den = 192 ∧ LongCert.A08.depth = 5 ∧ LongCert.A08.height = 24 ∧ LongCert.gridNum 5 49 192 = [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48] ∧ LongCert.gridNum 5 49 192 ++ [49] = [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 34, 36, 38, 39, 40, 42, 44, 45, 46, 48, 49] ∧ (∀ i ∈ (LongCert.gridNum 5 287 384).toFinset, 0 < i → ((197 : ℚ) / 287) * ((i : ℚ) / 192) ≤ profile 5 ((i : ℚ) / 192)) ∧ ((197 : ℚ) / 287) * ((287 : ℚ) / 384) ≤ profile 5 ((287 : ℚ) / 384) ∧ profile 5 ((287 : ℚ) / 384) = (197 : ℚ) / 384 ∧ (∀ i ∈ (LongCert.gridNum 5 49 192).toFinset, 0 ≤ profile 5 ((i : ℚ) / 192) - 2 * ((i : ℚ) / 192)) ∧ 0 ≤ profile 5 ((49 : ℚ) / 192) - 2 * ((49 : ℚ) / 192) := by
    have hnonneg : ∀ (q : ℕ) (z : ℚ), 0 ≤ z → z ≤ 1 → 0 ≤ profile q z := by
      intro q
      induction q with
      | zero =>
          intro z hz0 hz1
          rw [hprofile0]
          have hx0 : 0 ≤ min z (1 - z) := le_min hz0 (by linarith)
          have hxle : min z (1 - z) ≤ 1 / 2 := by
            have h1 : min z (1 - z) ≤ z := min_le_left z (1 - z)
            have h2 : min z (1 - z) ≤ 1 - z := min_le_right z (1 - z)
            linarith
          exact le_min (by linarith) (by linarith)
      | succ d ih =>
          intro z hz0 hz1
          rw [hprofilestep]
          have hx0 : 0 ≤ min z (1 - z) := le_min hz0 (by linarith)
          have hxle : min z (1 - z) ≤ 1 / 2 := by
            have h1 : min z (1 - z) ≤ z := min_le_left z (1 - z)
            have h2 : min z (1 - z) ≤ 1 - z := min_le_right z (1 - z)
            linarith
          have harg0 : 0 ≤ 2 * min z (1 - z) := by linarith
          have harg1 : 2 * min z (1 - z) ≤ 1 := by linarith
          have hp := ih (2 * min z (1 - z)) harg0 harg1
          linarith
    have hsymm : ∀ (q : ℕ) (z : ℚ), profile q z = profile q (1 - z) := by
      intro q
      induction q with
      | zero =>
          intro z
          rw [hprofile0, hprofile0]
          have hmin : min (1 - z) (1 - (1 - z)) = min z (1 - z) := by
            rw [show 1 - (1 - z) = z by ring, min_comm]
          rw [hmin]
      | succ d ih =>
          intro z
          rw [hprofilestep, hprofilestep]
          have hmin : min (1 - z) (1 - (1 - z)) = min z (1 - z) := by
            rw [show 1 - (1 - z) = z by ring, min_comm]
          rw [hmin]
    have hself : ∀ (q : ℕ) (z : ℚ), 0 ≤ z → z ≤ 1 / 2 → z ≤ profile q z := by
      intro q
      induction q with
      | zero =>
          intro z hz0 hzle
          rw [hprofile0]
          have hmin : min z (1 - z) = z := min_eq_left (by linarith)
          rw [hmin]
          exact le_min (by linarith) (by linarith)
      | succ d ih =>
          intro z hz0 hzle
          rw [hprofilestep]
          have hmin : min z (1 - z) = z := min_eq_left (by linarith)
          rw [hmin]
          have harg0 : 0 ≤ 2 * z := by linarith
          have harg1 : 2 * z ≤ 1 := by linarith
          have hp := hnonneg d (2 * z) harg0 harg1
          linarith
    have htwo : ∀ (d : ℕ) (z : ℚ), 0 ≤ z → z ≤ 1 / 4 → 2 * z ≤ profile (d + 1) z := by
      intro d z hz0 hzle
      rw [hprofilestep]
      have hmin : min z (1 - z) = z := min_eq_left (by linarith)
      rw [hmin]
      have hs := hself d (2 * z) (by linarith) (by linarith)
      linarith
    have hhalf : ∀ (d : ℕ) (z : ℚ), 0 ≤ z → 1 / 4 ≤ z → z ≤ 1 / 2 → (1 : ℚ) / 2 ≤ profile (d + 1) z := by
      intro d z hz0 hz1 hz2
      rw [hprofilestep]
      have hmin : min z (1 - z) = z := min_eq_left (by linarith)
      rw [hmin]
      have hsym := hsymm d (2 * z)
      have harg0 : 0 ≤ 1 - 2 * z := by linarith
      have harg1 : 1 - 2 * z ≤ 1 / 2 := by linarith
      have hs := hself d (1 - 2 * z) harg0 harg1
      rw [hsym]
      linarith
    have h3lin : ∀ t : ℚ, 0 ≤ t → t ≤ 1 / 24 → profile 3 t = 5 * t := by
      intro t ht0 ht1
      have hmin1 : min t (1 - t) = t := min_eq_left (by linarith)
      have hmin2 : min (2 * t) (1 - 2 * t) = 2 * t := min_eq_left (by linarith)
      have hmin4 : min (4 * t) (1 - 4 * t) = 4 * t := min_eq_left (by linarith)
      have hmin8 : min (8 * t) (1 - 8 * t) = 8 * t := min_eq_left (by linarith)
      have hp0 : profile 0 (8 * t) = 16 * t := by
        rw [hprofile0, hmin8]
        rw [min_eq_left (by linarith)]
        ring
      have hp1 : profile 1 (4 * t) = 12 * t := by
        change profile (0 + 1) (4 * t) = 12 * t
        rw [hprofilestep, hmin4]
        rw [show 2 * (4 * t) = 8 * t by ring, hp0]
        ring
      have hp2 : profile 2 (2 * t) = 8 * t := by
        change profile (1 + 1) (2 * t) = 8 * t
        rw [hprofilestep, hmin2]
        rw [show 2 * (2 * t) = 4 * t by ring, hp1]
        ring
      have hp3 : profile 3 t = 5 * t := by
        change profile (2 + 1) t = 5 * t
        rw [hprofilestep, hmin1, hp2]
        ring
      exact hp3
    have hsharp_eq : ∀ u : ℚ, 1 / 4 ≤ u → u ≤ 25 / 96 → profile 5 u = 5 * u - 3 / 4 := by
      intro u hu1 hu2
      have hminu : min u (1 - u) = u := min_eq_left (by linarith)
      have hminv : min (1 - 2 * u) (1 - (1 - 2 * u)) = 1 - 2 * u := min_eq_left (by linarith)
      have hp5 : profile 5 u = u + profile 4 (2 * u) / 2 := by
        change profile (4 + 1) u = u + profile 4 (2 * u) / 2
        rw [hprofilestep, hminu]
      have hsym4 : profile 4 (2 * u) = profile 4 (1 - 2 * u) := hsymm 4 (2 * u)
      have hp4 : profile 4 (1 - 2 * u) = (1 - 2 * u) + profile 3 (2 * (1 - 2 * u)) / 2 := by
        change profile (3 + 1) (1 - 2 * u) = (1 - 2 * u) + profile 3 (2 * (1 - 2 * u)) / 2
        rw [hprofilestep, hminv]
      have hsym3 : profile 3 (2 * (1 - 2 * u)) = profile 3 (4 * u - 1) := by
        have hs := hsymm 3 (2 * (1 - 2 * u))
        rw [show 1 - 2 * (1 - 2 * u) = 4 * u - 1 by ring] at hs
        exact hs
      have ht0 : 0 ≤ 4 * u - 1 := by linarith
      have ht1 : 4 * u - 1 ≤ 1 / 24 := by linarith
      have h3 := h3lin (4 * u - 1) ht0 ht1
      rw [hp5, hsym4, hp4, hsym3, h3]
      ring
    have hmid2 : ∀ u : ℚ, 1 / 4 ≤ u → u ≤ 5 / 16 → 2 * u ≤ profile 5 u := by
      intro u hu1 hu2
      have hminu : min u (1 - u) = u := min_eq_left (by linarith)
      have hminv : min (1 - 2 * u) (1 - (1 - 2 * u)) = 1 - 2 * u := min_eq_left (by linarith)
      have hp5 : profile 5 u = u + profile 4 (2 * u) / 2 := by
        change profile (4 + 1) u = u + profile 4 (2 * u) / 2
        rw [hprofilestep, hminu]
      have hsym4 : profile 4 (2 * u) = profile 4 (1 - 2 * u) := hsymm 4 (2 * u)
      have hp4 : profile 4 (1 - 2 * u) = (1 - 2 * u) + profile 3 (2 * (1 - 2 * u)) / 2 := by
        change profile (3 + 1) (1 - 2 * u) = (1 - 2 * u) + profile 3 (2 * (1 - 2 * u)) / 2
        rw [hprofilestep, hminv]
      have hsym3 : profile 3 (2 * (1 - 2 * u)) = profile 3 (4 * u - 1) := by
        have hs := hsymm 3 (2 * (1 - 2 * u))
        rw [show 1 - 2 * (1 - 2 * u) = 4 * u - 1 by ring] at hs
        exact hs
      have ht0 : 0 ≤ 4 * u - 1 := by linarith
      have ht1 : 4 * u - 1 ≤ 1 / 4 := by linarith
      have h3 := htwo 2 (4 * u - 1) ht0 ht1
      rw [hp5, hsym4, hp4, hsym3]
      linarith
    have hratio_all : ∀ z : ℚ, 0 ≤ z → z ≤ 143 / 192 → (197 / 287 : ℚ) * z ≤ profile 5 z := by
      intro z hz0 hzmax
      by_cases hzhalf : z ≤ 1 / 2
      · by_cases hzquarter : z ≤ 1 / 4
        · have h2 := htwo 4 z hz0 hzquarter
          linarith
        · have hzq : 1 / 4 ≤ z := by linarith
          have hh := hhalf 4 z hz0 hzq hzhalf
          linarith
      · have hzgt : 1 / 2 < z := by linarith
        have hulow : 49 / 192 ≤ 1 - z := by linarith
        have huhigh : 1 - z < 1 / 2 := by linarith
        have hsymz : profile 5 z = profile 5 (1 - z) := hsymm 5 z
        by_cases husmall : 1 - z ≤ 25 / 96
        · have hsh := hsharp_eq (1 - z) (by linarith) husmall
          rw [hsymz, hsh]
          linarith
        · have huge : 25 / 96 ≤ 1 - z := by linarith
          by_cases humid : 1 - z ≤ 5 / 16
          · have h2 := hmid2 (1 - z) (by linarith) humid
            rw [hsymz]
            linarith
          · have huge2 : 5 / 16 ≤ 1 - z := by linarith
            have hh := hhalf 4 (1 - z) (by linarith) (by linarith) (by linarith)
            rw [hsymz]
            linarith
    have hend_prof : profile 5 (287 / 384) = 197 / 384 := by
      have harg : (1 : ℚ) - 287 / 384 = 97 / 384 := by norm_num
      rw [hsymm 5 (287 / 384), harg]
      rw [hsharp_eq (97 / 384) (by norm_num) (by norm_num)]
      norm_num
    have hend_slack_prof : profile 5 (49 / 192) = 101 / 192 := by
      rw [hsharp_eq (49 / 192) (by norm_num) (by norm_num)]
      norm_num
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · intro i hi hpos
      have hi143 : i ≤ 143 := by
        have hmem : i ∈ LongCert.gridNum 5 287 384 := List.mem_toFinset.mp hi
        unfold LongCert.gridNum at hmem
        have hcond := (List.mem_filter.mp hmem).2
        simp only [Bool.and_eq_true, and_assoc] at hcond
        rcases hcond with ⟨hmod1, hmod5, hltBool⟩
        have hlt : i * 384 < 287 * (6 * 2 ^ 5) := by simpa using hltBool
        norm_num at hlt
        omega
      have hz0 : (0 : ℚ) ≤ (i : ℚ) / 192 := by
        have hiq0 : (0 : ℚ) ≤ (i : ℚ) := by exact_mod_cast Nat.zero_le i
        linarith
      have hiq : (i : ℚ) ≤ 143 := by exact_mod_cast hi143
      have hzle : (i : ℚ) / 192 ≤ 143 / 192 := by linarith
      exact hratio_all ((i : ℚ) / 192) hz0 hzle
    constructor
    · rw [hend_prof]
      norm_num
    constructor
    · exact hend_prof
    constructor
    · intro i hi
      have hi48 : i ≤ 48 := by
        have hmem : i ∈ LongCert.gridNum 5 49 192 := List.mem_toFinset.mp hi
        unfold LongCert.gridNum at hmem
        have hcond := (List.mem_filter.mp hmem).2
        simp only [Bool.and_eq_true, and_assoc] at hcond
        rcases hcond with ⟨hmod1, hmod5, hltBool⟩
        have hlt : i * 192 < 49 * (6 * 2 ^ 5) := by simpa using hltBool
        norm_num at hlt
        omega
      have hz0 : (0 : ℚ) ≤ (i : ℚ) / 192 := by
        have hiq0 : (0 : ℚ) ≤ (i : ℚ) := by exact_mod_cast Nat.zero_le i
        linarith
      have hiq : (i : ℚ) ≤ 48 := by exact_mod_cast hi48
      have hzle : (i : ℚ) / 192 ≤ (1 : ℚ) / 4 := by linarith
      have h2 := htwo 4 ((i : ℚ) / 192) hz0 hzle
      linarith
    · rw [hend_slack_prof]
      norm_num
theorem longcert_a06_first_left_leaf_cut_evidence (F : ℕ → ℕ → ℕ) (hF : ∀ d j : ℕ, F d j = ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2) : ∃ (cuts : Finset ℕ) (weight : ℕ → ℝ) (M : ℝ) (lower upper : Fin 40 → ℕ) (r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 : LongCert.Tree), LongCert.A06.num = 193 ∧ LongCert.A06.den = 768 ∧ LongCert.A06.depth = 6 ∧ LongCert.A06.height = 40 ∧ LongCert.A06.tree = LongCert.Tree.node 1 5 (LongCert.Tree.node 2 13 (LongCert.Tree.node 3 7 (LongCert.Tree.node 4 19 (LongCert.Tree.node 5 15 (LongCert.Tree.node 6 19 (LongCert.Tree.node 7 12 (LongCert.Tree.node 8 37 (LongCert.Tree.node 2 3 (LongCert.Tree.node 9 35 (LongCert.Tree.node 10 35 (LongCert.Tree.node 3 3 (LongCert.Tree.node 12 34 (LongCert.Tree.node 4 9 (LongCert.Tree.node 13 31 (LongCert.Tree.node 2 1 (LongCert.Tree.node 14 27 (LongCert.Tree.leaf [(1, 1153846), (2, 498575), (4, 1446567), (8, 2160095), (16, 4375000), (32, 365916)]) r17) r16) r15) r14) r13) r12) r11) r10) r9) r8) r7) r6) r5) r4) r3) r2) r1 ∧ cuts = ({1, 2, 4, 8, 16, 32} : Finset ℕ) ∧ weight 1 = (1153846 : ℝ) / (9999999 : ℝ) ∧ weight 2 = (498575 : ℝ) / (9999999 : ℝ) ∧ weight 4 = (1446567 : ℝ) / (9999999 : ℝ) ∧ weight 8 = (2160095 : ℝ) / (9999999 : ℝ) ∧ weight 16 = (4375000 : ℝ) / (9999999 : ℝ) ∧ weight 32 = (365916 : ℝ) / (9999999 : ℝ) ∧ (∀ l : ℕ, l ∉ cuts → weight l = 0) ∧ (∀ l : ℕ, l ∈ cuts → 1 ≤ l ∧ l ≤ 512 ∧ 0 ≤ weight l) ∧ (∑ l ∈ cuts, weight l) = 1 ∧ (∀ i : Fin 40, lower i = 0) ∧ (∀ i : Fin 40, upper i = if i.val < 14 then ([1, 1, 3, 9, 12, 12, 12, 27, 27, 27, 27, 27, 27, 27] : List ℕ).getD i.val 65 else 65) ∧ (M = (25 : ℝ) / 1536 ∨ (∃ j : ℕ, 41 ≤ j ∧ j ≤ 512 ∧ M = (∑ l ∈ cuts, weight l * (((4 : ℝ) / 3 + (1 - ((2 : ℝ) / 3) * min (1 : ℝ) (max (0 : ℝ) (2 - (j : ℝ) / (l : ℝ)))) * (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))))) ∧ (25 : ℝ) / 1536 ≤ M ∧ (∀ j : ℕ, 40 < j → j ≤ 512 → (∑ l ∈ cuts, weight l * (((4 : ℝ) / 3 + (1 - ((2 : ℝ) / 3) * min (1 : ℝ) (max (0 : ℝ) (2 - (j : ℝ) / (l : ℝ)))) * (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))) ≤ M) := by
    classical
    let cuts : Finset ℕ := {1, 2, 4, 8, 16, 32}
    let w : ℕ → ℝ := fun l =>
      if l = 1 then (1153846 : ℝ) / (9999999 : ℝ)
      else if l = 2 then (498575 : ℝ) / (9999999 : ℝ)
      else if l = 4 then (1446567 : ℝ) / (9999999 : ℝ)
      else if l = 8 then (2160095 : ℝ) / (9999999 : ℝ)
      else if l = 16 then (4375000 : ℝ) / (9999999 : ℝ)
      else if l = 32 then (365916 : ℝ) / (9999999 : ℝ)
      else 0
    let coeff : ℕ → ℝ := fun j =>
      ∑ l ∈ cuts, w l * (((4 : ℝ) / 3 + (1 - ((2 : ℝ) / 3) * min (1 : ℝ) (max (0 : ℝ) (2 - (j : ℝ) / (l : ℝ)))) * (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
    let S : Finset ℝ := insert ((25 : ℝ) / 1536) ((Finset.Icc 41 512).image coeff)
    have hFloorMem : ((25 : ℝ) / 1536) ∈ S := by
      change ((25 : ℝ) / 1536) ∈ insert ((25 : ℝ) / 1536) ((Finset.Icc 41 512).image coeff)
      exact Finset.mem_insert.mpr (Or.inl rfl)
    have hS : S.Nonempty := ⟨(25 : ℝ) / 1536, hFloorMem⟩
    let M : ℝ := S.max' hS
    let lower : Fin 40 → ℕ := fun i => 0
    let upper : Fin 40 → ℕ := fun i =>
      if i.val < 14 then ([1, 1, 3, 9, 12, 12, 12, 27, 27, 27, 27, 27, 27, 27] : List ℕ).getD i.val 65 else 65
    apply Exists.intro cuts
    apply Exists.intro w
    apply Exists.intro M
    apply Exists.intro lower
    apply Exists.intro upper
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    apply Exists.intro
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · norm_num [w]
    constructor
    · norm_num [w]
    constructor
    · norm_num [w]
    constructor
    · norm_num [w]
    constructor
    · norm_num [w]
    constructor
    · norm_num [w]
    constructor
    · intro l hl
      have h1 : l ≠ 1 := by
        intro h
        exact hl (by simp [cuts, h])
      have h2 : l ≠ 2 := by
        intro h
        exact hl (by simp [cuts, h])
      have h4 : l ≠ 4 := by
        intro h
        exact hl (by simp [cuts, h])
      have h8 : l ≠ 8 := by
        intro h
        exact hl (by simp [cuts, h])
      have h16 : l ≠ 16 := by
        intro h
        exact hl (by simp [cuts, h])
      have h32 : l ≠ 32 := by
        intro h
        exact hl (by simp [cuts, h])
      simp [w, h1, h2, h4, h8, h16, h32]
    constructor
    · intro l hl
      have hm : l = 1 ∨ l = 2 ∨ l = 4 ∨ l = 8 ∨ l = 16 ∨ l = 32 := by
        simpa [cuts] using hl
      rcases hm with h | h | h | h | h | h
      · subst l
        norm_num [w]
      · subst l
        norm_num [w]
      · subst l
        norm_num [w]
      · subst l
        norm_num [w]
      · subst l
        norm_num [w]
      · subst l
        norm_num [w]
    constructor
    · norm_num [cuts, w]
    constructor
    · intro i
      rfl
    constructor
    · intro i
      rfl
    constructor
    · change M = (25 : ℝ) / 1536 ∨ ∃ j : ℕ, 41 ≤ j ∧ j ≤ 512 ∧ M = coeff j
      have hmem : M ∈ S := S.max'_mem hS
      have hmem' : M = (25 : ℝ) / 1536 ∨ M ∈ (Finset.Icc 41 512).image coeff := by
        change M ∈ insert ((25 : ℝ) / 1536) ((Finset.Icc 41 512).image coeff) at hmem
        exact Finset.mem_insert.mp hmem
      rcases hmem' with h | h
      · exact Or.inl h
      · rcases Finset.mem_image.mp h with ⟨j, hj, hjM⟩
        have hb : 41 ≤ j ∧ j ≤ 512 := Finset.mem_Icc.mp hj
        exact Or.inr ⟨j, hb.1, hb.2, hjM.symm⟩
    constructor
    · exact S.le_max' ((25 : ℝ) / 1536) hFloorMem
    · change ∀ j : ℕ, 40 < j → j ≤ 512 → coeff j ≤ M
      intro j hj1 hj2
      have h41 : 41 ≤ j := Nat.succ_le_of_lt hj1
      have hjmem : j ∈ Finset.Icc 41 512 := Finset.mem_Icc.mpr ⟨h41, hj2⟩
      have hcoeffMem : coeff j ∈ S := by
        change coeff j ∈ insert ((25 : ℝ) / 1536) ((Finset.Icc 41 512).image coeff)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, hjmem, rfl⟩))
      exact S.le_max' (coeff j) hcoeffMem
theorem longcert_a01_scaled_cut_matrix_and_dp_bound (psi : ℕ → ℝ → ℝ) (f : ℕ → ℕ) (A e z : ℕ → ℝ) (hpsi : ∀ (d : ℕ) (y : ℝ), psi d y = Nat.rec (fun y : ℝ => min (2 * min y (1 - y)) (1 - min y (1 - y))) (fun (_ : ℕ) (prev : ℝ → ℝ) (y : ℝ) => min y (1 - y) + prev (2 * min y (1 - y)) / 2) d y) (hf : ∀ j : ℕ, f j = ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range j, (b / 2 ^ k) % 2) (hz : ∀ k : ℕ, k < 5 → z k = (((LongCert.gridNum LongCert.A01.depth LongCert.A01.num LongCert.A01.den ++ [6]).getD k 0 : ℕ) : ℝ) / 48) (hA : ∀ j : ℕ, 1 ≤ j → j ≤ 10 → A j = (((4 / 3 : ℝ) + 2 * (f j : ℝ) / (j : ℝ)) / (j : ℝ) - 2 / ((max j 2 : ℕ) : ℝ))) (he : ∀ j : ℕ, 1 ≤ j → e j = if 2 ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0) : (∀ j : ℕ, 1 ≤ j → j ≤ 10 → ∀ k : ℕ, k < 5 → (2095632000 : ℝ) * ((A j - (if j < 10 then A (j + 1) else (2 / 9 : ℝ))) * z k - e j * (psi 3 (z k) - 2 * z k)) = (((LongCert.A01inputs.getD (j - 1) (0, 0, [])).2.2.getD k 0 : Int) : ℝ)) ∧ (2095632000 : ℝ) * ((2 / 9 : ℝ) * ((LongCert.A01.num : ℝ) / (LongCert.A01.den : ℝ))) = (58212000 : ℝ) ∧ ((LongCert.runRows (LongCert.firstRow 5) LongCert.A01inputs)[4]? = some (some (9261000 : Int))) ∧ (((58212000 : Int) + 9261000) * 2000 ≤ (67 : Int) * 2095632000) := by
    have hbase : ∀ y : ℝ, psi 0 y = min (2 * min y (1 - y)) (1 - min y (1 - y)) := by
      intro y
      simpa [hpsi] using hpsi 0 y
    have hstep : ∀ (d : ℕ) (y : ℝ), psi (d + 1) y = min y (1 - y) + psi d (2 * min y (1 - y)) / 2 := by
      intro d y
      simpa [hpsi] using hpsi (d + 1) y
    have hgrid : LongCert.gridNum LongCert.A01.depth LongCert.A01.num LongCert.A01.den ++ [6] = [0, 2, 3, 4, 6] := by rfl
    have hz0 : z 0 = 0 := by
      norm_num [hz 0 (by norm_num), hgrid, List.getD]
    have hz1 : z 1 = (1 : ℝ) / 24 := by
      norm_num [hz 1 (by norm_num), hgrid, List.getD]
    have hz2 : z 2 = (1 : ℝ) / 16 := by
      norm_num [hz 2 (by norm_num), hgrid, List.getD]
    have hz3 : z 3 = (1 : ℝ) / 12 := by
      norm_num [hz 3 (by norm_num), hgrid, List.getD]
    have hz4 : z 4 = (1 : ℝ) / 8 := by
      norm_num [hz 4 (by norm_num), hgrid, List.getD]
    have hp0 : psi 3 0 = 0 := by
      norm_num [hstep, hbase, min_def]
    have hp1 : psi 3 ((1 : ℝ) / 24) = (5 : ℝ) / 24 := by
      norm_num [hstep, hbase, min_def]
    have hp2 : psi 3 ((1 : ℝ) / 16) = (1 : ℝ) / 4 := by
      norm_num [hstep, hbase, min_def]
    have hp3 : psi 3 ((1 : ℝ) / 12) = (1 : ℝ) / 3 := by
      norm_num [hstep, hbase, min_def]
    have hp4 : psi 3 ((1 : ℝ) / 8) = (3 : ℝ) / 8 := by
      norm_num [hstep, hbase, min_def]
    have hA1 : A 1 = (1 : ℝ) / 3 := by
      norm_num [hA 1 (by norm_num) (by norm_num), hf 1, Finset.sum_range_succ, max_def]
    have hA2 : A 2 = (1 : ℝ) / 6 := by
      norm_num [hA 2 (by norm_num) (by norm_num), hf 2, Finset.sum_range_succ, max_def]
    have hA3 : A 3 = (2 : ℝ) / 9 := by
      norm_num [hA 3 (by norm_num) (by norm_num), hf 3, Finset.sum_range_succ, max_def]
    have hA4 : A 4 = (1 : ℝ) / 3 := by
      norm_num [hA 4 (by norm_num) (by norm_num), hf 4, Finset.sum_range_succ, max_def]
    have hA5 : A 5 = (4 : ℝ) / 15 := by
      norm_num [hA 5 (by norm_num) (by norm_num), hf 5, Finset.sum_range_succ, max_def]
    have hA6 : A 6 = (5 : ℝ) / 18 := by
      norm_num [hA 6 (by norm_num) (by norm_num), hf 6, Finset.sum_range_succ, max_def]
    have hA7 : A 7 = (40 : ℝ) / 147 := by
      norm_num [hA 7 (by norm_num) (by norm_num), hf 7, Finset.sum_range_succ, max_def]
    have hA8 : A 8 = (7 : ℝ) / 24 := by
      norm_num [hA 8 (by norm_num) (by norm_num), hf 8, Finset.sum_range_succ, max_def]
    have hA9 : A 9 = (20 : ℝ) / 81 := by
      norm_num [hA 9 (by norm_num) (by norm_num), hf 9, Finset.sum_range_succ, max_def]
    have hA10 : A 10 = (7 : ℝ) / 30 := by
      norm_num [hA 10 (by norm_num) (by norm_num), hf 10, Finset.sum_range_succ, max_def]
    have he1 : e 1 = 0 := by
      norm_num [he 1 (by norm_num)]
    have he2 : e 2 = (1 : ℝ) / 6 := by
      norm_num [he 2 (by norm_num)]
    have he3 : e 3 = (1 : ℝ) / 12 := by
      norm_num [he 3 (by norm_num)]
    have he4 : e 4 = (1 : ℝ) / 20 := by
      norm_num [he 4 (by norm_num)]
    have he5 : e 5 = (1 : ℝ) / 30 := by
      norm_num [he 5 (by norm_num)]
    have he6 : e 6 = (1 : ℝ) / 42 := by
      norm_num [he 6 (by norm_num)]
    have he7 : e 7 = (1 : ℝ) / 56 := by
      norm_num [he 7 (by norm_num)]
    have he8 : e 8 = (1 : ℝ) / 72 := by
      norm_num [he 8 (by norm_num)]
    have he9 : e 9 = (1 : ℝ) / 90 := by
      norm_num [he 9 (by norm_num)]
    have he10 : e 10 = (1 : ℝ) / 110 := by
      norm_num [he 10 (by norm_num)]
    constructor
    · intro j hj1 hj10 k hk
      have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by omega
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;>
        rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [hz0, hz1, hz2, hz3, hz4, hp0, hp1, hp2, hp3, hp4,
          hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10,
          he1, he2, he3, he4, he5, he6, he7, he8, he9, he10,
          LongCert.A01inputs, List.getD]
    · constructor
      · norm_num [LongCert.A01]
      · constructor
        · rfl
        · norm_num
theorem long_integer_knot_averaged_defect_interval_lift (F B : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j = ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2)
        (hB : ∀ d j : ℕ, B d j = d * j - 2 * F d j)
        (d T n : ℕ) (hT : 512 ≤ T) (P : ℕ → ℕ) (hFirst : P 0 = 1) (hLast : P n = 512)
        (hMono : StrictMonoOn P (Set.Icc 0 n)) (x : ℕ → ℝ) (m : ℕ → ℕ) (h : ℝ)
        (hx : ∀ r < T, 0 ≤ x r) (hMass : (∑ r ∈ Finset.range T, x r) ≤ h) (hh : h ≤ 1 / 3)
        (hm : ∀ r < T, m r ≤ 2 ^ d ∧ (m r : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (r + 1), x s) :
        (fun z H : ℕ → ℝ =>
          (fun (u : ℕ → ℝ) (w : ℕ → ℕ → ℝ) =>
            (fun Y U : ℕ → ℝ =>
              (∀ j : ℕ, 1 ≤ j → j ≤ T → 0 ≤ u j) ∧
              (∀ q < n, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) ∧
              (∀ q : ℕ, q + 1 < n → Y q ≤ Y (q + 1)) ∧
              (∀ q < n, P (q + 1) = P q + 1 → Y q = z (P q) ∧ U q = u (P q)) ∧
              ∀ q < n, ∀ lo hi a b : ℝ,
                ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
                  ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
                    (if q + 1 = n then h ≤ hi else Y (q + 1) ≤ hi))) →
                (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
                  lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
                  a * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤ (B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
                a * Y q + b ≤ U q)
              (fun q => ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * z j)
              (fun q => ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * u j))
            (fun j => (B d (m (j - 1)) : ℝ) / (2 : ℝ) ^ d - 2 * z j)
            (fun q j => (1 / ((j : ℝ) * ((j : ℝ) + 1))) / H q))
          (fun j => ∑ r ∈ Finset.range j, x r)
          (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)) := by
      classical
      let N := (2 : ℝ) ^ d
      let z (j : ℕ) := ∑ r ∈ Finset.range j, x r
      let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
      let w (q j : ℕ) : ℝ := (1 / ((j : ℝ) * ((j : ℝ) + 1))) / H q
      let u (j : ℕ) := (B d (m (j - 1)) : ℝ) / N - 2 * z j
      let block (q : ℕ) := Finset.Ico (P q) (P (q + 1))
      let Y (q : ℕ) := ∑ j ∈ block q, w q j * z j
      let U (q : ℕ) := ∑ j ∈ block q, w q j * u j
      have hStrict {a b : ℕ} (hab : a < b) (hb : b ≤ n) : P a < P b :=
        hMono ⟨Nat.zero_le _, hab.le.trans hb⟩ ⟨Nat.zero_le _, hb⟩ hab
      have hOrder {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : P a ≤ P b := by
        rcases lt_or_eq_of_le hab with h | rfl
        · exact (hStrict h hb).le
        · exact le_rfl
      have hPositive (q : ℕ) (hq : q ≤ n) : 1 ≤ P q := by
        rw [← hFirst]
        exact hOrder (Nat.zero_le q) hq
      have hN : 0 < N := by dsimp [N]; positivity
      have zNonneg (j : ℕ) (hj : j ≤ T) : 0 ≤ z j :=
        Finset.sum_nonneg (fun r hr => hx r ((Finset.mem_range.mp hr).trans_le hj))
      have zMono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ T) : z i ≤ z j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
          (fun r hr _ => hx r ((Finset.mem_range.mp hr).trans_le hj))
      have zUpper (j : ℕ) (hj : j ≤ T) : z j ≤ h := (zMono j T hj le_rfl).trans hMass
      have zCount (j : ℕ) (hj0 : 1 ≤ j) (hjT : j ≤ T) : (m (j - 1) : ℝ) / N = z j := by
        have he := (hm (j - 1) (by omega)).2
        change (m (j - 1) : ℝ) / N = z (j - 1 + 1) at he
        rwa [show j - 1 + 1 = j by omega] at he
      have uNonneg (j : ℕ) (hj0 : 1 ≤ j) (hjT : j ≤ T) : 0 ≤ u j := by
        have hCount := zCount j hj0 hjT
        have hDensity := (zUpper j hjT).trans hh
        rw [← hCount] at hDensity
        have hScaled := (div_le_iff₀ hN).mp hDensity
        have hScaledR : (3 : ℝ) * (m (j - 1) : ℝ) ≤ (2 : ℝ) ^ d := by
          dsimp only [N] at hScaled
          linarith
        have hmThird : 3 * m (j - 1) ≤ 2 ^ d := by exact_mod_cast hScaledR
        have hBound : 2 * m (j - 1) ≤ B d (m (j - 1)) :=
          (long_dyadic_boundary_arithmetic_and_lower_bounds F B hF hB).2.2.2.2.2.2.1 d _ hmThird
        have hBoundR : 2 * (m (j - 1) : ℝ) ≤ (B d (m (j - 1)) : ℝ) := by exact_mod_cast hBound
        apply sub_nonneg.mpr
        rw [← hCount, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hBoundR hN.le
      have memberRange (q : ℕ) (hq : q < n) (j : ℕ) (hj : j ∈ block q) : 1 ≤ j ∧ j ≤ T := by
        obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hj
        have hEnd : P (q + 1) ≤ 512 := by
          rw [← hLast]
          exact hOrder (by omega) le_rfl
        exact ⟨(hPositive q hq.le).trans hl, hu.le.trans (hEnd.trans hT)⟩
      have hSingle (q : ℕ) (hq : q < n) :=
        long_integer_block_reciprocal_chord_summation (P q) (P (q + 1))
          (hPositive q hq.le) (hStrict (Nat.lt_succ_self q) (by omega)) x (fun _ => 0) u
      have avgAffine (q : ℕ) (hq : q < n) (a b : ℝ) (hLine : ∀ j ∈ block q, a * z j + b ≤ u j) :
          a * Y q + b ≤ U q := (hSingle q hq).2.2.2.2.1 a b hLine
      have avgInterval (q : ℕ) (hq : q < n) (lo hi : ℝ) (hRange : ∀ j ∈ block q, lo ≤ z j ∧ z j ≤ hi) :
          lo ≤ Y q ∧ Y q ≤ hi := (hSingle q hq).2.2.2.2.2 lo hi hRange
      have YRange (q : ℕ) (hq : q < n) : 0 ≤ Y q ∧ Y q ≤ h := by
        apply avgInterval q hq 0 h
        intro j hj
        have hjT := (memberRange q hq j hj).2
        exact ⟨zNonneg j hjT, zUpper j hjT⟩
      have UNonneg (q : ℕ) (hq : q < n) : 0 ≤ U q := by
        have hBound : (0 : ℝ) * Y q + 0 ≤ U q := by
          apply avgAffine q hq 0 0
          intro j hj
          obtain ⟨hj0, hjT⟩ := memberRange q hq j hj
          simpa only [zero_mul, add_zero] using uNonneg j hj0 hjT
        simpa only [zero_mul, add_zero] using hBound
      have blockOrder (q i j : ℕ) (hi : i ∈ block q) (hj : j ∈ block (q + 1)) : i ≤ j :=
        (Finset.mem_Ico.mp hi).2.le.trans (Finset.mem_Ico.mp hj).1
      have prevUpper (q : ℕ) (hq : q + 1 < n) (j : ℕ) (hj : j ∈ block (q + 1)) : Y q ≤ z j := by
        have hjT := (memberRange (q + 1) hq j hj).2
        exact (avgInterval q (by omega) 0 (z j) (fun i hi =>
          ⟨zNonneg i ((blockOrder q i j hi hj).trans hjT), zMono i j (blockOrder q i j hi hj) hjT⟩)).2
      have nextLower (q : ℕ) (hq : q + 1 < n) (i : ℕ) (hi : i ∈ block q) : z i ≤ Y (q + 1) := by
        apply (avgInterval (q + 1) hq (z i) h ?_).1
        intro j hj
        have hjT := (memberRange (q + 1) hq j hj).2
        exact ⟨zMono i j (blockOrder q i j hi hj) hjT, zUpper j hjT⟩
      have YMono (q : ℕ) (hq : q + 1 < n) : Y q ≤ Y (q + 1) :=
        (avgInterval (q + 1) hq (Y q) h (fun j hj =>
          ⟨prevUpper q hq j hj, zUpper j (memberRange (q + 1) hq j hj).2⟩)).1
      have hBlockSingleton (q : ℕ) (hNext : P (q + 1) = P q + 1) : block q = {P q} := by
        ext j
        simp only [block, hNext, Finset.mem_Ico, Finset.mem_singleton]
        omega
      have hSingleton (q : ℕ) (hq : q < n) (hNext : P (q + 1) = P q + 1) :
          Y q = z (P q) ∧ U q = u (P q) := by
        have hs := hBlockSingleton q hNext
        have hNorm : (∑ j ∈ block q, w q j) = 1 := (hSingle q hq).2.2.1
        rw [hs, Finset.sum_singleton] at hNorm
        dsimp only [Y, U]
        rw [hs, Finset.sum_singleton, Finset.sum_singleton, hNorm, one_mul, one_mul]
        exact ⟨rfl, rfl⟩
      refine ⟨uNonneg, fun q hq => ⟨(YRange q hq).1, (YRange q hq).2, UNonneg q hq⟩,
        YMono, hSingleton, ?_⟩
      intro q hq lo hi a b hNeighbors hScalar
      change a * Y q + b ≤ U q
      apply avgAffine q hq a b
      intro j hj
      obtain ⟨hj0, hjT⟩ := memberRange q hq j hj
      have hRange : lo ≤ z j ∧ z j ≤ hi := by
        rcases hNeighbors with ⟨hNext, hLow, hHigh⟩ | ⟨hLow, hHigh⟩
        · have hjEq : j = P q := Finset.mem_singleton.mp (by rwa [← hBlockSingleton q hNext])
          have hEq : z j = Y q := by rw [hjEq, (hSingleton q hq hNext).1]
          rw [hEq]
          exact ⟨hLow, hHigh⟩
        · constructor
          · by_cases hq0 : q = 0
            · exact (by simpa only [ite_eq_left hq0] using hLow : lo ≤ 0).trans (zNonneg j hjT)
            · have hAdd : q - 1 + 1 = q := by omega
              have hjPrev : j ∈ block (q - 1 + 1) := by rwa [hAdd]
              exact (by simpa only [ite_eq_right hq0] using hLow : lo ≤ Y (q - 1)).trans
                (prevUpper (q - 1) (by omega) j hjPrev)
          · by_cases hLastBlock : q + 1 = n
            · exact (zUpper j hjT).trans (by simpa only [ite_eq_left hLastBlock] using hHigh)
            · exact (nextLower q (by omega) j hj).trans (by simpa only [ite_eq_right hLastBlock] using hHigh)
      have hCount := zCount j hj0 hjT
      have hJ : j - 1 < T := by omega
      have hBound := hScalar (m (j - 1)) (hm (j - 1) hJ).1
        (by rw [hCount]; exact zUpper j hjT) (by rw [hCount]; exact hRange.1) (by rw [hCount]; exact hRange.2)
      change a * ((m (j - 1) : ℝ) / N) + b ≤
        (B d (m (j - 1)) : ℝ) / N - 2 * ((m (j - 1) : ℝ) / N) at hBound
      rw [hCount] at hBound
      exact hBound
theorem long_dyadic_defect_nested_normalization (F B : ℕ → ℕ → ℕ)
    (hF : ∀ d j : ℕ, F d j = ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2)
    (hB : ∀ d j : ℕ, B d j = d * j - 2 * F d j)
    (d m k : ℕ) (hk : 1 ≤ k)
    (htlo : (2 : ℝ) / 3 ≤ (2 : ℝ) ^ k * ((m : ℝ) / (2 : ℝ) ^ d))
    (hthi : (2 : ℝ) ^ k * ((m : ℝ) / (2 : ℝ) ^ d) ≤ 4 / 3) :
      (fun (z t : ℝ) (D : ℕ → ℕ → ℝ) =>
        ∃ e s : ℕ, 3 * s ≤ 2 ^ e ∧ (s : ℝ) / (2 : ℝ) ^ e = |t - 1| ∧
          D d m = ((k : ℝ) - 2) * z + (1 / (2 : ℝ) ^ k) * (2 * max 0 (1 - t) + D e s))
        ((m : ℝ) / (2 : ℝ) ^ d) ((2 : ℝ) ^ k * ((m : ℝ) / (2 : ℝ) ^ d))
        (fun e s => (B e s : ℝ) / (2 : ℝ) ^ e - 2 * ((s : ℝ) / (2 : ℝ) ^ e)) := by
    obtain ⟨_, _, _, hLow, hHigh, _, _, _, _⟩ := long_dyadic_boundary_arithmetic_and_lower_bounds F B hF hB
    obtain ⟨hComp, _⟩ := long_dyadic_boundary_complement_and_low_range_ratios F B hF hB
    let N := (2 : ℝ) ^ d
    let K := (2 : ℝ) ^ k
    let z := (m : ℝ) / N
    let t := K * z
    let D (e s : ℕ) : ℝ := (B e s : ℝ) / (2 : ℝ) ^ e - 2 * ((s : ℝ) / (2 : ℝ) ^ e)
    change ∃ e s : ℕ, 3 * s ≤ 2 ^ e ∧ (s : ℝ) / (2 : ℝ) ^ e = |t - 1| ∧
      D d m = ((k : ℝ) - 2) * z + (1 / K) * (2 * max 0 (1 - t) + D e s)
    change (2 : ℝ) / 3 ≤ t at htlo
    change t ≤ (4 : ℝ) / 3 at hthi
    have hN : 0 < N := by dsimp [N]; positivity
    have hK : 0 < K := by dsimp [K]; positivity
    have hzN : z * N = (m : ℝ) := div_mul_cancel₀ _ (ne_of_gt hN)
    have htN : t * N = K * (m : ℝ) := by dsimp only [t]; rw [mul_assoc, hzN]
    have hm : 0 < m := by
      by_contra hn
      have he : m = 0 := by omega
      norm_num [t, z, he] at htlo
    have hkD : k ≤ d := by
      by_contra hn
      have hn' : d + 1 ≤ k := by omega
      have hNat : (2 : ℕ) ^ (d + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hn'
      have hReal : (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ k := by exact_mod_cast hNat
      rw [pow_succ, mul_comm ((2 : ℝ) ^ d) 2] at hReal
      have hTwo : 2 * N ≤ K := hReal
      have hmOne : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hmK : K ≤ K * (m : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hmOne hK.le
      have hup := mul_le_mul_of_nonneg_right hthi hN.le
      rw [htN] at hup
      linarith only [hTwo, hmK, hup, hN]
    let e := d - k
    let L : ℕ := 2 ^ e
    let R := (L : ℝ)
    have hDim : e + k = d := Nat.sub_add_cancel hkD
    have hRpow : R = (2 : ℝ) ^ e := by dsimp [R, L]; push_cast; rfl
    have hR : 0 < R := by rw [hRpow]; positivity
    have hPowSplit : N = R * K := by
      change (2 : ℝ) ^ d = R * (2 : ℝ) ^ k
      rw [hRpow, ← pow_add, hDim]
    have htR : t * R = (m : ℝ) := by
      apply mul_right_cancel₀ (ne_of_gt hK)
      rw [mul_assoc, ← hPowSplit, htN, mul_comm K]
    have htRatio : t = (m : ℝ) / R := (eq_div_iff (ne_of_gt hR)).2 htR
    have low_iter (i r j : ℕ) (hj : j ≤ 2 ^ i) : B (i + r) j = r * j + B i j := by
      induction r with
      | zero => simp
      | succ r ih =>
        have hcap : j ≤ 2 ^ (i + r) := hj.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        change B (i + (r + 1)) j = (r + 1) * j + B i j
        rw [← Nat.add_assoc, hLow (i + r) j hcap, ih, Nat.add_mul, Nat.one_mul]
        omega
    have normalize (s : ℕ) (g : ℝ)
        (hb : (B d m : ℝ) - 2 * (m : ℝ) = ((k : ℝ) - 2) * (m : ℝ) + g * R + (B e s : ℝ) - 2 * (s : ℝ)) :
        D d m = ((k : ℝ) - 2) * z + (1 / K) * (g + D e s) := by
      have hScale (a : ℝ) : (1 / K * a) * N = a * R := by
        rw [hPowSplit]
        calc
          _ = (1 / K * K) * (a * R) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt hK), one_mul]
      have hDefScale : D e s * R = (B e s : ℝ) - 2 * (s : ℝ) := by
        change ((B e s : ℝ) / (2 : ℝ) ^ e - 2 * ((s : ℝ) / (2 : ℝ) ^ e)) * R = _
        rw [← hRpow, sub_mul, div_mul_cancel₀ _ (ne_of_gt hR), mul_assoc, div_mul_cancel₀ _ (ne_of_gt hR)]
      apply mul_right_cancel₀ (ne_of_gt hN)
      change ((B d m : ℝ) / N - 2 * z) * N = (((k : ℝ) - 2) * z + (1 / K) * (g + D e s)) * N
      rw [sub_mul, div_mul_cancel₀ _ (ne_of_gt hN), mul_assoc 2 z N, hzN,
        add_mul, mul_assoc ((k : ℝ) - 2) z N, hzN, hScale, add_mul, hDefScale]
      linarith only [hb]
    by_cases hmL : m ≤ L
    · let s := L - m
      have hS : (s : ℝ) = R - (m : ℝ) := Nat.cast_sub hmL
      have hmLR : (m : ℝ) ≤ R := by
        dsimp only [R]
        exact_mod_cast hmL
      have htOne : t ≤ 1 := by
        rw [htRatio]
        exact (div_le_iff₀ hR).2 (by simpa only [one_mul] using hmLR)
      have hs3R : (3 : ℝ) * (s : ℝ) ≤ R := by
        have hlo := mul_le_mul_of_nonneg_right htlo hR.le
        rw [htR] at hlo
        linarith only [hlo, hS]
      have hs3 : 3 * s ≤ 2 ^ e := by
        change (3 : ℝ) * (s : ℝ) ≤ (L : ℝ) at hs3R
        exact_mod_cast hs3R
      have hRatio : (s : ℝ) / R = 1 - t := by
        apply (div_eq_iff (ne_of_gt hR)).2
        rw [sub_mul, one_mul, htR]
        exact hS
      have hBN : B d m = k * m + B e s := by
        have hb := low_iter e k m hmL
        rw [hDim, ← hComp e m hmL] at hb
        exact hb
      have hBR : (B d m : ℝ) = (k : ℝ) * (m : ℝ) + (B e s : ℝ) := by exact_mod_cast hBN
      have hg : (2 * max 0 (1 - t)) * R = 2 * (s : ℝ) := by
        rw [max_eq_right (sub_nonneg.mpr htOne), mul_assoc, sub_mul, one_mul, htR, hS]
      refine ⟨e, s, hs3, ?_, ?_⟩
      · rw [← hRpow, hRatio, abs_of_nonpos (sub_nonpos.mpr htOne)]
        ring
      · apply normalize s (2 * max 0 (1 - t))
        rw [hg, hBR]
        ring
    · let s := m - L
      have hmL' : L ≤ m := le_of_not_ge hmL
      have hS : (s : ℝ) = (m : ℝ) - R := Nat.cast_sub hmL'
      have hmLR : R ≤ (m : ℝ) := by
        dsimp only [R]
        exact_mod_cast hmL'
      have htOne : 1 ≤ t := by
        rw [htRatio]
        exact (le_div_iff₀ hR).2 (by simpa only [one_mul] using hmLR)
      have hs3R : (3 : ℝ) * (s : ℝ) ≤ R := by
        have hhi := mul_le_mul_of_nonneg_right hthi hR.le
        rw [htR] at hhi
        linarith only [hhi, hS]
      have hs3 : 3 * s ≤ 2 ^ e := by
        change (3 : ℝ) * (s : ℝ) ≤ (L : ℝ) at hs3R
        exact_mod_cast hs3R
      have hsL : s ≤ L := by change 3 * s ≤ L at hs3; omega
      have hmSum : m = L + s := by dsimp [s]; omega
      have hRatio : (s : ℝ) / R = t - 1 := by
        apply (div_eq_iff (ne_of_gt hR)).2
        rw [sub_mul, one_mul, htR]
        exact hS
      have hBHigh : B (e + 1) m + s = L + B e s := by
        rw [hmSum]
        exact hHigh e s hsL
      have hsize : m ≤ 2 ^ (e + 1) := by rw [pow_succ]; change m ≤ L * 2; omega
      let r := k - 1
      have hDim' : e + 1 + r = d := by dsimp [r]; omega
      have hBI := low_iter (e + 1) r m hsize
      rw [hDim'] at hBI
      have hBN : B d m + s = r * m + L + B e s := by omega
      have hBR : (B d m : ℝ) + (s : ℝ) = (r : ℝ) * (m : ℝ) + R + (B e s : ℝ) := by
        dsimp only [R]
        exact_mod_cast hBN
      have hr : (r : ℝ) = (k : ℝ) - 1 := Nat.cast_sub hk
      rw [hr] at hBR
      refine ⟨e, s, hs3, ?_, ?_⟩
      · rw [← hRpow, hRatio, abs_of_nonneg (sub_nonneg.mpr htOne)]
      · apply normalize s (2 * max 0 (1 - t))
        rw [max_eq_left (sub_nonpos.mpr htOne), mul_zero, zero_mul, add_zero]
        nlinarith only [hBR, hS]
theorem long_analytic_table_b_first_four_cut_integer_row_implication (X : List ℝ) :
        (fun Valid : List ℤ → Prop =>
          (fun r1 r8 r13 r14 result : List ℤ =>
            Valid r1 → Valid r8 → Valid r13 → Valid r14 → Valid result)
            [1, -16, -24, -84, 20, -120, -96, -352, 480, 60,
              140, -492, 492, -388, -228, -1392, 1392, 660, 940, -192,
              1920, 316, 804, -1344, 1600, 1200, 2256, 1216, 2112, 3072,
              3328, 8192, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, -1, -1, -1, -1, -1, -1, -1,
              -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
              -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
              -1, -1, -1, -1]
            [8, -32, 96, -96, 1120, 480, 1248, -128, 3840, 480,
              1120, -3936, 3936, -3104, -1824, -11136, 11136, 5280, 7520, -1536,
              15360, 2528, 6432, -10752, 12800, 9600, 18048, 9728, 16896, 24576,
              26624, 65536, 16, -16, 64, -320, -80, -304, 192, -3904,
              -3620, -4780, -5120, -8032, -8972, -11524, -14336, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
              -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
              -8, -8, -8, -8]
            [13, -52, 156, -156, 1820, 780, 2028, -208, 11856, 7800,
              10400, 3900, 18564, -5044, -2964, -18096, 18096, 8580, 12220, -2496,
              24960, 4108, 10452, -17472, 20800, 15600, 29328, 15808, 27456, 39936,
              43264, 106496, 26, -26, 104, -520, -130, -494, 312, -3640,
              -2210, -2990, -728, -5512, -10712, -14264, -13696, -16000, -17120, -22080,
              -26672, -35152, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, -13, -13, -13, -13, -13,
              -13, -13, -13, -13, -13, -13, -13, -13, -13, -13,
              -13, -13, -13, -13]
            [14, -56, 168, -168, 1960, 840, 2184, -224, 12768, 8400,
              11200, 4200, 19992, 9856, -3192, -19488, 19488, 9240, 13160, -2688,
              26880, 4424, 11256, -18816, 22400, 16800, 31584, 17024, 29568, 43008,
              46592, 114688, 28, -28, 112, -560, -140, -532, 336, -3920,
              -2380, -3220, -784, -5936, -2436, -14812, -13568, -17408, -18160, -23440,
              -27424, -37472, -44688, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, 0, 0, 0, -14, -14, -14, -14,
              -14, -14, -14, -14, -14, -14, -14, -14, -14, -14,
              -14, -14, -14, -14]
            [742242, -9827196, -11667780, -50056272, 35331600, -58338900, -28233036, -203906256, 424796112, 130184460,
              208597140, -239563152, 513642960, -251252832, -169231176, -1033200864, 1033200864, 489879720, 697707480, -142510464,
              1425104640, 234548472, 596762568, -997573248, 1187587200, 890690400, 1674497952, 902566272, 1567615104, 2280167424,
              2470181376, 6080446464, 341446, -341446, 1365784, -6828920, -1707230, -6487474, 4097352, -50321736,
              -32444550, -43717450, -16633896, -79411512, -122411772, -190160404, -185968256, -195639424, -208213040, -268581360,
              -322297808, -427961392, -107385264, 0, 0, 0, 0, 0, 0, 0,
              0, 0, 0, -571519, -571519, -571519, -571519, -571519, -571519, -571519,
              -583631, -583631, -583631, -583631, -583631, -708600, -742242, -742242, -742242, -742242,
              -742242, -742242, -742242, -742242, -742242, -742242, -742242, -742242, -742242, -742242,
              -742242, -742242, -742242, -742242])
          (fun c => c.length = X.length ∧
            0 ≤ (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x) c X).sum) := by
    let Valid (c : List ℤ) : Prop :=
      c.length = X.length ∧ 0 ≤ (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x) c X).sum
    let R1 : List ℤ := [1, -16, -24, -84, 20, -120, -96, -352, 480, 60,
      140, -492, 492, -388, -228, -1392, 1392, 660, 940, -192,
      1920, 316, 804, -1344, 1600, 1200, 2256, 1216, 2112, 3072,
      3328, 8192, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, -1, -1, -1, -1, -1, -1, -1,
      -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
      -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
      -1, -1, -1, -1]
    let R8 : List ℤ := [8, -32, 96, -96, 1120, 480, 1248, -128, 3840, 480,
      1120, -3936, 3936, -3104, -1824, -11136, 11136, 5280, 7520, -1536,
      15360, 2528, 6432, -10752, 12800, 9600, 18048, 9728, 16896, 24576,
      26624, 65536, 16, -16, 64, -320, -80, -304, 192, -3904,
      -3620, -4780, -5120, -8032, -8972, -11524, -14336, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
      -8, -8, -8, -8, -8, -8, -8, -8, -8, -8,
      -8, -8, -8, -8]
    let R13 : List ℤ := [13, -52, 156, -156, 1820, 780, 2028, -208, 11856, 7800,
      10400, 3900, 18564, -5044, -2964, -18096, 18096, 8580, 12220, -2496,
      24960, 4108, 10452, -17472, 20800, 15600, 29328, 15808, 27456, 39936,
      43264, 106496, 26, -26, 104, -520, -130, -494, 312, -3640,
      -2210, -2990, -728, -5512, -10712, -14264, -13696, -16000, -17120, -22080,
      -26672, -35152, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, -13, -13, -13, -13, -13,
      -13, -13, -13, -13, -13, -13, -13, -13, -13, -13,
      -13, -13, -13, -13]
    let R14 : List ℤ := [14, -56, 168, -168, 1960, 840, 2184, -224, 12768, 8400,
      11200, 4200, 19992, 9856, -3192, -19488, 19488, 9240, 13160, -2688,
      26880, 4424, 11256, -18816, 22400, 16800, 31584, 17024, 29568, 43008,
      46592, 114688, 28, -28, 112, -560, -140, -532, 336, -3920,
      -2380, -3220, -784, -5936, -2436, -14812, -13568, -17408, -18160, -23440,
      -27424, -37472, -44688, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, -14, -14, -14, -14,
      -14, -14, -14, -14, -14, -14, -14, -14, -14, -14,
      -14, -14, -14, -14]
    let result : List ℤ := [742242, -9827196, -11667780, -50056272, 35331600, -58338900, -28233036, -203906256, 424796112, 130184460,
      208597140, -239563152, 513642960, -251252832, -169231176, -1033200864, 1033200864, 489879720, 697707480, -142510464,
      1425104640, 234548472, 596762568, -997573248, 1187587200, 890690400, 1674497952, 902566272, 1567615104, 2280167424,
      2470181376, 6080446464, 341446, -341446, 1365784, -6828920, -1707230, -6487474, 4097352, -50321736,
      -32444550, -43717450, -16633896, -79411512, -122411772, -190160404, -185968256, -195639424, -208213040, -268581360,
      -322297808, -427961392, -107385264, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, -571519, -571519, -571519, -571519, -571519, -571519, -571519,
      -583631, -583631, -583631, -583631, -583631, -708600, -742242, -742242, -742242, -742242,
      -742242, -742242, -742242, -742242, -742242, -742242, -742242, -742242, -742242, -742242,
      -742242, -742242, -742242, -742242]
    let mix (r s : ℕ) (a b : List ℤ) : List ℤ := List.zipWith (fun i j => (r : ℤ) * i + (s : ℤ) * j) a b
    change Valid R1 → Valid R8 → Valid R13 → Valid R14 → Valid result
    intro h1 h8 h13 h14
    have combine (r s : ℕ) (a b : List ℤ) (ha : Valid a) (hb : Valid b) : Valid (mix r s a b) :=
      (long_analytic_integer_row_combination_cancellation_and_range_evaluation.2.1 X a b r s ha hb).1
    have hFirst := combine 571519 1514 R1 R8 h1 h8
    have hSecond := combine 9613 2403 R13 R14 h13 h14
    have hEq : result = mix 1 1 (mix 571519 1514 R1 R8) (mix 9613 2403 R13 R14) := rfl
    rw [hEq]
    exact combine 1 1 _ _ hFirst hSecond
theorem long_table_d_third_affine_defect_improvement (Y U : ℕ → ℝ) (c h : ℝ)
    (hPair : (c = 15 / 17 ∧ h = 5 / 16) ∨ (c = 10 / 11 ∧ h = 1 / 3))
    (hRange : ∀ q < 9, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
    (hMono : ∀ q < 8, Y q ≤ Y (q + 1))
    (hCuts : ∀ p < 9, (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 9,
        (((if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
          if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3) * Y q -
          (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ))))
    (hLift : ∀ q < 8, ∀ l h₁ a b : ℝ,
      (q = 0 ∧ l ≤ 0 ∧ Y 0 ≤ h₁) ∨ (0 < q ∧ l ≤ Y (q - 1) ∧ Y (q + 1) ≤ h₁) →
      (∀ v e : ℝ, 0 ≤ v → v ≤ 1 / 3 → l ≤ v → v ≤ h₁ → 0 ≤ e →
        (∀ k : ℕ, (2 : ℝ) ^ k * v ≤ 1 →
          min ((k : ℝ) * v) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v) ≤ e) → a * v + b ≤ e) →
      a * Y q + b ≤ U q) :
      6 * Y 0 ≤ U 0 ∧ 3 * Y 1 ≤ U 1 ∧ (187 / 100) * Y 2 ≤ U 2 ∧
      (86 / 100) * Y 3 + 172 / 10000 ≤ U 3 ∧
      (-18 / 100) * Y 4 + 709 / 10000 ≤ U 4 ∧ (-62 / 100) * Y 5 + 1531 / 10000 ≤ U 5 := by
    obtain ⟨y0, y2, y3, y4, y5, y6, low2, low3, low4⟩ :=
      long_table_d_stage_two_block_tightening Y U c h hPair hRange hMono hCuts hLift
    have y0' : Y 0 ≤ 4 / 1000 := by linarith only [y0]
    have y2' : Y 2 ≤ 39 / 1000 := by linarith only [y2]
    have y3' : Y 3 ≤ 87 / 1000 := by linarith only [y3]
    have y4' : Y 4 ≤ 159 / 1000 := by linarith only [y4]
    have y5' : Y 5 ≤ 235 / 1000 := by linarith only [y5]
    have y6' : Y 6 ≤ 313 / 1000 := by linarith only [y6]
    have low2' : 3 / 1000 ≤ Y 2 := by linarith only [low2]
    have low3' : 17 / 1000 ≤ Y 3 := by linarith only [low3]
    have low4' : 46 / 1000 ≤ Y 4 := by linarith only [low4]
    have affine_between (a b c d l r v : ℝ) (hl : l ≤ v) (hr : v ≤ r)
        (hLeft : a * l + b ≤ c * l + d) (hRight : a * r + b ≤ c * r + d) : a * v + b ≤ c * v + d := by
      by_cases hs : a ≤ c
      · have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)
        nlinarith only [hLeft, hp]
      · have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hr)
        nlinarith only [hRight, hp]
    have from_envelope (v e l r a b : ℝ) (k : ℕ) (hl : l ≤ v) (hr : v ≤ r)
        (hCap : (2 : ℝ) ^ k * r ≤ 1)
        (hLeft : a * l + b ≤ min ((k : ℝ) * l) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * l))
        (hRight : a * r + b ≤ min ((k : ℝ) * r) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * r))
        (hEnv : ∀ i : ℕ, (2 : ℝ) ^ i * v ≤ 1 →
          min ((i : ℝ) * v) (1 / (2 : ℝ) ^ i + ((i : ℝ) - 3) * v) ≤ e) : a * v + b ≤ e := by
      have hvCap := (mul_le_mul_of_nonneg_left hr (show 0 ≤ (2 : ℝ) ^ k by positivity)).trans hCap
      have h₁ : a * v + b ≤ (k : ℝ) * v := by
        simpa only [add_zero] using affine_between a b (k : ℝ) 0 l r v hl hr
          (by simpa only [add_zero] using hLeft.trans (min_le_left _ _))
          (by simpa only [add_zero] using hRight.trans (min_le_left _ _))
      have h₂ : a * v + b ≤ 1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v := by
        simpa only [add_comm] using affine_between a b ((k : ℝ) - 3) (1 / (2 : ℝ) ^ k) l r v hl hr
          (by simpa only [add_comm] using hLeft.trans (min_le_right _ _))
          (by simpa only [add_comm] using hRight.trans (min_le_right _ _))
      exact (le_min h₁ h₂).trans (hEnv k hvCap)
    have u0 : 6 * Y 0 + 0 ≤ U 0 := by
      apply hLift 0 (by norm_num) 0 (4 / 1000) 6 0 (Or.inl ⟨rfl, le_rfl, y0'⟩)
      intro v e hv0 _ _ hv _ hEnv
      exact from_envelope v e 0 (4 / 1000) 6 0 6 hv0 hv
        (by norm_num) (by norm_num) (by norm_num) hEnv
    have u1 : 3 * Y 1 + 0 ≤ U 1 := by
      apply hLift 1 (by norm_num) 0 (39 / 1000) 3 0
        (Or.inr ⟨by norm_num, (hRange 0 (by norm_num)).1, y2'⟩)
      intro v e hv0 _ _ hv _ hEnv
      exact from_envelope v e 0 (39 / 1000) 3 0 3 hv0 hv
        (by norm_num) (by norm_num) (by norm_num) hEnv
    have u2 : (187 / 100) * Y 2 + 0 ≤ U 2 := by
      apply hLift 2 (by norm_num) 0 (87 / 1000) (187 / 100) 0
        (Or.inr ⟨by norm_num, (hRange 1 (by norm_num)).1, y3'⟩)
      intro v e hv0 _ _ hv _ hEnv
      exact from_envelope v e 0 (87 / 1000) (187 / 100) 0 2 hv0 hv
        (by norm_num) (by norm_num) (by norm_num) hEnv
    have u3 : (86 / 100) * Y 3 + 172 / 10000 ≤ U 3 := by
      apply hLift 3 (by norm_num) (3 / 1000) (159 / 1000) (86 / 100) (172 / 10000)
        (Or.inr ⟨by norm_num, low2', y4'⟩)
      intro v e _ _ hvLow hvHigh _ hEnv
      by_cases h7 : v ≤ 1 / 128
      · exact from_envelope v e (3 / 1000) (1 / 128) (86 / 100) (172 / 10000) 7 hvLow h7
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · by_cases h4 : v ≤ 1 / 16
        · exact from_envelope v e (1 / 128) (1 / 16) (86 / 100) (172 / 10000) 4 (le_of_not_ge h7) h4
            (by norm_num) (by norm_num) (by norm_num) hEnv
        · by_cases h2 : v ≤ 1 / 8
          · exact from_envelope v e (1 / 16) (1 / 8) (86 / 100) (172 / 10000) 2 (le_of_not_ge h4) h2
              (by norm_num) (by norm_num) (by norm_num) hEnv
          · exact from_envelope v e (1 / 8) (159 / 1000) (86 / 100) (172 / 10000) 1 (le_of_not_ge h2) hvHigh
              (by norm_num) (by norm_num) (by norm_num) hEnv
    have u4 : (-18 / 100) * Y 4 + 709 / 10000 ≤ U 4 := by
      apply hLift 4 (by norm_num) (17 / 1000) (235 / 1000) (-18 / 100) (709 / 10000)
        (Or.inr ⟨by norm_num, low3', y5'⟩)
      intro v e _ _ hvLow hvHigh _ hEnv
      by_cases h4 : v ≤ 1 / 16
      · exact from_envelope v e (17 / 1000) (1 / 16) (-18 / 100) (709 / 10000) 4 hvLow h4
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · exact from_envelope v e (1 / 16) (235 / 1000) (-18 / 100) (709 / 10000) 1 (le_of_not_ge h4) hvHigh
          (by norm_num) (by norm_num) (by norm_num) hEnv
    have u5 : (-62 / 100) * Y 5 + 1531 / 10000 ≤ U 5 := by
      apply hLift 5 (by norm_num) (46 / 1000) (313 / 1000) (-62 / 100) (1531 / 10000)
        (Or.inr ⟨by norm_num, low4', y6'⟩)
      intro v e _ _ hvLow _ he hEnv
      by_cases h3 : v ≤ 1 / 8
      · exact from_envelope v e (46 / 1000) (1 / 8) (-62 / 100) (1531 / 10000) 3 hvLow h3
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · by_cases h2 : v ≤ 1 / 4
        · exact from_envelope v e (1 / 8) (1 / 4) (-62 / 100) (1531 / 10000) 2 (le_of_not_ge h3) h2
            (by norm_num) (by norm_num) (by norm_num) hEnv
        · linarith only [h2, he]
    exact ⟨by simpa only [add_zero] using u0, by simpa only [add_zero] using u1,
      by simpa only [add_zero] using u2, u3, u4, u5⟩
theorem long_dyadic_boundary_affine_coefficient_above_five_twentyfourths (F B : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j = ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2)
        (hB : ∀ d j : ℕ, B d j = d * j - 2 * F d j) :
        (∀ d k : ℕ, (fun t : ℝ => t ≤ 1 / 3 →
          (8 / 33) * t * (1 - 4 * t) ≤ (B d k : ℝ) / (2 : ℝ) ^ d - 2 * t)
            ((k : ℝ) / (2 : ℝ) ^ d)) ∧
        ∀ u beta : ℝ, 5 / 24 ≤ u → u ≤ beta → beta ≤ 1 / 3 →
          (fun h : ℝ => (fun c : ℝ =>
            1 / 4 ≤ h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧ 2 / 3 ≤ c ∧ c ≤ 98 / 99 ∧
            ∀ d m : ℕ, (m : ℝ) ≤ (1 - beta) * (2 : ℝ) ^ d → c * (m : ℝ) ≤ (B d m : ℝ))
            (2 / 3 + (128 / 33) * (h - 1 / 4))) (max u (1 / 4)) := by
      obtain ⟨_, _, _, _, _, _, hOneThird, -⟩ :=
        long_dyadic_boundary_arithmetic_and_lower_bounds F B hF hB
      obtain ⟨hSymm, -⟩ := long_dyadic_boundary_complement_and_low_range_ratios F B hF hB
      obtain ⟨hQuarter, _, _, hBasicRatio, _, _⟩ :=
        long_dyadic_boundary_quarter_identities_and_c_e_ratios F B hF hB
      have hFifth := (long_dyadic_boundary_paired_fifth_density_bound F B hF hB).2.1
      have hScalar (d k : ℕ) (ht : (k : ℝ) / (2 : ℝ) ^ d ≤ 1 / 3) :
          (8 / 33) * ((k : ℝ) / (2 : ℝ) ^ d) * (1 - 4 * ((k : ℝ) / (2 : ℝ) ^ d)) ≤
            (B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d) := by
        let N : ℝ := (2 : ℝ) ^ d
        let t := (k : ℝ) / N
        let D := (B d k : ℝ) / N - 2 * t
        change t ≤ 1 / 3 at ht
        change (8 / 33) * t * (1 - 4 * t) ≤ D
        have hN : 0 < N := by dsimp [N]; positivity
        have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hN.le
        by_cases hQuarterMax : t ≤ 1 / 4
        · have hSmall : t ≤ 3 / 10 := by linarith
          obtain ⟨_, _, _, _, _, _, hEarly, hLate, _, _⟩ :=
            long_table_e_exact_dyadic_boundary_defect_lines F B hF hB d k hSmall
          by_cases hEighth : t ≤ 1 / 8
          · have hb : t ≤ D := hEarly hEighth
            calc
              _ ≤ (8 / 33) * t * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ ≤ t := by linarith
              _ ≤ _ := hb
          · have hb : 1 / 4 - t ≤ D := hLate (lt_of_not_ge hEighth).le
            calc
              _ = (32 / 33) * t * (1 / 4 - t) := by ring
              _ ≤ 1 * (1 / 4 - t) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
              _ ≤ _ := by simpa only [one_mul] using hb
        · have htN : 3 * (k : ℝ) ≤ (2 : ℝ) ^ d := by
            have hScaled := (div_le_iff₀ hN).mp ht
            dsimp only [N] at hScaled
            linarith
          have hThird : 3 * k ≤ 2 ^ d := by exact_mod_cast htN
          have hRaw : 2 * (k : ℝ) ≤ (B d k : ℝ) := by exact_mod_cast hOneThird d k hThird
          have hNonnegative : 0 ≤ D := by
            apply sub_nonneg.mpr
            dsimp only [t]
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right hRaw hN.le
          exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)).trans hNonnegative
      refine ⟨hScalar, ?_⟩
      intro u beta hu0 hub hb
      let h : ℝ := max u (1 / 4)
      let c : ℝ := 2 / 3 + (128 / 33) * (h - 1 / 4)
      have hLow : 1 / 4 ≤ h := le_max_right _ _
      have huThird : u ≤ 1 / 3 := hub.trans hb
      have hHigh : h ≤ 1 / 3 := max_le huThird (by norm_num)
      have hcLow : 2 / 3 ≤ c := by dsimp only [c]; linarith
      have hcHigh : c ≤ 98 / 99 := by dsimp only [c]; linarith
      refine ⟨hLow, hHigh, le_max_left _ _, hcLow, hcHigh, ?_⟩
      intro d m hm
      let N : ℝ := (2 : ℝ) ^ d
      have hN : 0 < N := by dsimp [N]; positivity
      by_cases hULow : u ≤ 1 / 4
      · have hDen : 1 - beta ≤ 4 / 5 := by linarith
        have hmFifth : (m : ℝ) ≤ (4 / 5) * (2 : ℝ) ^ d :=
          hm.trans (mul_le_mul_of_nonneg_right hDen hN.le)
        simpa only [c, h, max_eq_right hULow, sub_self, mul_zero, add_zero] using hFifth d m hmFifth
      · let z := (m : ℝ) / N
        have hz0 : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) hN.le
        have hZmax : z ≤ 1 - beta := (div_le_iff₀ hN).mpr hm
        by_cases hZlow : z ≤ 2 / 3
        · have hmLo : (m : ℝ) ≤ (1 - (1 : ℝ) / 3) * (2 : ℝ) ^ d := by
            have hTmp := (div_le_iff₀ hN).mp hZlow
            simpa only [N, show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] using hTmp
          have hRaw := hBasicRatio (1 / 3) (1 / 3) (by norm_num) le_rfl le_rfl le_rfl d m hmLo
          norm_num at hRaw
          have hBound : (m : ℝ) ≤ (B d m : ℝ) := by exact_mod_cast hRaw
          have hc1 : c ≤ 1 := hcHigh.trans (by norm_num)
          exact (show c * (m : ℝ) ≤ (m : ℝ) from by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg m)).trans hBound
        · have hb0 : 0 ≤ beta := by linarith
          have hmReal : (m : ℝ) ≤ (2 : ℝ) ^ d := hm.trans (by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hb0) hN.le)
          have hmCap : m ≤ 2 ^ d := by exact_mod_cast hmReal
          let r := 2 ^ d - m
          let y := (r : ℝ) / N
          let k := 4 * r - 2 ^ d
          let t := (k : ℝ) / N
          let phi (j : ℕ) : ℝ := (B d j : ℝ) / N
          have hrSum : r + m = 2 ^ d := by dsimp [r]; omega
          have hrSumR : (r : ℝ) + (m : ℝ) = N := by dsimp only [N]; exact_mod_cast hrSum
          have hYeq : y = 1 - z := by
            dsimp only [y, z]
            apply (div_eq_iff (ne_of_gt hN)).mpr
            rw [sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hN)]
            linarith
          have hYlo : u ≤ y := by linarith
          have hYhi : y ≤ 1 / 3 := by linarith
          have hYquarter : 1 / 4 ≤ y := (lt_of_not_ge hULow).le.trans hYlo
          have hYloScaled := (le_div_iff₀ hN).mp hYquarter
          have hYhiScaled := (div_le_iff₀ hN).mp hYhi
          have hrLoR : (2 : ℝ) ^ d ≤ 4 * (r : ℝ) := by dsimp only [N] at hYloScaled; linarith
          have hrHiR : 4 * (r : ℝ) ≤ 2 * (2 : ℝ) ^ d := by dsimp only [N] at hYhiScaled; linarith
          have hrLo : 2 ^ d ≤ 4 * r := by exact_mod_cast hrLoR
          have hrHi : 4 * r ≤ 2 * 2 ^ d := by exact_mod_cast hrHiR
          have hkSum : k + 2 ^ d = 4 * r := by dsimp [k]; omega
          have hkSumR : (k : ℝ) + N = 4 * (r : ℝ) := by dsimp only [N]; exact_mod_cast hkSum
          have hTeq : t = 4 * y - 1 := by
            dsimp only [t, y]
            apply (div_eq_iff (ne_of_gt hN)).mpr
            rw [sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hN)]
            linarith
          have hThi : t ≤ 1 / 3 := by linarith
          have hScalarHere : (8 / 33) * t * (1 - 4 * t) ≤ phi k - 2 * t := hScalar d k hThi
          have hQuarterNat : 4 * B d r = 2 * 2 ^ d + B d k := hQuarter d r hrLo hrHi
          have hQuarterReal : 4 * (B d r : ℝ) = 2 * N + (B d k : ℝ) := by
            dsimp only [N]
            exact_mod_cast hQuarterNat
          have hQuarterPhi : 4 * phi r = 2 + phi k := by
            dsimp only [phi]
            rw [← mul_div_assoc, hQuarterReal, add_div, mul_div_cancel_right₀ _ (ne_of_gt hN)]
          let cy : ℝ := 2 / 3 + (128 / 33) * (y - 1 / 4)
          have hCLe : c ≤ cy := by
            dsimp only [c, cy, h]
            rw [max_eq_left (lt_of_not_ge hULow).le]
            linarith
          have hIdentity : 4 * (cy * z) = 2 + 2 * t + (8 / 33) * t * (1 - 4 * t) := by
            have hzEq : z = (3 - t) / 4 := by linarith
            have hyEq : y = (t + 1) / 4 := by linarith
            dsimp only [cy]
            rw [hzEq, hyEq]
            ring
          have hBound : cy * z ≤ phi r := by
            have hFour : 4 * (cy * z) ≤ 4 * phi r := by
              rw [hIdentity, hQuarterPhi]
              linarith only [hScalarHere]
            linarith
          have hSame : B d r = B d m := hSymm d m hmCap
          have hNormalized : c * z ≤ (B d m : ℝ) / N := by
            simpa only [phi, hSame] using (mul_le_mul_of_nonneg_right hCLe hz0).trans hBound
          exact (div_le_div_iff_of_pos_right hN).mp (by simpa only [z, mul_div_assoc] using hNormalized)
theorem long_aligned_endpoint_rate_shifts_and_increment_bounds (F : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j =
          ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2) :
        (fun r : ℕ → ℝ =>
          (∀ p : ℕ, 1 ≤ p → p ≤ 15 →
            -(1 / 8 : ℝ) ≤ r (p + 1) - r p ∧ r (p + 1) - r p ≤ 2 ∧
            (p ≠ 8 → r p ≤ r (p + 1))) ∧
          (∀ k p : ℕ, 1 ≤ p → r (p * 2 ^ k) = (k : ℝ) + r p))
          (fun j => 2 * (F j j : ℝ) / (j : ℝ)) := by
    let f (j : ℕ) := F j j
    let r (j : ℕ) : ℝ := 2 * (f j : ℝ) / (j : ℝ)
    let B (d j : ℕ) := d * j - 2 * F d j
    change (∀ p : ℕ, 1 ≤ p → p ≤ 15 →
        -(1 / 8 : ℝ) ≤ r (p + 1) - r p ∧ r (p + 1) - r p ≤ 2 ∧
        (p ≠ 8 → r p ≤ r (p + 1))) ∧
      (∀ k p : ℕ, 1 ≤ p → r (p * 2 ^ k) = (k : ℝ) + r p)
    obtain ⟨block, increment⟩ := long_aligned_dyadic_block_popcount_identity_and_increment_bounds F hF
    have cubeBound := (long_dyadic_boundary_arithmetic_and_lower_bounds F B hF (fun _ _ => rfl)).1
    have width := (long_popcount_prefix_parity_and_cube_split_bound F hF).2.2.2
    have fZero : f 0 = 0 := by simp [f, hF]
    have fOne : f 1 = 0 := by simp [f, hF]
    have fTwo : f 2 = 1 := by norm_num [f, hF, Finset.sum_range_succ]
    have rateBound (d p : ℕ) (hp : 0 < p) (hWidth : p ≤ 2 ^ d) : r p ≤ (d : ℝ) := by
      have hNat := cubeBound d p hWidth
      rw [width d p hWidth] at hNat
      have hReal : 2 * (f p : ℝ) ≤ (d : ℝ) * (p : ℝ) := by
        change (2 : ℝ) * (F p p : ℝ) ≤ (d : ℝ) * (p : ℝ)
        exact_mod_cast hNat
      exact (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr hReal
    have rateNonneg (p : ℕ) : 0 ≤ r p :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have rateMul (p : ℕ) (hp : 0 < p) : r p * (p : ℝ) = 2 * (f p : ℝ) :=
      div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hp))
    have stronger (k s : ℕ) (hs0 : 0 < s) (hs : s < 2 ^ k) :
        f (2 ^ k + s) + 2 ≤ f (2 ^ k + s + 1) := by
      have hHere := block 1 k s hs.le
      have hNext := block 1 k (s + 1) (Nat.succ_le_of_lt hs)
      change 2 * f (1 * 2 ^ k + s) + 2 * s * f 1 =
        2 * 2 ^ k * f 1 + k * 1 * 2 ^ k + 2 * s * f 2 + 2 * f s at hHere
      change 2 * f (1 * 2 ^ k + (s + 1)) + 2 * (s + 1) * f 1 =
        2 * 2 ^ k * f 1 + k * 1 * 2 ^ k + 2 * (s + 1) * f 2 + 2 * f (s + 1) at hNext
      simp only [one_mul, fOne, fTwo, mul_zero, add_zero, zero_add, mul_one, ← add_assoc] at hHere hNext
      have hInc : f s + 1 ≤ f (s + 1) := (increment s hs0).1
      omega
    constructor
    · intro p hp h15
      let delta : ℝ := r (p + 1) - r p
      have hp0 : 0 < p := hp
      have hp1 : 0 < ((p + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos p)
      have hEq : delta * ((p + 1 : ℕ) : ℝ) = 2 * ((f (p + 1) : ℝ) - (f p : ℝ)) - r p := by
        unfold delta
        rw [sub_mul, rateMul (p + 1) (Nat.succ_pos p), Nat.cast_add, Nat.cast_one, mul_add, rateMul p hp0, mul_one]
        ring
      have hIncLow : (f p : ℝ) + 1 ≤ (f (p + 1) : ℝ) := by
        change (F p p : ℝ) + 1 ≤ (F (p + 1) (p + 1) : ℝ)
        exact_mod_cast (increment p hp).1
      have hIncHigh : (f (p + 1) : ℝ) ≤ (f p : ℝ) + ((p + 1 : ℕ) : ℝ) := by
        change (F (p + 1) (p + 1) : ℝ) ≤ (F p p : ℝ) + ((p + 1 : ℕ) : ℝ)
        exact_mod_cast (increment p hp).2
      have hUpper : delta ≤ 2 := by
        have hScaled : delta * ((p + 1 : ℕ) : ℝ) ≤ 2 * ((p + 1 : ℕ) : ℝ) := by
          rw [hEq]
          linarith only [hIncHigh, rateNonneg p]
        exact le_of_not_gt (fun hn => (not_lt_of_ge hScaled) (mul_lt_mul_of_pos_right hn hp1))
      have hExcept (h8 : p ≠ 8) : 0 ≤ delta := by
        have hScaled : 0 ≤ delta * ((p + 1 : ℕ) : ℝ) := by
          rw [hEq]
          by_cases hp4 : p ≤ 4
          · have hRate : r p ≤ 2 := rateBound 2 p hp0 (by simpa using hp4)
            linarith only [hIncLow, hRate]
          · have hPowers : ∃ k s : ℕ, p = 2 ^ k + s ∧ 0 < s ∧ s < 2 ^ k := by
              by_cases hp8 : p < 8
              · exact ⟨2, p - 4, by norm_num; omega, by omega, by norm_num; omega⟩
              · exact ⟨3, p - 8, by norm_num; omega, by omega, by norm_num; omega⟩
            obtain ⟨k, s, hRewrite, hs0, hs⟩ := hPowers
            have hNat : f p + 2 ≤ f (p + 1) := by
              rw [hRewrite]
              exact stronger k s hs0 hs
            have hAtLeast : (f p : ℝ) + 2 ≤ (f (p + 1) : ℝ) := by
              change (F p p : ℝ) + 2 ≤ (F (p + 1) (p + 1) : ℝ)
              exact_mod_cast hNat
            have hRate : r p ≤ 4 := rateBound 4 p hp0 (by norm_num; omega)
            linarith only [hAtLeast, hRate]
        exact le_of_not_gt (fun hn => (not_lt_of_ge hScaled) (mul_neg_of_neg_of_pos hn hp1))
      have hLower : -(1 / 8 : ℝ) ≤ delta := by
        by_cases h8 : p = 8
        · have hRate : r p ≤ 3 := rateBound 3 p hp0 (by norm_num; omega)
          have hScaled : -(1 / 8 : ℝ) * ((p + 1 : ℕ) : ℝ) ≤ delta * ((p + 1 : ℕ) : ℝ) := by
            rw [hEq, h8]
            norm_num
            rw [h8] at hRate hIncLow
            linarith only [hRate, hIncLow]
          exact le_of_not_gt (fun hn => (not_lt_of_ge hScaled) (mul_lt_mul_of_pos_right hn hp1))
        · exact le_trans (by norm_num) (hExcept h8)
      exact ⟨hLower, hUpper, fun h8 => sub_nonneg.mp (hExcept h8)⟩
    · intro k p hp
      let D : ℕ := 2 ^ k
      have hD : 0 < D := pow_pos (by norm_num) _
      have hpR : 0 < (p : ℝ) := Nat.cast_pos.mpr hp
      have hDReal : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
      have hNatural : 2 * f (p * D) = 2 * D * f p + k * p * D := by
        have h := block p k 0 (Nat.zero_le _)
        change 2 * f (p * D + 0) + 2 * 0 * f p =
          2 * D * f p + k * p * D + 2 * 0 * f (p + 1) + 2 * f 0 at h
        simpa only [add_zero, mul_zero, zero_mul, fZero] using h
      have hReal : 2 * (f (p * D) : ℝ) =
          2 * (D : ℝ) * (f p : ℝ) + (k : ℝ) * (p : ℝ) * (D : ℝ) := by
        change 2 * (F (p * D) (p * D) : ℝ) =
          2 * (D : ℝ) * (F p p : ℝ) + (k : ℝ) * (p : ℝ) * (D : ℝ)
        exact_mod_cast hNatural
      change 2 * (f (p * D) : ℝ) / ((p * D : ℕ) : ℝ) = (k : ℝ) + r p
      rw [Nat.cast_mul]
      apply (div_eq_iff (ne_of_gt (mul_pos hpR hDReal))).mpr
      rw [add_mul, ← mul_assoc (r p) (p : ℝ), rateMul p hp]
      linarith only [hReal]
theorem long_aligned_block_integer_normalization (alpha p D ell : ℕ) (hp : 1 ≤ p) (hD : 1 ≤ D) (hEll : 1 ≤ ell)
        (f : ℕ → ℕ) (c Y U : ℝ) :
        (fun L R : ℕ => ell ≤ L ∨ R ≤ ell →
          (fun (N : ℕ) (H : ℝ) (chi : ℤ) (T : ℕ → ℕ) (A : ℕ → ℝ) =>
            (fun C1 C2 C3 : ℤ =>
              H = 1 / (N : ℝ) ∧
              (∀ j : ℕ, (ell : ℝ) * min 1 (max 0 (2 - (j : ℝ) / (ell : ℝ))) = (T j : ℝ)) ∧
              (ell : ℝ) * ((A L - A R) * Y - (if ell ≤ L then (1 : ℝ) else 0) * H * U) =
                (C1 : ℝ) * (Y / (3 * (N : ℝ) ^ 2)) + (C2 : ℝ) * (c * Y / (N : ℝ) ^ 2) +
                  (C3 : ℝ) * (U / (N : ℝ)))
              ((alpha : ℤ) * (ell : ℤ) * (N : ℤ) + 6 * (ell : ℤ) *
                (((p : ℤ) + 1) ^ 2 * (f L : ℤ) - (p : ℤ) ^ 2 * (f R : ℤ) - (N : ℤ) * chi))
              (2 * ((p : ℤ) ^ 2 * (f R : ℤ) * (T R : ℤ) - ((p : ℤ) + 1) ^ 2 * (f L : ℤ) * (T L : ℤ)))
              (-(ell : ℤ) * chi))
            (p * R) ((1 : ℝ) / (L : ℝ) - 1 / (R : ℝ)) (if ell ≤ L then (1 : ℤ) else 0)
            (fun j => min ell (2 * ell - j))
            (fun j => ((alpha : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (ell : ℝ)))) *
              (2 * (f j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j ell : ℕ) : ℝ)))
          (p * D) ((p + 1) * D) := by
      classical
      let L := p * D
      let R := (p + 1) * D
      let N := p * R
      let v : ℝ := 1 / (N : ℝ)
      let H : ℝ := 1 / (L : ℝ) - 1 / (R : ℝ)
      let chi : ℤ := if ell ≤ L then 1 else 0
      let chiR : ℝ := if ell ≤ L then 1 else 0
      let T (j : ℕ) := min ell (2 * ell - j)
      let tau (j : ℕ) : ℝ := min 1 (max 0 (2 - (j : ℝ) / (ell : ℝ)))
      let A (j : ℕ) : ℝ := ((alpha : ℝ) / 3 + (1 - c * tau j) * (2 * (f j : ℝ) / (j : ℝ))) /
        (j : ℝ) - 2 / ((max j ell : ℕ) : ℝ)
      let C1 : ℤ := (alpha : ℤ) * (ell : ℤ) * (N : ℤ) + 6 * (ell : ℤ) *
        (((p : ℤ) + 1) ^ 2 * (f L : ℤ) - (p : ℤ) ^ 2 * (f R : ℤ) - (N : ℤ) * chi)
      let C2 : ℤ := 2 * ((p : ℤ) ^ 2 * (f R : ℤ) * (T R : ℤ) -
        ((p : ℤ) + 1) ^ 2 * (f L : ℤ) * (T L : ℤ))
      let C3 : ℤ := -(ell : ℤ) * chi
      intro hAlign
      change ell ≤ L ∨ R ≤ ell at hAlign
      change H = v ∧ (∀ j : ℕ, (ell : ℝ) * tau j = (T j : ℝ)) ∧
        (ell : ℝ) * ((A L - A R) * Y - chiR * H * U) =
          (C1 : ℝ) * (Y / (3 * (N : ℝ) ^ 2)) + (C2 : ℝ) * (c * Y / (N : ℝ) ^ 2) + (C3 : ℝ) * (U / (N : ℝ))
      have hL0 : 0 < L := Nat.mul_pos hp hD
      have hLR : L < R := by dsimp only [L, R]; rw [Nat.add_mul, one_mul]; omega
      have hR0 : 0 < R := hL0.trans hLR
      have hN0 : 0 < N := Nat.mul_pos hp hR0
      have hLReal : 0 < (L : ℝ) := by exact_mod_cast hL0
      have hRReal : 0 < (R : ℝ) := by exact_mod_cast hR0
      have hNReal : 0 < (N : ℝ) := by exact_mod_cast hN0
      have hEllReal : 0 < (ell : ℝ) := by exact_mod_cast (show 0 < ell from hEll)
      have hNLeft : N = (p + 1) * L := by dsimp only [N, R, L]; ring
      have hNLeftR : (N : ℝ) = ((p : ℝ) + 1) * (L : ℝ) := by exact_mod_cast hNLeft
      have hNRightR : (N : ℝ) = (p : ℝ) * (R : ℝ) := by dsimp only [N]; push_cast; rfl
      have hRecL : 1 / (L : ℝ) = ((p : ℝ) + 1) * v := by
        change 1 / (L : ℝ) = ((p : ℝ) + 1) * (1 / (N : ℝ))
        rw [← mul_div_assoc, mul_one]
        apply (eq_div_iff_mul_eq (ne_of_gt hNReal)).mpr
        rw [hNLeftR]
        calc
          _ = ((p : ℝ) + 1) * ((1 / (L : ℝ)) * (L : ℝ)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt hLReal), mul_one]
      have hRecR : 1 / (R : ℝ) = (p : ℝ) * v := by
        change 1 / (R : ℝ) = (p : ℝ) * (1 / (N : ℝ))
        rw [← mul_div_assoc, mul_one]
        apply (eq_div_iff_mul_eq (ne_of_gt hNReal)).mpr
        rw [hNRightR]
        calc
          _ = (p : ℝ) * ((1 / (R : ℝ)) * (R : ℝ)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt hRReal), mul_one]
      have hH : H = v := by dsimp only [H]; rw [hRecL, hRecR]; ring
      have hTau (j : ℕ) : (ell : ℝ) * tau j = (T j : ℝ) := by
        dsimp only [tau, T]
        by_cases hj : j ≤ ell
        · have hjR : (j : ℝ) ≤ (ell : ℝ) := by exact_mod_cast hj
          have hRatio : (j : ℝ) / (ell : ℝ) ≤ 1 := (div_le_iff₀ hEllReal).mpr (by simpa using hjR)
          have hOne : 1 ≤ 2 - (j : ℝ) / (ell : ℝ) := by linarith
          have hTop : ell ≤ 2 * ell - j := by omega
          rw [max_eq_right (by linarith), min_eq_left hOne, min_eq_left hTop, mul_one]
        · by_cases hj2 : j ≤ 2 * ell
          · have hjR : (ell : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_not_ge hj)
            have hj2R : (j : ℝ) ≤ 2 * (ell : ℝ) := by exact_mod_cast hj2
            have hLo : 1 ≤ (j : ℝ) / (ell : ℝ) := (le_div_iff₀ hEllReal).mpr (by simpa using hjR)
            have hHi : (j : ℝ) / (ell : ℝ) ≤ 2 := (div_le_iff₀ hEllReal).mpr hj2R
            have hMin : 2 * ell - j ≤ ell := by omega
            rw [max_eq_right (by linarith), min_eq_right (by linarith), min_eq_right hMin, Nat.cast_sub hj2]
            push_cast
            rw [mul_sub, mul_comm (ell : ℝ) ((j : ℝ) / (ell : ℝ)), div_mul_cancel₀ _ (ne_of_gt hEllReal)]
            ring
          · have hj2R : 2 * (ell : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_of_not_ge hj2)
            have hLo : 2 ≤ (j : ℝ) / (ell : ℝ) := (le_div_iff₀ hEllReal).mpr hj2R
            have hZero : 2 * ell - j = 0 := by omega
            rw [max_eq_left (by linarith), min_eq_right zero_le_one, hZero, min_eq_right (Nat.zero_le ell)]
            simp
      have hChi : (chi : ℝ) = chiR := by
        by_cases he : ell ≤ L <;> simp [chi, chiR, he]
      have hMax : 1 / ((max L ell : ℕ) : ℝ) - 1 / ((max R ell : ℕ) : ℝ) = chiR * H := by
        by_cases he : ell ≤ L
        · simp only [max_eq_left he, max_eq_left (he.trans hLR.le), chiR, ite_eq_left he, one_mul, H]
        · have hTop : R ≤ ell := hAlign.resolve_left he
          simp only [max_eq_right (hLR.le.trans hTop), max_eq_right hTop, chiR, ite_eq_right he, zero_mul, sub_self]
      let df : ℝ := ((p : ℝ) + 1) ^ 2 * (f L : ℝ) - (p : ℝ) ^ 2 * (f R : ℝ)
      let dt : ℝ := ((p : ℝ) + 1) ^ 2 * (f L : ℝ) * (T L : ℝ) - (p : ℝ) ^ 2 * (f R : ℝ) * (T R : ℝ)
      have hExpand (j : ℕ) : A j =
          (alpha : ℝ) / 3 * (1 / (j : ℝ)) +
            2 * (f j : ℝ) * (1 - c * tau j) * (1 / (j : ℝ)) ^ 2 - 2 * (1 / ((max j ell : ℕ) : ℝ)) := by
        dsimp only [A]
        ring
      have hDiff : (ell : ℝ) * (A L - A R) =
          (alpha : ℝ) / 3 * (ell : ℝ) * v +
          (2 * (ell : ℝ) * df - 2 * c * dt) * v ^ 2 - 2 * (ell : ℝ) * chiR * v := by
        calc
          _ = (alpha : ℝ) / 3 * (ell : ℝ) * H +
              2 * (f L : ℝ) * ((ell : ℝ) - c * ((ell : ℝ) * tau L)) * (1 / (L : ℝ)) ^ 2 -
              2 * (f R : ℝ) * ((ell : ℝ) - c * ((ell : ℝ) * tau R)) * (1 / (R : ℝ)) ^ 2 -
              2 * (ell : ℝ) * (1 / ((max L ell : ℕ) : ℝ) - 1 / ((max R ell : ℕ) : ℝ)) := by
            rw [hExpand L, hExpand R]
            dsimp only [H]
            ring
          _ = _ := by
            rw [hTau L, hTau R, hMax, hH, hRecL, hRecR]
            dsimp only [df, dt]
            ring
      have hC1 : (C1 : ℝ) = (alpha : ℝ) * (ell : ℝ) * (N : ℝ) + 6 * (ell : ℝ) * (df - (N : ℝ) * chiR) := by
        dsimp only [C1, df]
        push_cast
        rw [hChi]
      have hC2 : (C2 : ℝ) = -2 * dt := by
        dsimp only [C2, dt]
        push_cast
        ring
      have hC3 : (C3 : ℝ) = -(ell : ℝ) * chiR := by
        dsimp only [C3]
        push_cast
        rw [hChi]
      have hInv : (N : ℝ) * v = 1 := by
        change (N : ℝ) * (1 / (N : ℝ)) = 1
        rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt hNReal)]
      have hInvSq : (N : ℝ) * v ^ 2 = v := by rw [pow_two, ← mul_assoc, hInv, one_mul]
      have hDiv (a : ℝ) : a / (N : ℝ) = a * v := by dsimp only [v]; ring
      have hDivSquare (a : ℝ) : a / (N : ℝ) ^ 2 = a * v ^ 2 := by
        rw [pow_two, ← div_div, hDiv, hDiv]
        ring
      have hDivThree (a : ℝ) : a / (3 * (N : ℝ) ^ 2) = a / 3 * v ^ 2 := by
        rw [← div_div, hDivSquare]
      refine ⟨hH, hTau, ?_⟩
      calc
        _ = ((ell : ℝ) * (A L - A R)) * Y - (ell : ℝ) * chiR * H * U := by ring
        _ = ((alpha : ℝ) / 3 * (ell : ℝ) * v +
            (2 * (ell : ℝ) * df - 2 * c * dt) * v ^ 2 - 2 * (ell : ℝ) * chiR * v) * Y -
            (ell : ℝ) * chiR * v * U := by rw [hDiff, hH]
        _ = ((alpha : ℝ) / 3 * (ell : ℝ) * ((N : ℝ) * v ^ 2) +
            (2 * (ell : ℝ) * df - 2 * c * dt) * v ^ 2 - 2 * (ell : ℝ) * chiR * ((N : ℝ) * v ^ 2)) * Y -
            (ell : ℝ) * chiR * v * U := by rw [hInvSq]
        _ = _ := by rw [hC1, hC2, hC3, hDivThree, hDivSquare, hDiv]; ring
theorem long_table_d_stage_three_block_tightening (Y U : ℕ → ℝ) (c h : ℝ)
    (hPair : (c = 15 / 17 ∧ h = 5 / 16) ∨ (c = 10 / 11 ∧ h = 1 / 3))
    (hRange : ∀ q < 9, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
    (hMono : ∀ q < 8, Y q ≤ Y (q + 1))
    (hCuts : ∀ p < 9, (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 9,
        (((if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
          if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3) * Y q -
          (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ))))
    (hLift : ∀ q < 8, ∀ l h₁ a b : ℝ,
      (q = 0 ∧ l ≤ 0 ∧ Y 0 ≤ h₁) ∨ (0 < q ∧ l ≤ Y (q - 1) ∧ Y (q + 1) ≤ h₁) →
      (∀ v e : ℝ, 0 ≤ v → v ≤ 1 / 3 → l ≤ v → v ≤ h₁ → 0 ≤ e →
        (∀ k : ℕ, (2 : ℝ) ^ k * v ≤ 1 →
          min ((k : ℝ) * v) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v) ≤ e) → a * v + b ≤ e) →
      a * Y q + b ≤ U q) :
      1000 * Y 0 ≤ 3 ∧ 1000 * Y 2 ≤ 30 ∧ 1000 * Y 3 ≤ 73 ∧ 1000 * Y 4 ≤ 136 ∧
      1000 * Y 5 ≤ 208 ∧ 1000 * Y 6 ≤ 291 ∧ 6 ≤ 1000 * Y 2 ∧
      29 ≤ 1000 * Y 3 ∧ 65 ≤ 1000 * Y 4 := by
    obtain ⟨u0, u1, u2, u3, u4, u5⟩ :=
      long_table_d_third_affine_defect_improvement Y U c h hPair hRange hMono hCuts hLift
    let V (q : ℕ) : ℝ :=
      if q = 0 then 6 * Y q else if q = 1 then 3 * Y q else
      if q = 2 then (187 / 100) * Y q else if q = 3 then (86 / 100) * Y q + 172 / 10000 else
      if q = 4 then (-18 / 100) * Y q + 709 / 10000 else (-62 / 100) * Y q + 1531 / 10000
    have hV (q : ℕ) (hq : q < 6) : V q ≤ U q := by
      have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [V] using u0
      · simpa [V] using u1
      · simpa [V] using u2
      · simpa [V] using u3
      · simpa [V] using u4
      · simpa [V] using u5
    have hLast := (hRange 8 (by norm_num)).2.1
    have order0 : Y 0 ≤ Y 1 := hMono 0 (by norm_num)
    have order1 : Y 1 ≤ Y 2 := hMono 1 (by norm_num)
    have order7 : Y 7 ≤ Y 8 := hMono 7 (by norm_num)
    have hExpanded := long_table_d_integer_cut_expansion Y U V c h hPair hRange hCuts hV
    clear hPair hRange hMono hCuts hLift hV u0 u1 u2 u3 u4 u5
    rcases hExpanded with ⟨_, rfl, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8⟩ |
      ⟨_, rfl, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8⟩
    · norm_num [V] at cut0 cut1 cut2 cut3 cut4 cut5
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith only [cut0, cut3, cut4, cut5, cut6, cut7, order0, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut3, cut4, cut5, cut6, cut7, order1, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut4, cut5, cut6, cut7, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut5, cut6, cut7, cut8, hLast]
    · norm_num [V] at cut0 cut1 cut2 cut3 cut4 cut5
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith only [cut0, cut2, cut3, cut4, cut5, cut6, cut7, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, hLast]
theorem long_aligned_rate_correction_and_affine_multiplier_chord (F B : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j =
          ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2)
        (hB : ∀ d j : ℕ, B d j = d * j - 2 * F d j)
        (p k s : ℕ) (hp : 1 ≤ p) (hs : s ≤ 2 ^ k) :
        (fun (D L R J : ℕ) (t phi : ℝ) (r : ℕ → ℝ) =>
          2 * t * (1 - t) ≤ phi ∧
          (J : ℝ) * r J = (1 - t) * (L : ℝ) * r L + t * (R : ℝ) * r R - (D : ℝ) * phi ∧
          (∀ a b : ℝ,
            (fun g : ℝ → ℝ =>
              0 ≤ g (J : ℝ) → a * (r R - r L) ≤ 2 * g (J : ℝ) →
              g (J : ℝ) * r J ≤ (1 - t) * g (L : ℝ) * r L + t * g (R : ℝ) * r R)
              (fun x => a + b * x)))
          (2 ^ k) (p * 2 ^ k) ((p + 1) * 2 ^ k) (p * 2 ^ k + s)
          ((s : ℝ) / (2 : ℝ) ^ k) ((B k s : ℝ) / (2 : ℝ) ^ k)
          (fun j => 2 * (F j j : ℝ) / (j : ℝ)) := by
    let D : ℕ := 2 ^ k
    let L : ℕ := p * D
    let R : ℕ := (p + 1) * D
    let J : ℕ := L + s
    let t : ℝ := (s : ℝ) / (2 : ℝ) ^ k
    let phi : ℝ := (B k s : ℝ) / (2 : ℝ) ^ k
    let f (n : ℕ) := F n n
    let r (n : ℕ) : ℝ := 2 * (f n : ℝ) / (n : ℝ)
    change 2 * t * (1 - t) ≤ phi ∧
      (J : ℝ) * r J = (1 - t) * (L : ℝ) * r L + t * (R : ℝ) * r R - (D : ℝ) * phi ∧
      (∀ a b : ℝ, (fun g : ℝ → ℝ =>
        0 ≤ g (J : ℝ) → a * (r R - r L) ≤ 2 * g (J : ℝ) →
        g (J : ℝ) * r J ≤ (1 - t) * g (L : ℝ) * r L + t * g (R : ℝ) * r R)
        (fun x => a + b * x))
    have hD : 0 < D := pow_pos (by norm_num) _
    have hDreal : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
    have hPow : (D : ℝ) = (2 : ℝ) ^ k := by simp [D]
    have hL : 0 < L := Nat.mul_pos hp hD
    have hR : 0 < R := Nat.mul_pos (Nat.succ_pos p) hD
    have hJ : 0 < J := by unfold J; omega
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) (by rw [← hPow]; exact hDreal.le)
    have ht1 : t ≤ 1 := by
      unfold t
      rw [← hPow]
      apply (div_le_iff₀ hDreal).mpr
      simpa only [one_mul] using (Nat.cast_le.mpr hs : (s : ℝ) ≤ (D : ℝ))
    have htD : t * (D : ℝ) = (s : ℝ) := by
      unfold t
      rw [← hPow, div_mul_cancel₀ _ (ne_of_gt hDreal)]
    have hDphi : (D : ℝ) * phi = (B k s : ℝ) := by
      unfold phi
      rw [← hPow, mul_comm, div_mul_cancel₀ _ (ne_of_gt hDreal)]
    have hJLine : (J : ℝ) = (L : ℝ) + t * (D : ℝ) := by rw [htD]; exact Nat.cast_add L s
    have hRLine : (R : ℝ) = (L : ℝ) + (D : ℝ) := by
      unfold R L
      push_cast
      ring
    have hProfile0 : min (2 * min t (1 - t)) (1 - min t (1 - t)) ≤ phi :=
      (long_folded_profile_minorizes_dyadic_boundary F B hF hB).1 0 k s hs
    have hFoldHalf : min t (1 - t) ≤ 1 / 2 := by
      rcases le_total t (1 - t) with h | h
      · rw [min_eq_left h]
        linarith only [h]
      · rw [min_eq_right h]
        linarith only [h]
    have hProfile : 2 * t * (1 - t) ≤ phi := by
      refine le_trans (le_min ?_ ?_) hProfile0
      · rcases le_total t (1 - t) with h | h
        · rw [min_eq_left h]
          nlinarith only [sq_nonneg t]
        · rw [min_eq_right h]
          nlinarith only [sq_nonneg (1 - t)]
      · nlinarith only [sq_nonneg (t - 1 / 2), hFoldHalf]
    have block := (long_aligned_dyadic_block_popcount_identity_and_increment_bounds F hF).1
    have fZero : f 0 = 0 := by simp [f, hF]
    have hRawL (n : ℕ) :
        2 * f (n * D) = 2 * D * f n + k * n * D := by
      have h := block n k 0 (Nat.zero_le _)
      change 2 * f (n * D + 0) + 2 * 0 * f n =
        2 * D * f n + k * n * D + 2 * 0 * f (n + 1) + 2 * f 0 at h
      simpa only [add_zero, mul_zero, zero_mul, fZero] using h
    have hRawJ : 2 * f J + 2 * s * f p =
        2 * D * f p + k * p * D + 2 * s * f (p + 1) + 2 * f s := block p k s hs
    have hLReal : 2 * (f L : ℝ) = 2 * (D : ℝ) * (f p : ℝ) + (k : ℝ) * (p : ℝ) * (D : ℝ) :=
      by exact_mod_cast hRawL p
    have hRReal : 2 * (f R : ℝ) =
        2 * (D : ℝ) * (f (p + 1) : ℝ) + (k : ℝ) * ((p + 1 : ℕ) : ℝ) * (D : ℝ) :=
      by exact_mod_cast hRawL (p + 1)
    have hJReal : 2 * (f J : ℝ) + 2 * (s : ℝ) * (f p : ℝ) =
        2 * (D : ℝ) * (f p : ℝ) + (k : ℝ) * (p : ℝ) * (D : ℝ) +
          2 * (s : ℝ) * (f (p + 1) : ℝ) + 2 * (f s : ℝ) := by exact_mod_cast hRawJ
    have hCube := (long_dyadic_boundary_arithmetic_and_lower_bounds F B hF hB).1 k s hs
    have hBNat : B k s + 2 * f s = k * s := by
      unfold f
      rw [← (long_popcount_prefix_parity_and_cube_split_bound F hF).2.2.2 k s hs, hB]
      exact Nat.sub_add_cancel hCube
    have hBReal : (B k s : ℝ) + 2 * (f s : ℝ) = (k : ℝ) * (s : ℝ) := by exact_mod_cast hBNat
    have hLt : t * (2 * (f L : ℝ)) = 2 * (s : ℝ) * (f p : ℝ) + (k : ℝ) * (p : ℝ) * (s : ℝ) := by
      rw [hLReal]
      calc
        _ = (t * (D : ℝ)) * (2 * (f p : ℝ) + (k : ℝ) * (p : ℝ)) := by ring
        _ = _ := by rw [htD]; ring
    have hRt : t * (2 * (f R : ℝ)) =
        2 * (s : ℝ) * (f (p + 1) : ℝ) + (k : ℝ) * ((p + 1 : ℕ) : ℝ) * (s : ℝ) := by
      rw [hRReal]
      calc
        _ = (t * (D : ℝ)) * (2 * (f (p + 1) : ℝ) + (k : ℝ) * ((p + 1 : ℕ) : ℝ)) := by ring
        _ = _ := by rw [htD]; ring
    have rateMul (n : ℕ) (hn : 0 < n) : (n : ℝ) * r n = 2 * (f n : ℝ) := by
      unfold r
      rw [mul_comm, div_mul_cancel₀ _ (ne_of_gt (Nat.cast_pos.mpr hn))]
    have hRate : (J : ℝ) * r J = (1 - t) * (L : ℝ) * r L + t * (R : ℝ) * r R - (D : ℝ) * phi := by
      rw [rateMul J hJ, mul_assoc (1 - t), rateMul L hL, mul_assoc t, rateMul R hR, hDphi]
      rw [Nat.cast_add, Nat.cast_one] at hRt
      nlinarith only [hJReal, hLReal, hLt, hRt, hBReal]
    refine ⟨hProfile, hRate, ?_⟩
    intro a b hg hCoeff
    let g (x : ℝ) : ℝ := a + b * x
    change 0 ≤ g (J : ℝ) at hg
    change a * (r R - r L) ≤ 2 * g (J : ℝ) at hCoeff
    change g (J : ℝ) * r J ≤ (1 - t) * g (L : ℝ) * r L + t * g (R : ℝ) * r R
    have hLeftGap : (J : ℝ) * g (L : ℝ) - g (J : ℝ) * (L : ℝ) = a * t * (D : ℝ) := by
      unfold g
      rw [hJLine]
      ring
    have hRightGap : (J : ℝ) * g (R : ℝ) - g (J : ℝ) * (R : ℝ) = -(a * (1 - t) * (D : ℝ)) := by
      unfold g
      rw [hJLine, hRLine]
      ring
    have hGap :
        (J : ℝ) * ((1 - t) * g (L : ℝ) * r L + t * g (R : ℝ) * r R - g (J : ℝ) * r J) =
          (D : ℝ) * (g (J : ℝ) * phi - a * t * (1 - t) * (r R - r L)) := by
      calc
        _ = (1 - t) * ((J : ℝ) * g (L : ℝ) - g (J : ℝ) * (L : ℝ)) * r L +
            t * ((J : ℝ) * g (R : ℝ) - g (J : ℝ) * (R : ℝ)) * r R + g (J : ℝ) * ((D : ℝ) * phi) := by
          have h := congrArg (fun x : ℝ => g (J : ℝ) * x) hRate
          nlinarith only [h]
        _ = _ := by rw [hLeftGap, hRightGap]; ring
    have hProd := mul_le_mul_of_nonneg_right hCoeff (mul_nonneg ht0 (sub_nonneg.mpr ht1))
    have hProf := mul_le_mul_of_nonneg_left hProfile hg
    have hNonneg : 0 ≤ g (J : ℝ) * phi - a * t * (1 - t) * (r R - r L) := by
      nlinarith only [hProd, hProf]
    have hScaled : 0 ≤
        (J : ℝ) * ((1 - t) * g (L : ℝ) * r L + t * g (R : ℝ) * r R - g (J : ℝ) * r J) := by
      rw [hGap]
      exact mul_nonneg hDreal.le hNonneg
    exact le_of_not_gt (fun hn => (not_lt_of_ge hScaled)
      (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hJ) (sub_neg.mpr hn)))
theorem long_table_d_fourth_affine_defect_improvement (Y U : ℕ → ℝ) (c h : ℝ)
    (hPair : (c = 15 / 17 ∧ h = 5 / 16) ∨ (c = 10 / 11 ∧ h = 1 / 3))
    (hRange : ∀ q < 9, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
    (hMono : ∀ q < 8, Y q ≤ Y (q + 1))
    (hCuts : ∀ p < 9, (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 9,
        (((if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
          if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3) * Y q -
          (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ))))
    (hLift : ∀ q < 8, ∀ l h₁ a b : ℝ,
      (q = 0 ∧ l ≤ 0 ∧ Y 0 ≤ h₁) ∨ (0 < q ∧ l ≤ Y (q - 1) ∧ Y (q + 1) ≤ h₁) →
      (∀ v e : ℝ, 0 ≤ v → v ≤ 1 / 3 → l ≤ v → v ≤ h₁ → 0 ≤ e →
        (∀ k : ℕ, (2 : ℝ) ^ k * v ≤ 1 →
          min ((k : ℝ) * v) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v) ≤ e) → a * v + b ≤ e) →
      a * Y q + b ≤ U q) :
      (660 / 100) * Y 0 ≤ U 0 ∧ (308 / 100) * Y 1 ≤ U 1 ∧ 2 * Y 2 ≤ U 2 ∧
      (76 / 100) * Y 3 + 290 / 10000 ≤ U 3 ∧
      (-5 / 100) * Y 4 + 927 / 10000 ≤ U 4 ∧ (-71 / 100) * Y 5 + 1756 / 10000 ≤ U 5 := by
    obtain ⟨y0, y2, y3, y4, y5, y6, low2, low3, low4⟩ :=
      long_table_d_stage_three_block_tightening Y U c h hPair hRange hMono hCuts hLift
    have y0' : Y 0 ≤ 3 / 1000 := by linarith only [y0]
    have y2' : Y 2 ≤ 30 / 1000 := by linarith only [y2]
    have y3' : Y 3 ≤ 73 / 1000 := by linarith only [y3]
    have y4' : Y 4 ≤ 136 / 1000 := by linarith only [y4]
    have y5' : Y 5 ≤ 208 / 1000 := by linarith only [y5]
    have y6' : Y 6 ≤ 291 / 1000 := by linarith only [y6]
    have low2' : 6 / 1000 ≤ Y 2 := by linarith only [low2]
    have low3' : 29 / 1000 ≤ Y 3 := by linarith only [low3]
    have low4' : 65 / 1000 ≤ Y 4 := by linarith only [low4]
    have affine_between (a b c d l r v : ℝ) (hl : l ≤ v) (hr : v ≤ r)
        (hLeft : a * l + b ≤ c * l + d) (hRight : a * r + b ≤ c * r + d) : a * v + b ≤ c * v + d := by
      by_cases hs : a ≤ c
      · have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)
        nlinarith only [hLeft, hp]
      · have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hr)
        nlinarith only [hRight, hp]
    have from_envelope (v e l r a b : ℝ) (k : ℕ) (hl : l ≤ v) (hr : v ≤ r)
        (hCap : (2 : ℝ) ^ k * r ≤ 1)
        (hLeft : a * l + b ≤ min ((k : ℝ) * l) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * l))
        (hRight : a * r + b ≤ min ((k : ℝ) * r) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * r))
        (hEnv : ∀ i : ℕ, (2 : ℝ) ^ i * v ≤ 1 →
          min ((i : ℝ) * v) (1 / (2 : ℝ) ^ i + ((i : ℝ) - 3) * v) ≤ e) : a * v + b ≤ e := by
      have hvCap := (mul_le_mul_of_nonneg_left hr (show 0 ≤ (2 : ℝ) ^ k by positivity)).trans hCap
      have h₁ : a * v + b ≤ (k : ℝ) * v := by
        simpa only [add_zero] using affine_between a b (k : ℝ) 0 l r v hl hr
          (by simpa only [add_zero] using hLeft.trans (min_le_left _ _))
          (by simpa only [add_zero] using hRight.trans (min_le_left _ _))
      have h₂ : a * v + b ≤ 1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v := by
        simpa only [add_comm] using affine_between a b ((k : ℝ) - 3) (1 / (2 : ℝ) ^ k) l r v hl hr
          (by simpa only [add_comm] using hLeft.trans (min_le_right _ _))
          (by simpa only [add_comm] using hRight.trans (min_le_right _ _))
      exact (le_min h₁ h₂).trans (hEnv k hvCap)
    have u0 : (660 / 100) * Y 0 + 0 ≤ U 0 := by
      apply hLift 0 (by norm_num) 0 (3 / 1000) (660 / 100) 0 (Or.inl ⟨rfl, le_rfl, y0'⟩)
      intro v e hv0 _ _ hv _ hEnv
      exact from_envelope v e 0 (3 / 1000) (660 / 100) 0 7 hv0 hv
        (by norm_num) (by norm_num) (by norm_num) hEnv
    have u1 : (308 / 100) * Y 1 + 0 ≤ U 1 := by
      apply hLift 1 (by norm_num) 0 (30 / 1000) (308 / 100) 0
        (Or.inr ⟨by norm_num, (hRange 0 (by norm_num)).1, y2'⟩)
      intro v e hv0 _ _ hv _ hEnv
      exact from_envelope v e 0 (30 / 1000) (308 / 100) 0 4 hv0 hv
        (by norm_num) (by norm_num) (by norm_num) hEnv
    have u2 : 2 * Y 2 + 0 ≤ U 2 := by
      apply hLift 2 (by norm_num) 0 (73 / 1000) 2 0
        (Or.inr ⟨by norm_num, (hRange 1 (by norm_num)).1, y3'⟩)
      intro v e hv0 _ _ hv _ hEnv
      exact from_envelope v e 0 (73 / 1000) 2 0 2 hv0 hv
        (by norm_num) (by norm_num) (by norm_num) hEnv
    have u3 : (76 / 100) * Y 3 + 290 / 10000 ≤ U 3 := by
      apply hLift 3 (by norm_num) (6 / 1000) (136 / 1000) (76 / 100) (290 / 10000)
        (Or.inr ⟨by norm_num, low2', y4'⟩)
      intro v e _ _ hvLow hvHigh _ hEnv
      by_cases h6 : v ≤ 1 / 64
      · exact from_envelope v e (6 / 1000) (1 / 64) (76 / 100) (290 / 10000) 6 hvLow h6
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · by_cases h3 : v ≤ 1 / 8
        · exact from_envelope v e (1 / 64) (1 / 8) (76 / 100) (290 / 10000) 3 (le_of_not_ge h6) h3
            (by norm_num) (by norm_num) (by norm_num) hEnv
        · exact from_envelope v e (1 / 8) (136 / 1000) (76 / 100) (290 / 10000) 1 (le_of_not_ge h3) hvHigh
            (by norm_num) (by norm_num) (by norm_num) hEnv
    have u4 : (-5 / 100) * Y 4 + 927 / 10000 ≤ U 4 := by
      apply hLift 4 (by norm_num) (29 / 1000) (208 / 1000) (-5 / 100) (927 / 10000)
        (Or.inr ⟨by norm_num, low3', y5'⟩)
      intro v e _ _ hvLow hvHigh _ hEnv
      by_cases h4 : v ≤ 1 / 16
      · exact from_envelope v e (29 / 1000) (1 / 16) (-5 / 100) (927 / 10000) 4 hvLow h4
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · by_cases h2 : v ≤ 1 / 8
        · exact from_envelope v e (1 / 16) (1 / 8) (-5 / 100) (927 / 10000) 2 (le_of_not_ge h4) h2
            (by norm_num) (by norm_num) (by norm_num) hEnv
        · exact from_envelope v e (1 / 8) (208 / 1000) (-5 / 100) (927 / 10000) 1 (le_of_not_ge h2) hvHigh
            (by norm_num) (by norm_num) (by norm_num) hEnv
    have u5 : (-71 / 100) * Y 5 + 1756 / 10000 ≤ U 5 := by
      apply hLift 5 (by norm_num) (65 / 1000) (291 / 1000) (-71 / 100) (1756 / 10000)
        (Or.inr ⟨by norm_num, low4', y6'⟩)
      intro v e _ _ hvLow _ he hEnv
      by_cases h2 : v ≤ 1 / 4
      · exact from_envelope v e (65 / 1000) (1 / 4) (-71 / 100) (1756 / 10000) 2 hvLow h2
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · linarith only [h2, he]
    exact ⟨by simpa only [add_zero] using u0, by simpa only [add_zero] using u1,
      by simpa only [add_zero] using u2, u3, u4, u5⟩
theorem long_aligned_cut_integer_row_evaluation (alpha n k : ℕ) (hk : k < n) (P p D f : ℕ → ℕ)
        (hFirst : P 0 = 1) (_hLast : P n = 512) (hMono : StrictMonoOn P (Set.Icc 0 n))
        (hBlocks : ∀ q < n, 1 ≤ p q ∧ 1 ≤ D q ∧ P q = p q * D q ∧ P (q + 1) = (p q + 1) * D q)
        (c h S : ℝ) (Y U : ℕ → ℝ) :
        (fun ell : ℕ =>
          (fun (N : ℕ → ℕ) (H : ℕ → ℝ) (chi : ℕ → ℤ) (T : ℕ → ℕ) (A : ℕ → ℝ) (base : ℝ) =>
            (fun C1 C2 C3 : ℕ → ℤ =>
              (fun (X : List ℝ) (row : List ℤ) =>
                row.length = X.length ∧
                (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x) row X).sum =
                  (ell : ℝ) * (base + ∑ q ∈ Finset.range n,
                    ((A (P q) - A (P (q + 1))) * Y q - (if k ≤ q then (1 : ℝ) else 0) * H q * U q)))
                ([base] ++ (List.range n).map (fun q => Y q / (3 * (N q : ℝ) ^ 2)) ++
                  (List.range n).map (fun q => c * Y q / (N q : ℝ) ^ 2) ++
                  (List.range n).map (fun q => U q / (N q : ℝ)))
                ([(ell : ℤ)] ++ (List.range n).map C1 ++ (List.range n).map C2 ++ (List.range n).map C3))
              (fun q => (alpha : ℤ) * (ell : ℤ) * (N q : ℤ) + 6 * (ell : ℤ) *
                (((p q : ℤ) + 1) ^ 2 * (f (P q) : ℤ) - (p q : ℤ) ^ 2 * (f (P (q + 1)) : ℤ) - (N q : ℤ) * chi q))
              (fun q => 2 * ((p q : ℤ) ^ 2 * (f (P (q + 1)) : ℤ) * (T (P (q + 1)) : ℤ) -
                ((p q : ℤ) + 1) ^ 2 * (f (P q) : ℤ) * (T (P q) : ℤ)))
              (fun q => -(ell : ℤ) * chi q))
            (fun q => p q * P (q + 1)) (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ))
            (fun q => if k ≤ q then (1 : ℤ) else 0) (fun j => min ell (2 * ell - j))
            (fun j => ((alpha : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (ell : ℝ)))) *
              (2 * (f j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j ell : ℕ) : ℝ))
            (((alpha : ℝ) / 3 + 7) * h / 512 - S)) (P k) := by
      classical
      let ell := P k
      let N (q : ℕ) := p q * P (q + 1)
      let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
      let chi (q : ℕ) : ℤ := if k ≤ q then 1 else 0
      let T (j : ℕ) := min ell (2 * ell - j)
      let A (j : ℕ) : ℝ := ((alpha : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (ell : ℝ)))) *
        (2 * (f j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j ell : ℕ) : ℝ)
      let base : ℝ := ((alpha : ℝ) / 3 + 7) * h / 512 - S
      let C1 (q : ℕ) : ℤ := (alpha : ℤ) * (ell : ℤ) * (N q : ℤ) + 6 * (ell : ℤ) *
        (((p q : ℤ) + 1) ^ 2 * (f (P q) : ℤ) - (p q : ℤ) ^ 2 * (f (P (q + 1)) : ℤ) - (N q : ℤ) * chi q)
      let C2 (q : ℕ) : ℤ := 2 * ((p q : ℤ) ^ 2 * (f (P (q + 1)) : ℤ) * (T (P (q + 1)) : ℤ) -
        ((p q : ℤ) + 1) ^ 2 * (f (P q) : ℤ) * (T (P q) : ℤ))
      let C3 (q : ℕ) : ℤ := -(ell : ℤ) * chi q
      let x1 (q : ℕ) : ℝ := Y q / (3 * (N q : ℝ) ^ 2)
      let x2 (q : ℕ) : ℝ := c * Y q / (N q : ℝ) ^ 2
      let x3 (q : ℕ) : ℝ := U q / (N q : ℝ)
      let xs1 := (List.range n).map x1
      let xs2 := (List.range n).map x2
      let xs3 := (List.range n).map x3
      let rs1 := (List.range n).map C1
      let rs2 := (List.range n).map C2
      let rs3 := (List.range n).map C3
      let X := [base] ++ xs1 ++ xs2 ++ xs3
      let row := [(ell : ℤ)] ++ rs1 ++ rs2 ++ rs3
      let Eval (X : List ℝ) (row : List ℤ) : ℝ :=
        (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x) row X).sum
      let term (q : ℕ) : ℝ :=
        (A (P q) - A (P (q + 1))) * Y q - (if k ≤ q then (1 : ℝ) else 0) * H q * U q
      change row.length = X.length ∧ Eval X row = (ell : ℝ) * (base + ∑ q ∈ Finset.range n, term q)
      have hStrict {a b : ℕ} (hab : a < b) (hb : b ≤ n) : P a < P b :=
        hMono ⟨Nat.zero_le _, hab.le.trans hb⟩ ⟨Nat.zero_le _, hb⟩ hab
      have hOrder {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : P a ≤ P b := by
        rcases lt_or_eq_of_le hab with h | rfl
        · exact (hStrict h hb).le
        · exact le_rfl
      have hEll : 1 ≤ ell := by
        rw [← hFirst]
        exact hOrder (Nat.zero_le k) hk.le
      have hPoint (q : ℕ) (hq : q < n) : (ell : ℝ) * term q =
          (C1 q : ℝ) * x1 q + (C2 q : ℝ) * x2 q + (C3 q : ℝ) * x3 q := by
        obtain ⟨hp, hD, hLeft, hRight⟩ := hBlocks q hq
        have hIndicator : ell ≤ P q ↔ k ≤ q := by
          constructor
          · intro he
            by_contra! hContra
            exact (not_le_of_gt (hStrict hContra hk.le)) he
          · intro h
            exact hOrder h hq.le
        have hAlign : ell ≤ P q ∨ P (q + 1) ≤ ell := by
          by_cases h : k ≤ q
          · exact Or.inl (hIndicator.mpr h)
          · exact Or.inr (hOrder (by omega : q + 1 ≤ k) hk.le)
        have hLocal := long_aligned_block_integer_normalization alpha (p q) (D q) ell hp hD hEll f c (Y q) (U q)
        rw [← hLeft, ← hRight] at hLocal
        have hEq := (hLocal hAlign).2.2
        simpa only [hIndicator] using hEq
      have hRange (a : ℕ → ℤ) (b : ℕ → ℝ) :
          (∑ q ∈ Finset.range n, (a q : ℝ) * b q) = Eval ((List.range n).map b) ((List.range n).map a) :=
        long_analytic_integer_row_combination_cancellation_and_range_evaluation.2.2.2.2.1 n a b
      have hAppend (X Y : List ℝ) (a b : List ℤ) (ha : a.length = X.length) :
          Eval (X ++ Y) (a ++ b) = Eval X a + Eval Y b :=
        long_analytic_integer_row_combination_cancellation_and_range_evaluation.2.2.2.2.2 X Y a b ha
      have hLen1 : rs1.length = xs1.length := by simp [rs1, xs1]
      have hLen2 : rs2.length = xs2.length := by simp [rs2, xs2]
      refine ⟨by simp [row, X, rs1, rs2, rs3, xs1, xs2, xs3], ?_⟩
      calc
        Eval X row = Eval [base] [(ell : ℤ)] +
            (Eval xs1 rs1 + (Eval xs2 rs2 + Eval xs3 rs3)) := by
          dsimp only [X, row]
          simp only [List.append_assoc]
          rw [hAppend _ _ _ _ rfl, hAppend _ _ _ _ hLen1, hAppend _ _ _ _ hLen2]
        _ = (ell : ℝ) * base + ((∑ q ∈ Finset.range n, (C1 q : ℝ) * x1 q) +
            ((∑ q ∈ Finset.range n, (C2 q : ℝ) * x2 q) + ∑ q ∈ Finset.range n, (C3 q : ℝ) * x3 q)) := by
          change Eval [base] [(ell : ℤ)] + (Eval ((List.range n).map x1) ((List.range n).map C1) +
            (Eval ((List.range n).map x2) ((List.range n).map C2) +
              Eval ((List.range n).map x3) ((List.range n).map C3))) = _
          rw [← hRange C1 x1, ← hRange C2 x2, ← hRange C3 x3]
          simp [Eval]
        _ = (ell : ℝ) * base + ∑ q ∈ Finset.range n, (ell : ℝ) * term q := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro q hq
          simpa only [add_assoc] using (hPoint q (Finset.mem_range.mp hq)).symm
        _ = _ := by rw [← Finset.mul_sum]; ring
theorem long_aligned_reciprocal_chord_for_actual_cut_coefficient (F : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j =
          ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2)
        (a c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
        (ell p k : ℕ) (hEll : 0 < ell) (hp : 1 ≤ p) (h15 : p ≤ 15) (hEight : p = 8 → 2 ^ k ≤ 2) :
        (fun L R : ℕ =>
          (R ≤ ell ∨ (ell ≤ L ∧ R ≤ 2 * ell) ∨ 2 * ell ≤ L) →
          ∀ j : ℕ, L ≤ j → j ≤ R →
            (fun (t : ℝ) (A : ℕ → ℝ) =>
              (j : ℝ) * A j ≤ (1 - t) * (L : ℝ) * A L + t * (R : ℝ) * A R)
              (((j : ℝ) - (L : ℝ)) / ((R : ℝ) - (L : ℝ)))
              (fun i =>
                (a + (1 - c * min 1 (max 0 (2 - (i : ℝ) / (ell : ℝ)))) *
                  (2 * (F i i : ℝ) / (i : ℝ))) / (i : ℝ) - 2 / ((max i ell : ℕ) : ℝ)))
          (p * 2 ^ k) ((p + 1) * 2 ^ k) := by
    intro hSegment j hjL hjR
    let D : ℕ := 2 ^ k
    let L : ℕ := p * D
    let R : ℕ := (p + 1) * D
    let t : ℝ := ((j : ℝ) - (L : ℝ)) / ((R : ℝ) - (L : ℝ))
    let s : ℕ := j - L
    let e : ℝ := ell
    let r (i : ℕ) : ℝ := 2 * (F i i : ℝ) / (i : ℝ)
    let g (x : ℝ) : ℝ := 1 - c * min 1 (max 0 (2 - x / e))
    let cost (i : ℕ) : ℝ := (i : ℝ) / ((max i ell : ℕ) : ℝ)
    let A (i : ℕ) : ℝ := (a + g (i : ℝ) * r i) / (i : ℝ) - 2 / ((max i ell : ℕ) : ℝ)
    change (j : ℝ) * A j ≤ (1 - t) * (L : ℝ) * A L + t * (R : ℝ) * A R
    change L ≤ j at hjL
    change j ≤ R at hjR
    change R ≤ ell ∨ (ell ≤ L ∧ R ≤ 2 * ell) ∨ 2 * ell ≤ L at hSegment
    have hD : 0 < D := pow_pos (by norm_num) _
    have hDr : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
    have hLR : R = L + D := by unfold R L; ring
    have hDen : (R : ℝ) - (L : ℝ) = (D : ℝ) := by rw [hLR, Nat.cast_add]; ring
    by_cases hjEqL : j = L
    · have ht : t = 0 := by unfold t; rw [hjEqL, sub_self, zero_div]
      simp only [hjEqL, ht, sub_zero, one_mul, zero_mul, add_zero, le_rfl]
    by_cases hjEqR : j = R
    · have ht : t = 1 := by unfold t; rw [hjEqR, hDen, div_self (ne_of_gt hDr)]
      simp only [hjEqR, ht, sub_self, one_mul, zero_mul, zero_add, le_rfl]
    have hL0 : 0 < L := Nat.mul_pos hp hD
    have hR0 : 0 < R := Nat.mul_pos (Nat.succ_pos p) hD
    have hj0 : 0 < j := hL0.trans_le hjL
    have he : 0 < e := Nat.cast_pos.mpr hEll
    have hOffset : p * 2 ^ k + s = j := Nat.add_sub_of_le hjL
    have hs : s ≤ 2 ^ k := by change s ≤ D; unfold s; omega
    have ht : t = (s : ℝ) / (2 : ℝ) ^ k := by
      unfold t
      rw [hDen, ← Nat.cast_sub hjL]
      simp [s, D]
    have htD : t * (D : ℝ) = (s : ℝ) := by
      rw [ht]
      have hCast : (D : ℝ) = (2 : ℝ) ^ k := by simp [D]
      rw [← hCast, div_mul_cancel₀ _ (ne_of_gt hDr)]
    have hJLine : (j : ℝ) = (1 - t) * (L : ℝ) + t * (R : ℝ) := by
      have hAdd : j = L + s := hOffset.symm
      rw [hAdd, hLR, Nat.cast_add, Nat.cast_add]
      nlinarith only [htD]
    let B (d n : ℕ) := d * n - 2 * F d n
    have multiplierChord (alpha beta : ℝ) :
        0 ≤ alpha + beta * (j : ℝ) → alpha * (r R - r L) ≤ 2 * (alpha + beta * (j : ℝ)) →
        (alpha + beta * (j : ℝ)) * r j ≤
          (1 - t) * (alpha + beta * (L : ℝ)) * r L + t * (alpha + beta * (R : ℝ)) * r R := by
      have h := (long_aligned_rate_correction_and_affine_multiplier_chord F B hF
        (fun _ _ => rfl) p k s hp hs).2.2 alpha beta
      simpa only [hOffset, ← ht] using h
    obtain ⟨increments, shifts⟩ := long_aligned_endpoint_rate_shifts_and_increment_bounds F hF
    let delta := r R - r L
    have hDeltaEq : delta = r (p + 1) - r p := by
      change r ((p + 1) * 2 ^ k) - r (p * 2 ^ k) = r (p + 1) - r p
      have hR := shifts k (p + 1) (Nat.succ_pos p)
      have hL := shifts k p hp
      change r ((p + 1) * 2 ^ k) = (k : ℝ) + r (p + 1) at hR
      change r (p * 2 ^ k) = (k : ℝ) + r p at hL
      rw [hR, hL]
      ring
    have hDelta : -(1 / 8 : ℝ) ≤ delta ∧ delta ≤ 2 ∧ (p ≠ 8 → 0 ≤ delta) := by
      rw [hDeltaEq]
      obtain ⟨hLow, hHigh, hN⟩ := increments p hp h15
      exact ⟨hLow, hHigh, fun h => sub_nonneg.mpr (hN h)⟩
    have hG0 (x : ℝ) : 0 ≤ g x := by
      have h := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) (max 0 (2 - x / e))) hc0
      unfold g
      linarith only [h, hc1]
    have below (n : ℕ) (hn : n ≤ ell) : g (n : ℝ) = 1 - c := by
      have hnR : (n : ℝ) ≤ e := Nat.cast_le.mpr hn
      have hDiv : (n : ℝ) / e ≤ 1 := (div_le_iff₀ he).mpr (by simpa only [one_mul] using hnR)
      unfold g
      rw [min_eq_left (le_trans (show 1 ≤ 2 - (n : ℝ) / e by linarith) (le_max_right _ _)), mul_one]
    have above (n : ℕ) (hn : 2 * ell ≤ n) : g (n : ℝ) = 1 := by
      have hnR : 2 * e ≤ (n : ℝ) := by
        change 2 * (ell : ℝ) ≤ (n : ℝ)
        exact_mod_cast hn
      have hDiv : 2 ≤ (n : ℝ) / e := (le_div_iff₀ he).mpr hnR
      unfold g
      rw [max_eq_left (show 2 - (n : ℝ) / e ≤ 0 by linarith), min_eq_right zero_le_one, mul_zero, sub_zero]
    have transitionRaw (n : ℕ) (hnLo : ell ≤ n) (hnHi : n ≤ 2 * ell) :
        g (n : ℝ) = 1 - c * (2 - (n : ℝ) / e) := by
      have hLoReal : e ≤ (n : ℝ) := Nat.cast_le.mpr hnLo
      have hHiReal : (n : ℝ) ≤ 2 * e := by
        change (n : ℝ) ≤ 2 * (ell : ℝ)
        exact_mod_cast hnHi
      have hLo : 1 ≤ (n : ℝ) / e := (le_div_iff₀ he).mpr (by simpa only [one_mul] using hLoReal)
      have hHi : (n : ℝ) / e ≤ 2 := (div_le_iff₀ he).mpr hHiReal
      unfold g
      rw [max_eq_right (show 0 ≤ 2 - (n : ℝ) / e by linarith), min_eq_right (show 2 - (n : ℝ) / e ≤ 1 by linarith)]
    have transition (n : ℕ) (hnLo : ell ≤ n) (hnHi : n ≤ 2 * ell) :
        g (n : ℝ) = 1 - 2 * c + c / e * (n : ℝ) := by
      rw [transitionRaw n hnLo hnHi]
      ring
    have gChord (alpha beta : ℝ)
        (hGJ : g (j : ℝ) = alpha + beta * (j : ℝ))
        (hGL : g (L : ℝ) = alpha + beta * (L : ℝ))
        (hGR : g (R : ℝ) = alpha + beta * (R : ℝ))
        (hCoeff : alpha * delta ≤ 2 * g (j : ℝ)) :
        g (j : ℝ) * r j ≤ (1 - t) * g (L : ℝ) * r L + t * g (R : ℝ) * r R := by
      rw [hGJ, hGL, hGR]
      exact multiplierChord alpha beta (hGJ ▸ hG0 (j : ℝ)) (hGJ ▸ hCoeff)
    have gBelow (n : ℕ) (hn : n ≤ ell) : g (n : ℝ) = (1 - c) + 0 * (n : ℝ) := by
      simpa only [zero_mul, add_zero] using below n hn
    have gAbove (n : ℕ) (hn : 2 * ell ≤ n) : g (n : ℝ) = 1 + 0 * (n : ℝ) := by
      simpa only [zero_mul, add_zero] using above n hn
    have costBelow (n : ℕ) (hn : n ≤ ell) : cost n = (n : ℝ) / e := by unfold cost; rw [max_eq_right hn]
    have costAbove (n : ℕ) (hn : ell ≤ n) : cost n = 1 := by
      unfold cost
      rw [max_eq_left hn, div_self (ne_of_gt (Nat.cast_pos.mpr (hEll.trans_le hn)))]
    have scoreMul (n : ℕ) (hn : 0 < n) :
        (n : ℝ) * A n = a + g (n : ℝ) * r n - 2 * cost n := by
      have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      unfold A cost
      calc
        _ = ((n : ℝ) / (n : ℝ)) * (a + g (n : ℝ) * r n) -
            2 * ((n : ℝ) / ((max n ell : ℕ) : ℝ)) := by ring
        _ = _ := by rw [div_self (ne_of_gt hnR), one_mul]
    have finish (hG : g (j : ℝ) * r j ≤ (1 - t) * g (L : ℝ) * r L + t * g (R : ℝ) * r R)
        (hCost : cost j = (1 - t) * cost L + t * cost R) :
        (j : ℝ) * A j ≤ (1 - t) * (L : ℝ) * A L + t * (R : ℝ) * A R := by
      rw [scoreMul j hj0, mul_assoc (1 - t), scoreMul L hL0, mul_assoc t, scoreMul R hR0, hCost]
      nlinarith only [hG]
    rcases hSegment with hBelow | ⟨hMiddleL, hMiddleR⟩ | hAbove
    · have hJbelow := hjR.trans hBelow
      have hLbelow := hjL.trans hJbelow
      have hCoeff : (1 - c) * delta ≤ 2 * g (j : ℝ) := by
        rw [below j hJbelow]
        simpa only [mul_comm] using mul_le_mul_of_nonneg_left hDelta.2.1 (sub_nonneg.mpr hc1)
      apply finish (gChord (1 - c) 0 (gBelow j hJbelow) (gBelow L hLbelow) (gBelow R hBelow) hCoeff)
      rw [costBelow j hJbelow, costBelow L hLbelow, costBelow R hBelow, hJLine]
      ring
    · have hJLo := hMiddleL.trans hjL
      have hJHi := hjR.trans hMiddleR
      have hCoeff : (1 - 2 * c) * delta ≤ 2 * g (j : ℝ) := by
        by_cases hAlpha : 0 ≤ 1 - 2 * c
        · have hAG : 1 - 2 * c ≤ g (j : ℝ) := by
            rw [transition j hJLo hJHi]
            exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hc0 he.le) (Nat.cast_nonneg _))
          exact (mul_le_mul_of_nonneg_left hDelta.2.1 hAlpha).trans (by linarith only [hAG])
        · by_cases hDelta0 : 0 ≤ delta
          · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hAlpha) hDelta0).trans
              (mul_nonneg (by norm_num) (hG0 _))
          · have hp8 : p = 8 := by
              by_contra h
              exact hDelta0 (hDelta.2.2 h)
            have hDle : D ≤ 2 := hEight hp8
            have hD2 : D = 2 := by omega
            have hL16 : L = 16 := by simp [L, hp8, hD2]
            have hR18 : R = 18 := by simp [R, hp8, hD2]
            have hj17 : j = 17 := by omega
            have hEll16 : ell ≤ 16 := by omega
            have he16 : e ≤ 16 := by
              change (ell : ℝ) ≤ (16 : ℝ)
              exact_mod_cast hEll16
            have hLower : (17 / 16 : ℝ) ≤ (j : ℝ) / e := by
              rw [hj17]
              apply (le_div_iff₀ he).mpr
              have hh := mul_le_mul_of_nonneg_left he16 (by norm_num : (0 : ℝ) ≤ 17 / 16)
              norm_num at hh ⊢
              exact hh
            have hJHiReal : (j : ℝ) ≤ 2 * e := by
              change (j : ℝ) ≤ 2 * (ell : ℝ)
              exact_mod_cast hJHi
            have hUpper : (j : ℝ) / e ≤ 2 := (div_le_iff₀ he).mpr hJHiReal
            have hG : (1 / 16 : ℝ) ≤ g (j : ℝ) := by
              rw [transitionRaw j hJLo hJHi]
              have h := mul_le_mul_of_nonneg_right hc1 (sub_nonneg.mpr hUpper)
              linarith only [h, hLower]
            have hMin : -(1 : ℝ) ≤ 1 - 2 * c := by linarith only [hc1]
            have h := mul_le_mul_of_nonpos_right hMin (le_of_not_ge hDelta0)
            linarith only [h, hDelta.1, hG]
      apply finish (gChord (1 - 2 * c) (c / e) (transition j hJLo hJHi)
        (transition L hMiddleL (hjL.trans hJHi)) (transition R (hJLo.trans hjR) hMiddleR) hCoeff)
      rw [costAbove j hJLo, costAbove L hMiddleL, costAbove R (hJLo.trans hjR)]
      ring
    · have hJAbove := hAbove.trans hjL
      have hRAbove := hJAbove.trans hjR
      have hBase : ell ≤ L := by omega
      have hCoeff : 1 * delta ≤ 2 * g (j : ℝ) := by rw [above j hJAbove, one_mul, mul_one]; exact hDelta.2.1
      apply finish (gChord 1 0 (gAbove j hJAbove) (gAbove L hAbove) (gAbove R hRAbove) hCoeff)
      rw [costAbove j (hBase.trans hjL), costAbove L hBase, costAbove R (hBase.trans (hjL.trans hjR))]
      ring
theorem long_grouped_monotone_support_inequality (n m : ℕ) (D Y lo hi : ℕ → ℝ) (P : ℕ → ℕ)
        (hFirst : P 0 = 0) (hLast : P m = n) (hMono : StrictMonoOn P (Set.Icc 0 m))
        (hY : ∀ i : ℕ, i + 1 < n → Y i ≤ Y (i + 1))
        (hBox : ∀ i < n, lo i ≤ Y i ∧ Y i ≤ hi i) :
        (fun s : ℕ → ℝ =>
          (∀ r < m, ∀ t : ℕ, P r < t → t < P (r + 1) →
            max 0 (s r) ≤ ∑ i ∈ Finset.Ico (P r) t, D i) →
          (∑ i ∈ Finset.range n, D i * Y i) ≤
            ∑ r ∈ Finset.range m, (max 0 (s r) * hi (P r) + min 0 (s r) * lo (P (r + 1) - 1)))
          (fun r => ∑ i ∈ Finset.Ico (P r) (P (r + 1)), D i) := by
      classical
      let s (r : ℕ) := ∑ i ∈ Finset.Ico (P r) (P (r + 1)), D i
      let bound (r : ℕ) : ℝ := max 0 (s r) * hi (P r) + min 0 (s r) * lo (P (r + 1) - 1)
      intro hPrefix
      change (∑ i ∈ Finset.range n, D i * Y i) ≤ ∑ r ∈ Finset.range m, bound r
      have hStrict {a b : ℕ} (hab : a < b) (hb : b ≤ m) : P a < P b :=
        hMono ⟨Nat.zero_le _, hab.le.trans hb⟩ ⟨Nat.zero_le _, hb⟩ hab
      have hOrder {a b : ℕ} (hab : a ≤ b) (hb : b ≤ m) : P a ≤ P b := by
        rcases lt_or_eq_of_le hab with h | rfl
        · exact (hStrict h hb).le
        · exact le_rfl
      have hAddTop (f : ℕ → ℝ) (a t : ℕ) (ha : a ≤ t) :
          (∑ i ∈ Finset.Ico a (t + 1), f i) = (∑ i ∈ Finset.Ico a t, f i) + f t := by
        have hSplit : Finset.Ico a (t + 1) = insert t (Finset.Ico a t) := by
          ext i
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hNot : t ∉ Finset.Ico a t := by simp [Finset.mem_Ico]
        rw [hSplit, Finset.sum_insert hNot, add_comm]
      have hRangeSplit (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
          (∑ i ∈ Finset.range b, f i) =
            (∑ i ∈ Finset.range a, f i) + ∑ i ∈ Finset.Ico a b, f i := by
        have hUnion : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
          ext i
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          omega
        have hDisjoint : Disjoint (Finset.range a) (Finset.Ico a b) := by
          apply Finset.disjoint_left.mpr
          intro i hi hj
          exact (not_le_of_gt (Finset.mem_range.mp hi)) (Finset.mem_Ico.mp hj).1
        rw [← hUnion, Finset.sum_union hDisjoint]
      have hBlock (r : ℕ) (hr : r < m) :
          (∑ i ∈ Finset.Ico (P r) (P (r + 1)), D i * Y i) ≤ bound r := by
        let a := P r
        let b := P (r + 1)
        let M := max 0 (s r)
        have hrNext : r + 1 ≤ m := by omega
        have hab : a < b := hStrict (Nat.lt_succ_self r) hrNext
        have hbn : b ≤ n := by
          have h := hOrder hrNext (le_refl m)
          rwa [hLast] at h
        have hPart (t : ℕ) (hat : a < t) (htb : t ≤ b) :
            (∑ i ∈ Finset.Ico a t, D i * Y i) ≤
              (∑ i ∈ Finset.Ico a t, D i) * Y (t - 1) - M * (Y (t - 1) - Y a) := by
          induction t with
          | zero => omega
          | succ t ih =>
            change a < t + 1 at hat
            change t + 1 ≤ b at htb
            rw [hAddTop (fun i => D i * Y i) a t (by omega), hAddTop D a t (by omega), Nat.add_sub_cancel]
            by_cases hEq : t = a
            · subst t
              simp
            · have ha : a < t := by omega
              have hb : t < b := by omega
              have hPrev := ih ha hb.le
              have hPartial : M ≤ ∑ i ∈ Finset.Ico a t, D i := hPrefix r hr t ha hb
              have htSucc : t - 1 + 1 = t := by omega
              have hIncrease : Y (t - 1) ≤ Y t := by
                have h := hY (t - 1) (by omega)
                simpa only [htSucc] using h
              have hProduct := mul_nonneg (sub_nonneg.mpr hPartial) (sub_nonneg.mpr hIncrease)
              nlinarith only [hPrev, hProduct]
        have hSign : s r - M = min 0 (s r) := by
          dsimp only [M]
          rcases le_total 0 (s r) with h | h
          · rw [max_eq_right h, min_eq_left h, sub_self]
          · rw [max_eq_left h, min_eq_right h, sub_zero]
        have hBoxA := (hBox a (by omega)).2
        have hBoxB := (hBox (b - 1) (by omega)).1
        change (∑ i ∈ Finset.Ico a b, D i * Y i) ≤ M * hi a + min 0 (s r) * lo (b - 1)
        calc
          _ ≤ s r * Y (b - 1) - M * (Y (b - 1) - Y a) := hPart b hab le_rfl
          _ = M * Y a + min 0 (s r) * Y (b - 1) := by rw [← hSign]; ring
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hBoxA (le_max_left _ _))
            (mul_le_mul_of_nonpos_left hBoxB (min_le_left _ _))
      have hJoined (k : ℕ) (hk : k ≤ m) :
          (∑ i ∈ Finset.range (P k), D i * Y i) ≤ ∑ r ∈ Finset.range k, bound r := by
        induction k with
        | zero => simp [hFirst]
        | succ k ih =>
          change k + 1 ≤ m at hk
          have hk' : k < m := by omega
          have hEndpoints : P k ≤ P (k + 1) := hOrder (Nat.le_succ k) hk
          rw [hRangeSplit (fun i => D i * Y i) (P k) (P (k + 1)) hEndpoints, Finset.sum_range_succ]
          exact add_le_add (ih hk'.le) (hBlock k hk')
      simpa only [hLast] using hJoined m le_rfl
theorem longcert_a14_grid_slack_and_ratio_precondition (psi : ℕ → ℚ → ℚ) (hpsi0 : ∀ z : ℚ, psi 0 z = min (2 * min z (1 - z)) (1 - min z (1 - z))) (hpsistep : ∀ (d : ℕ) (z : ℚ), psi (d + 1) z = min z (1 - z) + psi d (2 * min z (1 - z)) / 2) : (∀ i ∈ (LongCert.gridNum LongCert.A14.depth LongCert.A14.num LongCert.A14.den).toFinset, (0 : ℚ) ≤ psi LongCert.A14.depth ((i : ℚ) / ((6 * 2 ^ LongCert.A14.depth : ℕ) : ℚ)) - 2 * ((i : ℚ) / ((6 * 2 ^ LongCert.A14.depth : ℕ) : ℚ))) ∧ ((0 : ℚ) ≤ psi LongCert.A14.depth ((LongCert.A14.num : ℚ) / (LongCert.A14.den : ℚ)) - 2 * ((LongCert.A14.num : ℚ) / (LongCert.A14.den : ℚ))) ∧ (∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ (∀ i ∈ (LongCert.gridNum LongCert.A14.depth 11 16).toFinset, 0 < i → c * ((i : ℚ) / ((6 * 2 ^ LongCert.A14.depth : ℕ) : ℚ)) ≤ psi LongCert.A14.depth ((i : ℚ) / ((6 * 2 ^ LongCert.A14.depth : ℕ) : ℚ))) ∧ c * ((11 : ℚ) / 16) ≤ psi LongCert.A14.depth ((11 : ℚ) / 16) ∧ (c = 1 ∨ (∃ i ∈ (LongCert.gridNum LongCert.A14.depth 11 16).toFinset, 0 < i ∧ c * ((i : ℚ) / ((6 * 2 ^ LongCert.A14.depth : ℕ) : ℚ)) = psi LongCert.A14.depth ((i : ℚ) / ((6 * 2 ^ LongCert.A14.depth : ℕ) : ℚ))) ∨ c * ((11 : ℚ) / 16) = psi LongCert.A14.depth ((11 : ℚ) / 16))) := by
    have hd : LongCert.A14.depth = 5 := rfl
    have hn : LongCert.A14.num = 61 := rfl
    have hden : LongCert.A14.den = 192 := rfl
    rw [hd, hn, hden]
    have hpow : (6 * 2 ^ 5 : ℕ) = 192 := by norm_num
    rw [hpow]
    have hcast61 : ((61 : ℕ) : ℚ) = (61 : ℚ) := by norm_num
    have hcast192 : ((192 : ℕ) : ℚ) = (192 : ℚ) := by norm_num
    simp only [hcast61, hcast192]
    have hsym : ∀ (d : ℕ) (z : ℚ), psi d z = psi d (1 - z) := by
      intro d
      induction d with
      | zero =>
          intro z
          rw [hpsi0 z, hpsi0 (1 - z)]
          have hz : (1 : ℚ) - (1 - z) = z := by ring
          rw [hz]
          have hm : min (1 - z) z = min z (1 - z) := min_comm (1 - z) z
          rw [hm]
      | succ d ih =>
          intro z
          rw [hpsistep d z, hpsistep d (1 - z)]
          have hz : (1 : ℚ) - (1 - z) = z := by ring
          rw [hz]
          have hm : min (1 - z) z = min z (1 - z) := min_comm (1 - z) z
          rw [hm]
    have hAB : ∀ d : ℕ,
        (∀ z : ℚ, 0 ≤ z → z ≤ 1 / 3 → 2 * z ≤ psi d z) ∧
        (∀ z : ℚ, 1 / 3 ≤ z → z ≤ 1 / 2 → 1 - z ≤ psi d z) := by
      intro d
      induction d with
      | zero =>
          constructor
          · intro z h0 h1
            rw [hpsi0 z]
            have hmin : min z (1 - z) = z := min_eq_left (by linarith)
            rw [hmin]
            exact le_min (le_refl (2 * z)) (by linarith)
          · intro z h1 h2
            rw [hpsi0 z]
            have hmin : min z (1 - z) = z := min_eq_left (by linarith)
            rw [hmin]
            exact le_min (by linarith) (le_refl (1 - z))
      | succ d ih =>
          have hmid : ∀ y : ℚ, 0 ≤ y → y ≤ 2 / 3 → y ≤ psi d y := by
            intro y hy0 hy2
            by_cases hy1 : y ≤ 1 / 3
            · have h := ih.1 y hy0 hy1
              linarith
            · have hy13 : 1 / 3 ≤ y := le_of_lt (lt_of_not_ge hy1)
              by_cases hyh : y ≤ 1 / 2
              · have h := ih.2 y hy13 hyh
                linarith
              · have hyh' : 1 / 2 ≤ y := le_of_lt (lt_of_not_ge hyh)
                have h := ih.2 (1 - y) (by linarith) (by linarith)
                rw [hsym d y]
                linarith
          constructor
          · intro z h0 h1
            rw [hpsistep d z]
            have hmin : min z (1 - z) = z := min_eq_left (by linarith)
            rw [hmin]
            have h := hmid (2 * z) (by linarith) (by linarith)
            linarith
          · intro z h1 h2
            rw [hpsistep d z]
            have hmin : min z (1 - z) = z := min_eq_left (by linarith)
            rw [hmin]
            have h := ih.1 (1 - 2 * z) (by linarith) (by linarith)
            rw [hsym d (2 * z)]
            linarith
    have hA5 : ∀ z : ℚ, 0 ≤ z → z ≤ 1 / 3 → 2 * z ≤ psi 5 z := (hAB 5).1
    have hB5 : ∀ z : ℚ, 1 / 3 ≤ z → z ≤ 1 / 2 → 1 - z ≤ psi 5 z := (hAB 5).2
    have hratio : ∀ z : ℚ, 0 ≤ z → z ≤ 11 / 16 → ((10 : ℚ) / 11) * z ≤ psi 5 z := by
      intro z hz0 hz11
      by_cases hz13 : z ≤ 1 / 3
      · have h := hA5 z hz0 hz13
        linarith
      · have hz13' : 1 / 3 ≤ z := le_of_lt (lt_of_not_ge hz13)
        by_cases hzh : z ≤ 1 / 2
        · have h := hB5 z hz13' hzh
          linarith
        · have hzh' : 1 / 2 ≤ z := le_of_lt (lt_of_not_ge hzh)
          by_cases hz23 : z ≤ 2 / 3
          · have h := hB5 (1 - z) (by linarith) (by linarith)
            rw [hsym 5 z]
            linarith
          · have hz23' : 2 / 3 ≤ z := le_of_lt (lt_of_not_ge hz23)
            have h := hA5 (1 - z) (by linarith) (by linarith)
            rw [hsym 5 z]
            linarith
    have hEq : ((10 : ℚ) / 11) * ((11 : ℚ) / 16) = psi 5 ((11 : ℚ) / 16) := by
      norm_num [hpsistep, hpsi0, min_def]
    have hgridSlack : ∀ i ∈ (LongCert.gridNum 5 61 192).toFinset,
        0 ≤ psi 5 ((i : ℚ) / 192) - 2 * ((i : ℚ) / 192) := by
      intro i hi
      have hiList : i ∈ LongCert.gridNum 5 61 192 := by simpa using hi
      have hmul : i * 192 < 61 * 192 := by
        have h := hiList
        simp [LongCert.gridNum] at h
        omega
      have hlt : i < 61 := by omega
      have hiq : (i : ℚ) ≤ 61 := by exact_mod_cast Nat.le_of_lt hlt
      have hz0 : (0 : ℚ) ≤ (i : ℚ) / 192 := by
        exact div_nonneg (by exact_mod_cast Nat.zero_le i) (by norm_num)
      have hzle : (i : ℚ) / 192 ≤ 61 / 192 :=
        div_le_div_of_nonneg_right hiq (by norm_num)
      have hz13 : (i : ℚ) / 192 ≤ 1 / 3 := by
        have hconst : (61 : ℚ) / 192 ≤ 1 / 3 := by norm_num
        linarith
      have h := hA5 ((i : ℚ) / 192) hz0 hz13
      linarith
    have hEndSlack : 0 ≤ psi 5 ((61 : ℚ) / 192) - 2 * ((61 : ℚ) / 192) := by
      have h := hA5 ((61 : ℚ) / 192) (by norm_num) (by norm_num)
      linarith
    have hratioGrid : ∀ i ∈ (LongCert.gridNum 5 11 16).toFinset, 0 < i →
        ((10 : ℚ) / 11) * ((i : ℚ) / 192) ≤ psi 5 ((i : ℚ) / 192) := by
      intro i hi hpos
      have hz0 : (0 : ℚ) ≤ (i : ℚ) / 192 := by
        exact div_nonneg (by exact_mod_cast Nat.zero_le i) (by norm_num)
      have hiList : i ∈ LongCert.gridNum 5 11 16 := by simpa using hi
      have hmul : i * 16 < 11 * 192 := by
        have h := hiList
        simp [LongCert.gridNum] at h
        omega
      have hlt : i < 132 := by omega
      have hiq : (i : ℚ) ≤ 132 := by exact_mod_cast Nat.le_of_lt hlt
      have hdiv : (i : ℚ) / 192 ≤ 132 / 192 :=
        div_le_div_of_nonneg_right hiq (by norm_num)
      have hconst : (132 : ℚ) / 192 = 11 / 16 := by norm_num
      have hzle : (i : ℚ) / 192 ≤ 11 / 16 := by linarith
      exact hratio ((i : ℚ) / 192) hz0 hzle
    have hEndRatio : ((10 : ℚ) / 11) * ((11 : ℚ) / 16) ≤ psi 5 ((11 : ℚ) / 16) := by
      have h := hratio ((11 : ℚ) / 16) (by norm_num) (by norm_num)
      exact h
    exact And.intro hgridSlack (And.intro hEndSlack (Exists.intro ((10 : ℚ) / 11) (And.intro (by norm_num) (And.intro (by norm_num) (And.intro hratioGrid (And.intro hEndRatio (Or.inr (Or.inr hEq))))))))
theorem longcert_a03_grid_ratio_and_boundary_slack_exact (profile : ℕ → ℚ → ℚ) (hprofile0 : ∀ z : ℚ, profile 0 z = min (2 * min z (1 - z)) (1 - min z (1 - z))) (hprofilestep : ∀ (d : ℕ) (z : ℚ), profile (d + 1) z = min z (1 - z) + profile d (2 * min z (1 - z)) / 2) : LongCert.gridNum LongCert.A03.depth LongCert.A03.num LongCert.A03.den = [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18] ∧ (∀ m : ℕ, m ∈ (LongCert.gridNum LongCert.A03.depth LongCert.A03.num LongCert.A03.den ++ [20]) → 0 ≤ profile LongCert.A03.depth ((m : ℚ) / ((6 : ℚ) * (2 : ℚ) ^ LongCert.A03.depth)) - 2 * ((m : ℚ) / ((6 : ℚ) * (2 : ℚ) ^ LongCert.A03.depth))) ∧ (∀ m : ℕ, m ∈ (LongCert.gridNum LongCert.A03.depth 13 16 ++ [78]) → ((8 : ℚ) / 13) * ((m : ℚ) / ((6 : ℚ) * (2 : ℚ) ^ LongCert.A03.depth)) ≤ profile LongCert.A03.depth ((m : ℚ) / ((6 : ℚ) * (2 : ℚ) ^ LongCert.A03.depth))) ∧ profile LongCert.A03.depth ((3 : ℚ) / 16) = (1 : ℚ) / 2 := by
    have hdepth : LongCert.A03.depth = 4 := rfl
    have hnum : LongCert.A03.num = 5 := rfl
    have hden : LongCert.A03.den = 24 := rfl
    have hgrid : LongCert.gridNum LongCert.A03.depth LongCert.A03.num LongCert.A03.den = [0, 2, 3, 4, 6, 8, 9, 10, 12, 14, 15, 16, 18] := by
      rfl
    have hD : ((6 : ℚ) * (2 : ℚ) ^ LongCert.A03.depth) = 96 := by
      rw [hdepth]
      norm_num
    have hnonneg : ∀ (d : ℕ) (z : ℚ), 0 ≤ z → z ≤ 1 → 0 ≤ profile d z := by
      intro d
      induction d with
      | zero =>
          intro z hz0 hz1
          rw [hprofile0 z]
          have hm0 : 0 ≤ min z (1 - z) := le_min hz0 (by linarith)
          have hmle : min z (1 - z) ≤ 1 := le_trans (min_le_left z (1 - z)) hz1
          have h2 : 0 ≤ 2 * min z (1 - z) := by linarith
          have h1 : 0 ≤ 1 - min z (1 - z) := by linarith
          exact le_min h2 h1
      | succ d ih =>
          intro z hz0 hz1
          rw [hprofilestep d z]
          have hm0 : 0 ≤ min z (1 - z) := le_min hz0 (by linarith)
          have hml : min z (1 - z) ≤ z := min_le_left z (1 - z)
          have hmr : min z (1 - z) ≤ 1 - z := min_le_right z (1 - z)
          have harg0 : 0 ≤ 2 * min z (1 - z) := by linarith
          have harg1 : 2 * min z (1 - z) ≤ 1 := by linarith
          have hp := ih (2 * min z (1 - z)) harg0 harg1
          linarith
    have hge_half : ∀ (d : ℕ) (z : ℚ), 0 ≤ z → z ≤ (1 : ℚ) / 2 → z ≤ profile d z := by
      intro d
      induction d with
      | zero =>
          intro z hz0 hz1
          rw [hprofile0 z]
          have hm : min z (1 - z) = z := min_eq_left (by linarith)
          rw [hm]
          exact le_min (by linarith) (by linarith)
      | succ d ih =>
          intro z hz0 hz1
          rw [hprofilestep d z]
          have hm : min z (1 - z) = z := min_eq_left (by linarith)
          rw [hm]
          have hp := hnonneg d (2 * z) (by linarith) (by linarith)
          linarith
    have hF3 : ∀ u : ℚ, (3 : ℚ) / 8 ≤ u → u ≤ (1 : ℚ) / 2 → 1 - u ≤ profile 3 u := by
      intro u hu0 hu1
      rw [hprofilestep 2 u]
      have hm : min u (1 - u) = u := min_eq_left (by linarith)
      rw [hm]
      rw [hprofilestep 1 (2 * u)]
      have hm2 : min (2 * u) (1 - 2 * u) = 1 - 2 * u := min_eq_right (by linarith)
      rw [hm2]
      have hp := hge_half 1 (2 * (1 - 2 * u)) (by linarith) (by linarith)
      linarith
    have hF4mid : ∀ x : ℚ, (3 : ℚ) / 16 ≤ x → x ≤ (1 : ℚ) / 2 → (1 : ℚ) / 2 ≤ profile 4 x := by
      intro x hx0 hx1
      rw [hprofilestep 3 x]
      have hmx : min x (1 - x) = x := min_eq_left (by linarith)
      rw [hmx]
      by_cases hx : x ≤ (1 : ℚ) / 4
      · have hp := hF3 (2 * x) (by linarith) (by linarith)
        linarith
      · have hxgt : (1 : ℚ) / 4 < x := lt_of_not_ge hx
        rw [hprofilestep 2 (2 * x)]
        have hm2 : min (2 * x) (1 - 2 * x) = 1 - 2 * x := min_eq_right (by linarith)
        rw [hm2]
        have hp := hnonneg 2 (2 * (1 - 2 * x)) (by linarith) (by linarith)
        linarith
    have hslack_all : ∀ z : ℚ, 0 ≤ z → z ≤ (5 : ℚ) / 24 → 2 * z ≤ profile 4 z := by
      intro z hz0 hz1
      rw [hprofilestep 3 z]
      have hmz : min z (1 - z) = z := min_eq_left (by linarith)
      rw [hmz]
      have hp := hge_half 3 (2 * z) (by linarith) (by linarith)
      linarith
    have hsym : ∀ (d : ℕ) (z : ℚ), profile d (1 - z) = profile d z := by
      intro d
      induction d with
      | zero =>
          intro z
          rw [hprofile0 (1 - z), hprofile0 z]
          have hm : min (1 - z) (1 - (1 - z)) = min z (1 - z) := by
            rw [show (1 : ℚ) - (1 - z) = z by ring, min_comm]
          rw [hm]
      | succ d ih =>
          intro z
          rw [hprofilestep d (1 - z), hprofilestep d z]
          have hm : min (1 - z) (1 - (1 - z)) = min z (1 - z) := by
            rw [show (1 : ℚ) - (1 - z) = z by ring, min_comm]
          rw [hm]
    have hratio_all : ∀ z : ℚ, 0 ≤ z → z ≤ (13 : ℚ) / 16 → ((8 : ℚ) / 13) * z ≤ profile 4 z := by
      intro z hz0 hz1
      by_cases hz : z ≤ (1 : ℚ) / 2
      · have hp := hge_half 4 z hz0 hz
        have hcoef : ((8 : ℚ) / 13) * z ≤ z := by linarith [hz0]
        linarith
      · have hzgt : (1 : ℚ) / 2 < z := lt_of_not_ge hz
        have hmid := hF4mid (1 - z) (by linarith) (by linarith)
        have heq : profile 4 z = profile 4 (1 - z) := by
          have h := hsym 4 (1 - z)
          rw [show (1 : ℚ) - (1 - z) = z by ring] at h
          exact h
        rw [heq]
        have hcoef : ((8 : ℚ) / 13) * z ≤ (1 : ℚ) / 2 := by linarith [hz1]
        linarith
    have hz16 : profile 4 ((3 : ℚ) / 16) = (1 : ℚ) / 2 := by
      rw [hprofilestep 3 ((3 : ℚ) / 16)]
      have hm1 : min ((3 : ℚ) / 16) (1 - (3 : ℚ) / 16) = (3 : ℚ) / 16 := by
        apply min_eq_left
        norm_num
      rw [hm1]
      rw [show (2 : ℚ) * ((3 : ℚ) / 16) = (3 : ℚ) / 8 by norm_num]
      rw [hprofilestep 2 ((3 : ℚ) / 8)]
      have hm2 : min ((3 : ℚ) / 8) (1 - (3 : ℚ) / 8) = (3 : ℚ) / 8 := by
        apply min_eq_left
        norm_num
      rw [hm2]
      rw [show (2 : ℚ) * ((3 : ℚ) / 8) = (3 : ℚ) / 4 by norm_num]
      rw [hprofilestep 1 ((3 : ℚ) / 4)]
      have hm3 : min ((3 : ℚ) / 4) (1 - (3 : ℚ) / 4) = (1 : ℚ) / 4 := by
        rw [show (1 : ℚ) - (3 : ℚ) / 4 = (1 : ℚ) / 4 by norm_num]
        apply min_eq_right
        norm_num
      rw [hm3]
      rw [show (2 : ℚ) * ((1 : ℚ) / 4) = (1 : ℚ) / 2 by norm_num]
      rw [hprofilestep 0 ((1 : ℚ) / 2)]
      have hm4 : min ((1 : ℚ) / 2) (1 - (1 : ℚ) / 2) = (1 : ℚ) / 2 := by
        rw [show (1 : ℚ) - (1 : ℚ) / 2 = (1 : ℚ) / 2 by norm_num]
        apply min_eq_left
        norm_num
      rw [hm4]
      rw [show (2 : ℚ) * ((1 : ℚ) / 2) = (1 : ℚ) by norm_num]
      rw [hprofile0 (1 : ℚ)]
      have hm5 : min (1 : ℚ) (1 - 1) = (0 : ℚ) := by
        rw [show (1 : ℚ) - 1 = (0 : ℚ) by norm_num]
        apply min_eq_right
        norm_num
      rw [hm5]
      rw [show (2 : ℚ) * (0 : ℚ) = (0 : ℚ) by norm_num]
      rw [show (1 : ℚ) - (0 : ℚ) = (1 : ℚ) by norm_num]
      rw [show min (0 : ℚ) (1 : ℚ) = (0 : ℚ) by
        apply min_eq_left
        norm_num]
      norm_num
    have hgrid_bound : ∀ (q h den m : ℕ), m ∈ LongCert.gridNum q h den → m * den < h * (6 * 2 ^ q) := by
      intro q h den m hm
      simp only [LongCert.gridNum] at hm
      rw [List.mem_filter] at hm
      simp at hm
      tauto
    refine ⟨hgrid, ?_, ?_, ?_⟩
    · intro m hm
      rw [List.mem_append] at hm
      have hm20 : m ≤ 20 := by
        rcases hm with hm | hm
        · have hlt := hgrid_bound LongCert.A03.depth LongCert.A03.num LongCert.A03.den m hm
          rw [hdepth, hnum, hden] at hlt
          norm_num at hlt
          omega
        · rw [List.mem_singleton] at hm
          omega
      have hmq : (m : ℚ) ≤ 20 := by exact_mod_cast hm20
      have hmq0 : (0 : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.zero_le m
      have hz0 : 0 ≤ (m : ℚ) / 96 := by linarith
      have hz1 : (m : ℚ) / 96 ≤ (5 : ℚ) / 24 := by linarith
      have hp := hslack_all ((m : ℚ) / 96) hz0 hz1
      rw [hD, hdepth]
      linarith [hp]
    · intro m hm
      rw [List.mem_append] at hm
      have hm78 : m ≤ 78 := by
        rcases hm with hm | hm
        · have hlt := hgrid_bound LongCert.A03.depth 13 16 m hm
          rw [hdepth] at hlt
          norm_num at hlt
          omega
        · rw [List.mem_singleton] at hm
          omega
      have hmq : (m : ℚ) ≤ 78 := by exact_mod_cast hm78
      have hmq0 : (0 : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.zero_le m
      have hz0 : 0 ≤ (m : ℚ) / 96 := by linarith
      have hz1 : (m : ℚ) / 96 ≤ (13 : ℚ) / 16 := by linarith
      have hp := hratio_all ((m : ℚ) / 96) hz0 hz1
      rw [hD, hdepth]
      exact hp
    · rw [hdepth]
      exact hz16
theorem longcert_a15_first_left_leaf_cut_evidence (F : ℕ → ℕ → ℕ) (hF : ∀ d j : ℕ, F d j = ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2) : ∃ (cuts : Finset ℕ) (weight : ℕ → ℝ) (M : ℝ) (lower upper : Fin 24 → ℕ) (r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 : LongCert.Tree), LongCert.A15.num = 31 ∧ LongCert.A15.den = 96 ∧ LongCert.A15.depth = 5 ∧ LongCert.A15.height = 24 ∧ LongCert.A15.tree = LongCert.Tree.node 1 3 (LongCert.Tree.node 2 8 (LongCert.Tree.node 3 7 (LongCert.Tree.node 4 15 (LongCert.Tree.node 5 10 (LongCert.Tree.node 2 3 (LongCert.Tree.node 6 11 (LongCert.Tree.node 7 8 (LongCert.Tree.node 8 19 (LongCert.Tree.node 3 3 (LongCert.Tree.node 9 18 (LongCert.Tree.node 10 19 (LongCert.Tree.node 12 19 (LongCert.Tree.node 4 7 (LongCert.Tree.leaf [(1, 1833517), (2, 296049), (4, 979790), (8, 1299754), (16, 2391910), (28, 2661332), (32, 537647)]) r14) r13) r12) r11) r10) r9) r8) r7) r6) r5) r4) r3) r2) r1 ∧ cuts = ({1, 2, 4, 8, 16, 28, 32} : Finset ℕ) ∧ weight 1 = (1833517 : ℝ) / (9999999 : ℝ) ∧ weight 2 = (296049 : ℝ) / (9999999 : ℝ) ∧ weight 4 = (979790 : ℝ) / (9999999 : ℝ) ∧ weight 8 = (1299754 : ℝ) / (9999999 : ℝ) ∧ weight 16 = (2391910 : ℝ) / (9999999 : ℝ) ∧ weight 28 = (2661332 : ℝ) / (9999999 : ℝ) ∧ weight 32 = (537647 : ℝ) / (9999999 : ℝ) ∧ (∀ l : ℕ, l ∉ cuts → weight l = 0) ∧ (∀ l : ℕ, l ∈ cuts → 1 ≤ l ∧ l ≤ 512 ∧ 0 ≤ weight l) ∧ (∑ l ∈ cuts, weight l) = 1 ∧ (∀ i : Fin 24, lower i = 0) ∧ (∀ i : Fin 24, upper i = if i.val < 12 then ([3, 3, 3, 7, 8, 8, 8, 18, 18, 19, 19, 19] : List ℕ).getD i.val 41 else 41) ∧ (M = (25 : ℝ) / 1536 ∨ (∃ j : ℕ, 25 ≤ j ∧ j ≤ 512 ∧ M = ∑ l ∈ cuts, weight l * (((4 : ℝ) / 3 + (1 - ((123 : ℝ) / 131) * min (1 : ℝ) (max (0 : ℝ) (2 - (j : ℝ) / (l : ℝ)))) * (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)))) ∧ (25 : ℝ) / 1536 ≤ M ∧ (∀ j : ℕ, 24 < j → j ≤ 512 → (∑ l ∈ cuts, weight l * (((4 : ℝ) / 3 + (1 - ((123 : ℝ) / 131) * min (1 : ℝ) (max (0 : ℝ) (2 - (j : ℝ) / (l : ℝ)))) * (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))) ≤ M) := by
    classical
    let cuts : Finset ℕ := ({1, 2, 4, 8, 16, 28, 32} : Finset ℕ)
    let weight : ℕ → ℝ := fun l =>
      if l = 1 then (1833517 : ℝ) / 9999999
      else if l = 2 then (296049 : ℝ) / 9999999
      else if l = 4 then (979790 : ℝ) / 9999999
      else if l = 8 then (1299754 : ℝ) / 9999999
      else if l = 16 then (2391910 : ℝ) / 9999999
      else if l = 28 then (2661332 : ℝ) / 9999999
      else if l = 32 then (537647 : ℝ) / 9999999
      else 0
    let A : ℕ → ℝ := fun j =>
      ∑ l ∈ cuts, weight l *
        (((4 : ℝ) / 3 + (1 - ((123 : ℝ) / 131) * min (1 : ℝ) (max (0 : ℝ) (2 - (j : ℝ) / (l : ℝ)))) * (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
    let r1 : LongCert.Tree := LongCert.Tree.leaf [(1, 8148148), (4, 1851852)]
    let r2 : LongCert.Tree := LongCert.Tree.leaf [(1, 1833517), (2, 4552953), (3, 2852787), (4, 760743)]
    let r3 : LongCert.Tree :=
      LongCert.Tree.node 2 4
        (LongCert.Tree.node 4 13
          (LongCert.Tree.node 2 1
            (LongCert.Tree.leaf [(1, 1602564), (2, 341801), (3, 3896950), (6, 1825648), (8, 2333037)])
            (LongCert.Tree.leaf [(1, 1833517), (2, 1922811), (3, 2084987), (6, 1825648), (8, 2333037)]))
          (LongCert.Tree.leaf [(1, 1833517), (3, 5168499), (6, 2286304), (8, 711680)]))
        (LongCert.Tree.node 4 21
          (LongCert.Tree.leaf [(1, 1833517), (2, 2443876), (3, 2852941), (6, 1508729), (8, 1360938)])
          (LongCert.Tree.leaf [(1, 1833517), (2, 749236), (3, 3613531), (4, 3803717)]))
    let r4 : LongCert.Tree :=
      LongCert.Tree.node 1 1
        (LongCert.Tree.node 2 3
          (LongCert.Tree.leaf [(1, 1602564), (3, 702590), (4, 4933629), (7, 2761217)])
          (LongCert.Tree.node 2 5
            (LongCert.Tree.leaf [(1, 1602564), (2, 894595), (4, 3716030), (5, 1922990), (7, 1863821)])
            (LongCert.Tree.leaf [(1, 1602564), (2, 1306786), (3, 3405821), (4, 923612), (7, 2761217)])))
        (LongCert.Tree.leaf [(1, 4044624), (4, 1813552), (5, 2958446), (8, 1183379)])
    let r5 : LongCert.Tree :=
      LongCert.Tree.node 2 3
        (LongCert.Tree.node 4 11
          (LongCert.Tree.node 3 3
            (LongCert.Tree.leaf [(1, 1833517), (2, 296049), (4, 1707334), (5, 1059387), (8, 3305510), (16, 1798203)])
            (LongCert.Tree.leaf [(1, 1833517), (2, 428804), (3, 748175), (4, 911230), (5, 660521), (7, 3475635), (12, 1545004), (15, 397115)]))
          (LongCert.Tree.leaf [(1, 1833517), (2, 390348), (3, 50485), (4, 2844214), (6, 2218835), (8, 2662602)]))
        (LongCert.Tree.node 1 1
          (LongCert.Tree.leaf [(1, 1602564), (2, 1747823), (4, 1102479), (5, 2611132), (8, 2936002)])
          (LongCert.Tree.leaf [(1, 6308243), (5, 2208334), (8, 1483424)]))
    let r6 : LongCert.Tree :=
      LongCert.Tree.node 6 13
        (LongCert.Tree.node 7 13
          (LongCert.Tree.node 8 26
            (LongCert.Tree.leaf [(1, 1833517), (2, 3278424), (8, 2736666), (16, 2151394)])
            (LongCert.Tree.leaf [(1, 1833517), (2, 1066212), (8, 7100271)]))
          (LongCert.Tree.leaf [(1, 1833517), (2, 1703309), (6, 1159862), (7, 3220584), (8, 20541), (12, 108876), (14, 1953312)]))
        (LongCert.Tree.leaf [(1, 1833517), (2, 1605782), (4, 758552), (6, 3805943), (7, 668024), (12, 1328182)])
    let r7 : LongCert.Tree := LongCert.Tree.leaf [(1, 1833517), (2, 428804), (3, 4597), (4, 118074), (6, 3280846), (8, 731866), (12, 2350445), (16, 1251851)]
    let r8 : LongCert.Tree :=
      LongCert.Tree.node 3 3
        (LongCert.Tree.node 8 20
          (LongCert.Tree.leaf [(1, 1833517), (2, 296049), (4, 1254483), (7, 1754862), (8, 1277759), (16, 3583330)])
          (LongCert.Tree.leaf [(1, 1833517), (2, 296049), (4, 879974), (6, 131525), (7, 718588), (8, 4047917), (16, 2092430)]))
        (LongCert.Tree.node 1 1
          (LongCert.Tree.node 8 25
            (LongCert.Tree.leaf [(1, 1602564), (2, 609919), (3, 1446927), (6, 367442), (7, 480238), (8, 2413931), (16, 3078979)])
            (LongCert.Tree.leaf [(1, 1602564), (2, 609919), (3, 518818), (7, 2007361), (8, 5261338)]))
          (LongCert.Tree.leaf [(1, 7633243), (8, 2366757)]))
    let r9 : LongCert.Tree := LongCert.Tree.leaf [(1, 1833517), (2, 428804), (3, 4597), (4, 254949), (8, 4399155), (16, 3078979)]
    let r10 : LongCert.Tree := LongCert.Tree.leaf [(1, 1833517), (2, 428804), (3, 1851958), (6, 426650), (8, 1913162), (9, 150583), (16, 3395326)]
    let r11 : LongCert.Tree := LongCert.Tree.leaf [(1, 1833517), (3, 888147), (4, 497164), (8, 2172992), (9, 1968351), (16, 2639829)]
    let r12 : LongCert.Tree := LongCert.Tree.leaf [(1, 1833517), (2, 296049), (4, 1089262), (8, 1666012), (10, 2894331), (16, 2220830)]
    let r13 : LongCert.Tree := LongCert.Tree.leaf [(1, 1833517), (2, 296049), (4, 1089262), (8, 1493523), (12, 3066820), (16, 2220830)]
    let r14 : LongCert.Tree := LongCert.Tree.leaf [(1, 1833517), (3, 888147), (4, 3027162), (8, 611201), (12, 291201), (13, 11316), (15, 2775226), (16, 562231)]
    let lower : Fin 24 → ℕ := fun i => 0
    let upper : Fin 24 → ℕ := fun i =>
      if i.val < 12 then ([3, 3, 3, 7, 8, 8, 8, 18, 18, 19, 19, 19] : List ℕ).getD i.val 41 else 41
    have hnon : (Finset.Icc 25 512).Nonempty := by
      exact ⟨25, by simp⟩
    obtain ⟨j0, hj0mem, hmax⟩ := Finset.exists_max_image (Finset.Icc 25 512) A hnon
    have hj0pair : 25 ≤ j0 ∧ j0 ≤ 512 := by
      simpa using hj0mem
    let base : ℝ := (25 : ℝ) / 1536
    let M : ℝ := max base (A j0)
    use cuts, weight, M, lower, upper, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · rfl
    constructor
    · norm_num [weight]
    constructor
    · norm_num [weight]
    constructor
    · norm_num [weight]
    constructor
    · norm_num [weight]
    constructor
    · norm_num [weight]
    constructor
    · norm_num [weight]
    constructor
    · norm_num [weight]
    constructor
    · intro l hl
      simp [cuts] at hl
      simp_all [weight]
    constructor
    · intro l hl
      have hl' : l = 1 ∨ l = 2 ∨ l = 4 ∨ l = 8 ∨ l = 16 ∨ l = 28 ∨ l = 32 := by
        simpa [cuts] using hl
      rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight]
    constructor
    · simp [cuts, weight, Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty] <;> norm_num
    constructor
    · intro i
      rfl
    constructor
    · intro i
      rfl
    constructor
    · rcases le_total base (A j0) with h | h
      · right
        apply Exists.intro j0
        have hMeq : M = A j0 := max_eq_right h
        exact ⟨hj0pair.1, ⟨hj0pair.2, hMeq⟩⟩
      · left
        change M = base
        exact max_eq_left h
    constructor
    · change base ≤ M
      exact le_max_left base (A j0)
    · intro j hj1 hj2
      have h25 : 25 ≤ j := Nat.succ_le_of_lt hj1
      have hjmem : j ∈ Finset.Icc 25 512 := Finset.mem_Icc.mpr ⟨h25, hj2⟩
      have hle : A j ≤ A j0 := hmax j hjmem
      have hleM : A j ≤ M := le_trans hle (le_max_right base (A j0))
      change A j ≤ M
      exact hleM
theorem long_table_d_stage_four_block_tightening (Y U : ℕ → ℝ) (c h : ℝ)
    (hPair : (c = 15 / 17 ∧ h = 5 / 16) ∨ (c = 10 / 11 ∧ h = 1 / 3))
    (hRange : ∀ q < 9, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
    (hMono : ∀ q < 8, Y q ≤ Y (q + 1))
    (hCuts : ∀ p < 9, (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 9,
        (((if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
          if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3) * Y q -
          (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ))))
    (hLift : ∀ q < 8, ∀ l h₁ a b : ℝ,
      (q = 0 ∧ l ≤ 0 ∧ Y 0 ≤ h₁) ∨ (0 < q ∧ l ≤ Y (q - 1) ∧ Y (q + 1) ≤ h₁) →
      (∀ v e : ℝ, 0 ≤ v → v ≤ 1 / 3 → l ≤ v → v ≤ h₁ → 0 ≤ e →
        (∀ k : ℕ, (2 : ℝ) ^ k * v ≤ 1 →
          min ((k : ℝ) * v) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v) ≤ e) → a * v + b ≤ e) →
      a * Y q + b ≤ U q) :
      c = 15 / 17 ∧ h = 5 / 16 ∧
      1000 * Y 0 ≤ 2 ∧ 1000 * Y 2 ≤ 23 ∧ 1000 * Y 3 ≤ 57 ∧ 1000 * Y 4 ≤ 109 ∧
      1000 * Y 5 ≤ 177 ∧ 1000 * Y 6 ≤ 254 ∧ 1 ≤ 1000 * Y 1 ∧ 13 ≤ 1000 * Y 2 ∧
      42 ≤ 1000 * Y 3 ∧ 84 ≤ 1000 * Y 4 := by
    obtain ⟨u0, u1, u2, u3, u4, u5⟩ :=
      long_table_d_fourth_affine_defect_improvement Y U c h hPair hRange hMono hCuts hLift
    let V (q : ℕ) : ℝ :=
      if q = 0 then (660 / 100) * Y q else if q = 1 then (308 / 100) * Y q else
      if q = 2 then 2 * Y q else if q = 3 then (76 / 100) * Y q + 290 / 10000 else
      if q = 4 then (-5 / 100) * Y q + 927 / 10000 else (-71 / 100) * Y q + 1756 / 10000
    have hV (q : ℕ) (hq : q < 6) : V q ≤ U q := by
      have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [V] using u0
      · simpa [V] using u1
      · simpa [V] using u2
      · simpa [V] using u3
      · simpa [V] using u4
      · simpa [V] using u5
    have hLast := (hRange 8 (by norm_num)).2.1
    have order0 : Y 0 ≤ Y 1 := hMono 0 (by norm_num)
    have order7 : Y 7 ≤ Y 8 := hMono 7 (by norm_num)
    have hExpanded := long_table_d_integer_cut_expansion Y U V c h hPair hRange hCuts hV
    clear hPair hRange hMono hCuts hLift hV u0 u1 u2 u3 u4 u5
    rcases hExpanded with ⟨hc, hh, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8⟩ |
      ⟨_, hh, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, _⟩
    · rw [hh] at hLast
      norm_num [V] at cut0 cut1 cut2 cut3 cut4 cut5
      refine ⟨hc, hh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · linarith only [cut0, cut3, cut4, cut5, cut6, cut7, order0, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, order7, hLast]
      · linarith only [cut2, cut3, cut4, cut5, cut6, cut7, order0, order7, hLast]
      · linarith only [cut0, cut1, cut3, cut4, cut5, cut6, cut7, order7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, hLast]
      · linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, hLast]
    · rw [hh] at hLast
      norm_num [V] at cut0 cut1 cut2 cut3 cut4 cut5
      exfalso
      linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, order7, hLast]
theorem long_actual_aligned_knot_analytical_cut_aggregate (F : ℕ → ℕ → ℕ)
        (hF : ∀ d j : ℕ, F d j =
          ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2)
        (T p n : ℕ) (hT : 512 ≤ T) (hp : p < n) (P : ℕ → ℕ)
        (hFirst : P 0 = 1) (hLast : P n = 512) (hMono : StrictMonoOn P (Set.Icc 0 n))
        (hDouble : ∃ r ≤ n, P r = 2 * P p)
        (hAligned : ∀ q < n, ∃ i k : ℕ, 1 ≤ i ∧ i ≤ 15 ∧ (i = 8 → 2 ^ k ≤ 2) ∧
          P q = i * 2 ^ k ∧ P (q + 1) = (i + 1) * 2 ^ k)
        (a c h : ℝ) (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
        (x u : ℕ → ℝ) (hx : ∀ r < T, 0 ≤ x r) (hu : ∀ j : ℕ, 1 ≤ j → j ≤ T → 0 ≤ u j)
        (hMass : (∑ r ∈ Finset.range T, x r) ≤ h) :
        (fun (A z H : ℕ → ℝ) =>
          (fun w : ℕ → ℕ → ℝ =>
            (fun Y U : ℕ → ℝ =>
              (∑ r ∈ Finset.range T,
                (A (r + 1) * x r - (if P p ≤ r + 1 then
                  1 / ((((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1))) else 0) * u (r + 1))) ≤
              (a + 7) * h / 512 + ∑ q ∈ Finset.range n,
                ((A (P q) - A (P (q + 1))) * Y q - (if p ≤ q then (1 : ℝ) else 0) * H q * U q))
              (fun q => ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * z j)
              (fun q => ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * u j))
            (fun q j => (1 / ((j : ℝ) * ((j : ℝ) + 1))) / H q))
          (fun j => (a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (P p : ℝ)))) *
            (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j (P p) : ℕ) : ℝ))
          (fun j => ∑ r ∈ Finset.range j, x r)
          (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)) := by
    classical
    let rate (j : ℕ) : ℝ := 2 * (F j j : ℝ) / (j : ℝ)
    let tau (l j : ℕ) : ℝ := min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))
    let coeff (l j : ℕ) : ℝ :=
      (a + (1 - c * tau l j) * rate j) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let A (j : ℕ) : ℝ := coeff (P p) j
    let z (j : ℕ) : ℝ := ∑ r ∈ Finset.range j, x r
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    let w (q j : ℕ) : ℝ := (1 / ((j : ℝ) * ((j : ℝ) + 1))) / H q
    let Y (q : ℕ) : ℝ := ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * z j
    let U (q : ℕ) : ℝ := ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * u j
    let M : ℝ := (a + 7) / 512
    have mono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : P i ≤ P j := by
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact (hMono ⟨Nat.zero_le i, hlt.le.trans hj⟩ ⟨Nat.zero_le j, hj⟩ hlt).le
      · exact le_rfl
    obtain ⟨r, hr, hR⟩ := hDouble
    have hCutPositive : 0 < P p := by
      have h := mono 0 p (Nat.zero_le p) hp.le
      rw [hFirst] at h
      omega
    have hCutSmall : 2 * P p ≤ 512 := by rw [← hR, ← hLast]; exact mono r n hr le_rfl
    have hCut512 : P p ≤ 512 := by omega
    have hA512 : A 512 = M := by
      have hCutR : (2 : ℝ) * (P p : ℝ) ≤ 512 := by exact_mod_cast hCutSmall
      have hPos : 0 < (P p : ℝ) := Nat.cast_pos.mpr hCutPositive
      have hDiv : 2 ≤ (512 : ℝ) / (P p : ℝ) := (le_div_iff₀ hPos).mpr hCutR
      have hTau : tau (P p) 512 = 0 := by
        change min 1 (max 0 (2 - (512 : ℝ) / (P p : ℝ))) = 0
        rw [max_eq_left (show 2 - (512 : ℝ) / (P p : ℝ) ≤ 0 by linarith), min_eq_right zero_le_one]
      have hRate : rate 512 = (9 : ℝ) := (long_dyadic_popcount_and_truncated_coefficient_chord F hF 9).1
      unfold A coeff
      rw [hTau, hRate, max_eq_left hCut512]
      unfold M
      push_cast
      ring
    have hM : 0 ≤ M := div_nonneg (by linarith) (by norm_num)
    have hIndices (l : ℕ) (hl : l ∈ ({P p} : Finset ℕ)) : 1 ≤ l ∧ l ≤ 512 := by
      rw [Finset.mem_singleton.mp hl]
      exact ⟨hCutPositive, hCut512⟩
    have hFinite (s : ℕ) (hs : 511 < s) (hs' : s ≤ 512) :
        (∑ l ∈ ({P p} : Finset ℕ), (1 : ℝ) * coeff l s) ≤ M := by
      have he : s = 512 := by omega
      rw [he, Finset.sum_singleton, one_mul]
      exact hA512.le
    have hTail (j : ℕ) (hj : 512 ≤ j) (hjT : j ≤ T) : A j ≤ A 512 := by
      have hBound : (∑ l ∈ ({P p} : Finset ℕ), (1 : ℝ) * coeff l j) ≤ M :=
        long_real_mixture_coefficient_tail_cap_from_bit_sums F hF ({P p} : Finset ℕ)
          (fun _ => 1) a c M 511 ha hc0 hc1 hM (by norm_num) hIndices (fun _ _ => by norm_num)
          (by simp) le_rfl hFinite j (by omega)
      rw [Finset.sum_singleton, one_mul] at hBound
      exact hBound.trans_eq hA512.symm
    have hChord (q : ℕ) (hq : q < n) (j : ℕ) (hj : j ∈ Finset.Ico (P q) (P (q + 1))) :
        (fun t : ℝ => (j : ℝ) * A j ≤ (1 - t) * (P q : ℝ) * A (P q) +
          t * (P (q + 1) : ℝ) * A (P (q + 1)))
          (((j : ℝ) - (P q : ℝ)) / ((P (q + 1) : ℝ) - (P q : ℝ))) := by
      obtain ⟨i, k, hi, hi15, hEight, hL, hR'⟩ := hAligned q hq
      have hqn : q + 1 ≤ n := Nat.succ_le_of_lt hq
      have hSegment : P (q + 1) ≤ P p ∨ (P p ≤ P q ∧ P (q + 1) ≤ 2 * P p) ∨ 2 * P p ≤ P q := by
        by_cases hqp : q < p
        · exact Or.inl (mono (q + 1) p (Nat.succ_le_of_lt hqp) hp.le)
        by_cases hqr : q < r
        · exact Or.inr (Or.inl ⟨mono p q (le_of_not_gt hqp) hq.le,
            (mono (q + 1) r (Nat.succ_le_of_lt hqr) hr).trans_eq hR⟩)
        · exact Or.inr (Or.inr (hR.symm.le.trans (mono r q (le_of_not_gt hqr) hq.le)))
      obtain ⟨hjLo, hjHi⟩ := Finset.mem_Ico.mp hj
      rw [hL, hR'] at hSegment ⊢
      rw [hL] at hjLo
      rw [hR'] at hjHi
      exact long_aligned_reciprocal_chord_for_actual_cut_coefficient
        F hF a c hc0 hc1 (P p) i k hCutPositive hi hi15 hEight hSegment j hjLo hjHi.le
    have hAggregate :
        (∑ r ∈ Finset.range T, (A (r + 1) * x r -
          (if P p ≤ r + 1 then 1 / (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + 1)) else 0) * u (r + 1))) ≤
          A 512 * z T + ∑ q ∈ Finset.range n,
            ((A (P q) - A (P (q + 1))) * Y q - (if p ≤ q then (1 : ℝ) else 0) * H q * U q) :=
      long_integer_knot_aggregate_cut_interpolation T p n hT hp P hFirst hLast hMono x A u hx hu hTail hChord
    have hCap : A 512 * z T ≤ (a + 7) * h / 512 := by
      rw [hA512]
      calc
        _ ≤ M * h := mul_le_mul_of_nonneg_left hMass hM
        _ = _ := by unfold M; ring
    exact hAggregate.trans (add_le_add hCap le_rfl)
theorem long_integer_grouped_monotone_support_with_shift (n m A B : ℕ) (hA : 0 < A) (hB : 0 < B) (d l r : ℕ → ℤ) (Y : ℕ → ℝ) (P : ℕ → ℕ)
        (hFirst : P 0 = 0) (hLast : P m = n) (hMono : StrictMonoOn P (Set.Icc 0 m))
        (hY : ∀ i : ℕ, i + 1 < n → Y i ≤ Y (i + 1))
        (hBox : ∀ i < n, (l i : ℝ) / (B : ℝ) ≤ Y i ∧ Y i ≤ (r i : ℝ) / (B : ℝ)) :
        (fun s : ℕ → ℤ =>
          (∀ j < m, ∀ t : ℕ, P j < t → t < P (j + 1) →
            max 0 (s j) ≤ ∑ i ∈ Finset.Ico (P j) t, d i) →
          (fun (R : ℤ) (V : ℝ) =>
            (A : ℝ) * (B : ℝ) * V ≤ (R : ℝ) ∧
            ∀ C : ℤ, C + R ≤ 0 → (C : ℝ) / ((A : ℝ) * (B : ℝ)) + V ≤ 0)
            (∑ j ∈ Finset.range m, (max 0 (s j) * r (P j) + min 0 (s j) * l (P (j + 1) - 1)))
            (∑ i ∈ Finset.range n, ((d i : ℝ) / (A : ℝ)) * Y i))
          (fun j => ∑ i ∈ Finset.Ico (P j) (P (j + 1)), d i) := by
      classical
      let s (j : ℕ) := ∑ i ∈ Finset.Ico (P j) (P (j + 1)), d i
      let R : ℤ := ∑ j ∈ Finset.range m, (max 0 (s j) * r (P j) + min 0 (s j) * l (P (j + 1) - 1))
      let V : ℝ := ∑ i ∈ Finset.range n, ((d i : ℝ) / (A : ℝ)) * Y i
      let Yscaled (i : ℕ) : ℝ := (B : ℝ) * Y i
      intro hPrefix
      change (A : ℝ) * (B : ℝ) * V ≤ (R : ℝ) ∧
        ∀ C : ℤ, C + R ≤ 0 → (C : ℝ) / ((A : ℝ) * (B : ℝ)) + V ≤ 0
      have hAPos : 0 < (A : ℝ) := by exact_mod_cast hA
      have hBPos : 0 < (B : ℝ) := by exact_mod_cast hB
      have hAB : 0 < (A : ℝ) * (B : ℝ) := mul_pos hAPos hBPos
      have hCastSum (K : Finset ℕ) (f : ℕ → ℤ) :
          ((∑ i ∈ K, f i : ℤ) : ℝ) = ∑ i ∈ K, (f i : ℝ) := by
        induction K using Finset.induction_on with
        | empty => simp
        | insert i K hi ih => simp only [Finset.sum_insert hi, Int.cast_add, ih]
      have hCastMax (a : ℤ) : ((max 0 a : ℤ) : ℝ) = max 0 (a : ℝ) := by
        rcases le_total 0 a with ha | ha
        · have haR : 0 ≤ (a : ℝ) := by exact_mod_cast ha
          rw [max_eq_right ha, max_eq_right haR]
        · have haR : (a : ℝ) ≤ 0 := by exact_mod_cast ha
          simp only [max_eq_left ha, max_eq_left haR, Int.cast_zero]
      have hCastMin (a : ℤ) : ((min 0 a : ℤ) : ℝ) = min 0 (a : ℝ) := by
        rcases le_total 0 a with ha | ha
        · have haR : 0 ≤ (a : ℝ) := by exact_mod_cast ha
          simp only [min_eq_left ha, min_eq_left haR, Int.cast_zero]
        · have haR : (a : ℝ) ≤ 0 := by exact_mod_cast ha
          rw [min_eq_right ha, min_eq_right haR]
      have hYscaled (i : ℕ) (hi : i + 1 < n) : Yscaled i ≤ Yscaled (i + 1) :=
        mul_le_mul_of_nonneg_left (hY i hi) hBPos.le
      have hBoxScaled (i : ℕ) (hi : i < n) : (l i : ℝ) ≤ Yscaled i ∧ Yscaled i ≤ (r i : ℝ) := by
        constructor
        · simpa only [Yscaled, mul_comm (B : ℝ)] using (div_le_iff₀ hBPos).mp (hBox i hi).1
        · simpa only [Yscaled, mul_comm (B : ℝ)] using (le_div_iff₀ hBPos).mp (hBox i hi).2
      have hPrefixR (j : ℕ) (hj : j < m) (t : ℕ) (htLo : P j < t) (htHi : t < P (j + 1)) :
          max 0 (∑ i ∈ Finset.Ico (P j) (P (j + 1)), (d i : ℝ)) ≤
            ∑ i ∈ Finset.Ico (P j) t, (d i : ℝ) := by
        have hInt : max 0 (s j) ≤ ∑ i ∈ Finset.Ico (P j) t, d i := hPrefix j hj t htLo htHi
        have hReal : ((max 0 (s j) : ℤ) : ℝ) ≤ ((∑ i ∈ Finset.Ico (P j) t, d i : ℤ) : ℝ) := by
          exact_mod_cast hInt
        simpa only [hCastMax, s, hCastSum] using hReal
      have hRealBound := long_grouped_monotone_support_inequality n m (fun i => (d i : ℝ)) Yscaled
        (fun i => (l i : ℝ)) (fun i => (r i : ℝ)) P hFirst hLast hMono hYscaled hBoxScaled hPrefixR
      have hCastBound : (R : ℝ) = ∑ j ∈ Finset.range m,
          (max 0 (∑ i ∈ Finset.Ico (P j) (P (j + 1)), (d i : ℝ)) * (r (P j) : ℝ) +
            min 0 (∑ i ∈ Finset.Ico (P j) (P (j + 1)), (d i : ℝ)) * (l (P (j + 1) - 1) : ℝ)) := by
        simp only [R, hCastSum, Int.cast_add, Int.cast_mul, hCastMax, hCastMin, s]
      have hScaledSum : (A : ℝ) * (B : ℝ) * V = ∑ i ∈ Finset.range n, (d i : ℝ) * Yscaled i := by
        dsimp only [V]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = (((d i : ℝ) / (A : ℝ)) * (A : ℝ)) * Yscaled i := by dsimp only [Yscaled]; ring
          _ = _ := by rw [div_mul_cancel₀ _ (ne_of_gt hAPos)]
      have hFinal : (A : ℝ) * (B : ℝ) * V ≤ (R : ℝ) := by
        rw [hScaledSum, hCastBound]
        exact hRealBound
      refine ⟨hFinal, ?_⟩
      intro C hC
      have hCReal : (C : ℝ) + (R : ℝ) ≤ 0 := by exact_mod_cast hC
      have hShift : ((A : ℝ) * (B : ℝ)) * ((C : ℝ) / ((A : ℝ) * (B : ℝ)) + V) ≤ 0 := calc
        _ = (C : ℝ) + (A : ℝ) * (B : ℝ) * V := by
          rw [mul_add, mul_comm ((A : ℝ) * (B : ℝ)) ((C : ℝ) / ((A : ℝ) * (B : ℝ))),
            div_mul_cancel₀ _ (ne_of_gt hAB)]
        _ ≤ (C : ℝ) + (R : ℝ) := add_le_add le_rfl hFinal
        _ ≤ 0 := hCReal
      apply le_of_not_gt
      intro hPos
      exact (not_lt_of_ge hShift) (mul_pos hAB hPos)
theorem longcert_a09_depth5_ratio_tightness_witness (profile : ℕ → ℚ → ℚ) (hprofile0 : ∀ z : ℚ, profile 0 z = min (2 * min z (1 - z)) (1 - min z (1 - z))) (hprofilestep : ∀ (d : ℕ) (z : ℚ), profile (d + 1) z = min z (1 - z) + profile d (2 * min z (1 - z)) / 2) : ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ (∀ i ∈ (LongCert.gridNum 5 143 192).toFinset, 0 < i → c * ((i : ℚ) / 192) ≤ profile 5 ((i : ℚ) / 192)) ∧ c * ((143 : ℚ) / 192) ≤ profile 5 ((143 : ℚ) / 192) ∧ (c = 1 ∨ (∃ i ∈ (LongCert.gridNum 5 143 192).toFinset, 0 < i ∧ c * ((i : ℚ) / 192) = profile 5 ((i : ℚ) / 192)) ∨ c * ((143 : ℚ) / 192) = profile 5 ((143 : ℚ) / 192)) := by
    have hnonneg : ∀ (d : ℕ) (z : ℚ), 0 ≤ z → z ≤ 1 → 0 ≤ profile d z := by
      intro d
      induction d with
      | zero =>
        intro z hz0 hz1
        rw [hprofile0 z]
        have hx0 : 0 ≤ min z (1 - z) := le_min hz0 (by linarith)
        have hx1 : min z (1 - z) ≤ 1 := le_trans (min_le_left z (1 - z)) hz1
        exact le_min (by linarith) (by linarith)
      | succ d ih =>
        intro z hz0 hz1
        rw [hprofilestep d z]
        have hx0 : 0 ≤ min z (1 - z) := le_min hz0 (by linarith)
        have hxle : min z (1 - z) ≤ 1 / 2 := by
          have h1 := min_le_left z (1 - z)
          have h2 := min_le_right z (1 - z)
          linarith
        have hp := ih (2 * min z (1 - z)) (by linarith) (by linarith)
        linarith
    have hpos : ∀ (d : ℕ) (z : ℚ), 0 < z → z < 1 → 0 < profile d z := by
      intro d
      induction d with
      | zero =>
        intro z hz0 hz1
        rw [hprofile0 z]
        have hx0 : 0 < min z (1 - z) := lt_min hz0 (by linarith)
        have hxu : min z (1 - z) < 1 := lt_of_le_of_lt (min_le_left z (1 - z)) hz1
        exact lt_min (by linarith) (by linarith)
      | succ d ih =>
        intro z hz0 hz1
        rw [hprofilestep d z]
        have hx0 : 0 < min z (1 - z) := lt_min hz0 (by linarith)
        have hxle : min z (1 - z) ≤ 1 / 2 := by
          have h1 := min_le_left z (1 - z)
          have h2 := min_le_right z (1 - z)
          linarith
        have hp : 0 ≤ profile d (2 * min z (1 - z)) :=
          hnonneg d (2 * min z (1 - z)) (by linarith) (by linarith)
        linarith
    let T : Finset ℕ := ((LongCert.gridNum 5 143 192).toFinset).filter (fun i => 0 < i)
    let ratio : ℕ → ℚ := fun i => profile 5 ((i : ℚ) / 192) / ((i : ℚ) / 192)
    let rEnd : ℚ := profile 5 ((143 : ℚ) / 192) / ((143 : ℚ) / 192)
    let R : Finset ℚ := insert rEnd (T.image ratio)
    have hratio_pos : ∀ i ∈ T, 0 < ratio i := by
      intro i hi
      have hi_pos : 0 < i := (Finset.mem_filter.mp hi).2
      have hi_grid : i ∈ (LongCert.gridNum 5 143 192).toFinset :=
        (Finset.mem_filter.mp hi).1
      have hi_lt192 : i < 192 := by
        have h := hi_grid
        simp [LongCert.gridNum] at h
        exact h.1
      have hz0 : (0 : ℚ) < (i : ℚ) / 192 := by
        apply div_pos
        · exact_mod_cast hi_pos
        · norm_num
      have hz1 : (i : ℚ) / 192 < 1 := by
        have hiq : (i : ℚ) < 192 := by exact_mod_cast hi_lt192
        linarith
      change 0 < profile 5 ((i : ℚ) / 192) / ((i : ℚ) / 192)
      apply div_pos
      · exact hpos 5 ((i : ℚ) / 192) hz0 hz1
      · exact hz0
    have hrEnd_pos : 0 < rEnd := by
      change 0 < profile 5 ((143 : ℚ) / 192) / ((143 : ℚ) / 192)
      apply div_pos
      · exact hpos 5 ((143 : ℚ) / 192) (by norm_num) (by norm_num)
      · norm_num
    have hRpos : ∀ r ∈ R, 0 < r := by
      intro r hr
      have h' : r ∈ insert rEnd (T.image ratio) := by simpa [R] using hr
      rcases Finset.mem_insert.mp h' with hEq | hmem
      · rw [hEq]
        exact hrEnd_pos
      · rcases Finset.mem_image.mp hmem with ⟨i, hiT, hEq⟩
        rw [← hEq]
        exact hratio_pos i hiT
    have hrEnd_in : rEnd ∈ R := by simp [R]
    have hRnon : R.Nonempty := ⟨rEnd, hrEnd_in⟩
    let m : ℚ := R.min' hRnon
    have hm_mem : m ∈ R := Finset.min'_mem R hRnon
    have hm_pos : 0 < m := hRpos m hm_mem
    let c : ℚ := min 1 m
    have hzEnd0 : (0 : ℚ) < (143 : ℚ) / 192 := by norm_num
    have hcancel_end :
        rEnd * ((143 : ℚ) / 192) = profile 5 ((143 : ℚ) / 192) := by
      change (profile 5 ((143 : ℚ) / 192) / ((143 : ℚ) / 192)) *
          ((143 : ℚ) / 192) = profile 5 ((143 : ℚ) / 192)
      exact div_mul_cancel₀ _ (ne_of_gt hzEnd0)
    apply Exists.intro c
    apply And.intro
    · change 0 < min 1 m
      exact lt_min (by norm_num) hm_pos
    · apply And.intro
      · change min 1 m ≤ 1
        exact min_le_left 1 m
      · apply And.intro
        · intro i hi hi_pos
          have hiT : i ∈ T := by
            dsimp [T]
            exact Finset.mem_filter.mpr ⟨hi, hi_pos⟩
          have hr_in : ratio i ∈ R := by
            have hmem_img : ratio i ∈ T.image ratio :=
              Finset.mem_image.mpr ⟨i, hiT, rfl⟩
            dsimp [R]
            exact Finset.mem_insert_of_mem hmem_img
          have hmle : m ≤ ratio i := Finset.min'_le R (ratio i) hr_in
          have hcle : c ≤ ratio i := le_trans (min_le_right 1 m) hmle
          have hz0 : (0 : ℚ) < (i : ℚ) / 192 := by
            apply div_pos
            · exact_mod_cast hi_pos
            · norm_num
          have hmul := mul_le_mul_of_nonneg_right hcle (le_of_lt hz0)
          have hcancel :
              ratio i * ((i : ℚ) / 192) = profile 5 ((i : ℚ) / 192) := by
            change (profile 5 ((i : ℚ) / 192) / ((i : ℚ) / 192)) *
                ((i : ℚ) / 192) = profile 5 ((i : ℚ) / 192)
            exact div_mul_cancel₀ _ (ne_of_gt hz0)
          rw [hcancel] at hmul
          exact hmul
        · apply And.intro
          · have hmend : m ≤ rEnd := Finset.min'_le R rEnd hrEnd_in
            have hcend : c ≤ rEnd := le_trans (min_le_right 1 m) hmend
            have hmul := mul_le_mul_of_nonneg_right hcend (le_of_lt hzEnd0)
            rw [hcancel_end] at hmul
            exact hmul
          · rcases le_total (1 : ℚ) m with h1m | hm1
            · left
              dsimp [c]
              exact min_eq_left h1m
            · right
              have hcm : c = m := by
                dsimp [c]
                exact min_eq_right hm1
              have hm_mem' : m ∈ insert rEnd (T.image ratio) := by
                simpa [R] using hm_mem
              rcases Finset.mem_insert.mp hm_mem' with hm_eq | hm_img
              · right
                rw [hcm, hm_eq]
                exact hcancel_end
              · left
                rcases Finset.mem_image.mp hm_img with ⟨i, hiT, hiEq⟩
                have hi_pos : 0 < i := (Finset.mem_filter.mp hiT).2
                have hi_grid : i ∈ (LongCert.gridNum 5 143 192).toFinset :=
                  (Finset.mem_filter.mp hiT).1
                have hz0 : (0 : ℚ) < (i : ℚ) / 192 := by
                  apply div_pos
                  · exact_mod_cast hi_pos
                  · norm_num
                have hcancel_i :
                    ratio i * ((i : ℚ) / 192) = profile 5 ((i : ℚ) / 192) := by
                  change (profile 5 ((i : ℚ) / 192) / ((i : ℚ) / 192)) *
                      ((i : ℚ) / 192) = profile 5 ((i : ℚ) / 192)
                  exact div_mul_cancel₀ _ (ne_of_gt hz0)
                have heq :
                    c * ((i : ℚ) / 192) = profile 5 ((i : ℚ) / 192) := by
                  rw [hcm, ← hiEq]
                  exact hcancel_i
                exact Exists.intro i (And.intro hi_grid (And.intro hi_pos heq))
theorem long_table_d_analytic_strict_cut_contradiction (Y U : ℕ → ℝ) (c h : ℝ)
    (hPair : (c = 15 / 17 ∧ h = 5 / 16) ∨ (c = 10 / 11 ∧ h = 1 / 3))
    (hRange : ∀ q < 9, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
    (hMono : ∀ q < 8, Y q ≤ Y (q + 1))
    (hCuts : ∀ p < 9, (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
      ∑ q ∈ Finset.range 9,
        (((if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
          if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3) * Y q -
          (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ))))
    (hLift : ∀ q < 8, ∀ l h₁ a b : ℝ,
      (q = 0 ∧ l ≤ 0 ∧ Y 0 ≤ h₁) ∨ (0 < q ∧ l ≤ Y (q - 1) ∧ Y (q + 1) ≤ h₁) →
      (∀ v e : ℝ, 0 ≤ v → v ≤ 1 / 3 → l ≤ v → v ≤ h₁ → 0 ≤ e →
        (∀ k : ℕ, (2 : ℝ) ^ k * v ≤ 1 →
          min ((k : ℝ) * v) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v) ≤ e) → a * v + b ≤ e) →
      a * Y q + b ≤ U q) : False := by
    obtain ⟨hc, hh, y0, y2, y3, y4, y5, y6, low1, low2, low3, low4⟩ :=
      long_table_d_stage_four_block_tightening Y U c h hPair hRange hMono hCuts hLift
    have y0' : Y 0 ≤ 2 / 1000 := by linarith only [y0]
    have y2' : Y 2 ≤ 23 / 1000 := by linarith only [y2]
    have y3' : Y 3 ≤ 57 / 1000 := by linarith only [y3]
    have y4' : Y 4 ≤ 109 / 1000 := by linarith only [y4]
    have y5' : Y 5 ≤ 177 / 1000 := by linarith only [y5]
    have y6' : Y 6 ≤ 254 / 1000 := by linarith only [y6]
    have low1' : 1 / 1000 ≤ Y 1 := by linarith only [low1]
    have low2' : 13 / 1000 ≤ Y 2 := by linarith only [low2]
    have low3' : 42 / 1000 ≤ Y 3 := by linarith only [low3]
    have low4' : 84 / 1000 ≤ Y 4 := by linarith only [low4]
    have affine_between (a b c d l r v : ℝ) (hl : l ≤ v) (hr : v ≤ r)
        (hLeft : a * l + b ≤ c * l + d) (hRight : a * r + b ≤ c * r + d) : a * v + b ≤ c * v + d := by
      by_cases hs : a ≤ c
      · have hp := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hl)
        nlinarith only [hLeft, hp]
      · have hp := mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hr)
        nlinarith only [hRight, hp]
    have from_envelope (v e l r a b : ℝ) (k : ℕ) (hl : l ≤ v) (hr : v ≤ r)
        (hCap : (2 : ℝ) ^ k * r ≤ 1)
        (hLeft : a * l + b ≤ min ((k : ℝ) * l) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * l))
        (hRight : a * r + b ≤ min ((k : ℝ) * r) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * r))
        (hEnv : ∀ i : ℕ, (2 : ℝ) ^ i * v ≤ 1 →
          min ((i : ℝ) * v) (1 / (2 : ℝ) ^ i + ((i : ℝ) - 3) * v) ≤ e) : a * v + b ≤ e := by
      have hvCap := (mul_le_mul_of_nonneg_left hr (show 0 ≤ (2 : ℝ) ^ k by positivity)).trans hCap
      have h₁ : a * v + b ≤ (k : ℝ) * v := by
        simpa only [add_zero] using affine_between a b (k : ℝ) 0 l r v hl hr
          (by simpa only [add_zero] using hLeft.trans (min_le_left _ _))
          (by simpa only [add_zero] using hRight.trans (min_le_left _ _))
      have h₂ : a * v + b ≤ 1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v := by
        simpa only [add_comm] using affine_between a b ((k : ℝ) - 3) (1 / (2 : ℝ) ^ k) l r v hl hr
          (by simpa only [add_comm] using hLeft.trans (min_le_right _ _))
          (by simpa only [add_comm] using hRight.trans (min_le_right _ _))
      exact (le_min h₁ h₂).trans (hEnv k hvCap)
    have u0 : 7 * Y 0 + 0 ≤ U 0 := by
      apply hLift 0 (by norm_num) 0 (2 / 1000) 7 0 (Or.inl ⟨rfl, le_rfl, y0'⟩)
      intro v e hv0 _ _ hv _ hEnv
      exact from_envelope v e 0 (2 / 1000) 7 0 7 hv0 hv
        (by norm_num) (by norm_num) (by norm_num) hEnv
    have u1 : (371 / 100) * Y 1 + 0 ≤ U 1 := by
      apply hLift 1 (by norm_num) 0 (23 / 1000) (371 / 100) 0
        (Or.inr ⟨by norm_num, (hRange 0 (by norm_num)).1, y2'⟩)
      intro v e hv0 _ _ hv _ hEnv
      exact from_envelope v e 0 (23 / 1000) (371 / 100) 0 4 hv0 hv
        (by norm_num) (by norm_num) (by norm_num) hEnv
    have u2 : (208 / 100) * Y 2 + 59 / 10000 ≤ U 2 := by
      apply hLift 2 (by norm_num) (1 / 1000) (57 / 1000) (208 / 100) (59 / 10000)
        (Or.inr ⟨by norm_num, low1', y3'⟩)
      intro v e _ _ hvLow hvHigh _ hEnv
      by_cases h8 : v ≤ 1 / 256
      · exact from_envelope v e (1 / 1000) (1 / 256) (208 / 100) (59 / 10000) 8 hvLow h8
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · by_cases h5 : v ≤ 1 / 32
        · exact from_envelope v e (1 / 256) (1 / 32) (208 / 100) (59 / 10000) 5 (le_of_not_ge h8) h5
            (by norm_num) (by norm_num) (by norm_num) hEnv
        · exact from_envelope v e (1 / 32) (57 / 1000) (208 / 100) (59 / 10000) 3 (le_of_not_ge h5) hvHigh
            (by norm_num) (by norm_num) (by norm_num) hEnv
    have u3 : (87 / 100) * Y 3 + 459 / 10000 ≤ U 3 := by
      apply hLift 3 (by norm_num) (13 / 1000) (109 / 1000) (87 / 100) (459 / 10000)
        (Or.inr ⟨by norm_num, low2', y4'⟩)
      intro v e _ _ hvLow hvHigh _ hEnv
      by_cases h5 : v ≤ 1 / 32
      · exact from_envelope v e (13 / 1000) (1 / 32) (87 / 100) (459 / 10000) 5 hvLow h5
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · by_cases h3 : v ≤ 1 / 16
        · exact from_envelope v e (1 / 32) (1 / 16) (87 / 100) (459 / 10000) 3 (le_of_not_ge h5) h3
            (by norm_num) (by norm_num) (by norm_num) hEnv
        · exact from_envelope v e (1 / 16) (109 / 1000) (87 / 100) (459 / 10000) 2 (le_of_not_ge h3) hvHigh
            (by norm_num) (by norm_num) (by norm_num) hEnv
    have u4 : 0 * Y 4 + 1 / 8 ≤ U 4 := by
      apply hLift 4 (by norm_num) (42 / 1000) (177 / 1000) 0 (1 / 8)
        (Or.inr ⟨by norm_num, low3', y5'⟩)
      intro v e _ _ hvLow hvHigh _ hEnv
      by_cases h3 : v ≤ 1 / 8
      · exact from_envelope v e (42 / 1000) (1 / 8) 0 (1 / 8) 3 hvLow h3
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · exact from_envelope v e (1 / 8) (177 / 1000) 0 (1 / 8) 1 (le_of_not_ge h3) hvHigh
          (by norm_num) (by norm_num) (by norm_num) hEnv
    have u5 : (-1) * Y 5 + 1 / 4 ≤ U 5 := by
      apply hLift 5 (by norm_num) (84 / 1000) (254 / 1000) (-1) (1 / 4)
        (Or.inr ⟨by norm_num, low4', y6'⟩)
      intro v e _ _ hvLow _ he hEnv
      by_cases h2 : v ≤ 1 / 4
      · exact from_envelope v e (84 / 1000) (1 / 4) (-1) (1 / 4) 2 hvLow h2
          (by norm_num) (by norm_num) (by norm_num) hEnv
      · linarith only [h2, he]
    let V (q : ℕ) : ℝ :=
      if q = 0 then 7 * Y q else if q = 1 then (371 / 100) * Y q else
      if q = 2 then (208 / 100) * Y q + 59 / 10000 else if q = 3 then (87 / 100) * Y q + 459 / 10000 else
      if q = 4 then 1 / 8 else 1 / 4 - Y q
    have hV (q : ℕ) (hq : q < 6) : V q ≤ U q := by
      have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [V] using u0
      · simpa [V] using u1
      · simpa [V] using u2
      · simpa [V] using u3
      · simpa [V] using u4
      · simpa [V, sub_eq_add_neg, add_comm] using u5
    have hLast : Y 8 ≤ 5 / 16 := hh ▸ (hRange 8 (by norm_num)).2.1
    have order7 : Y 7 ≤ Y 8 := hMono 7 (by norm_num)
    rcases long_table_d_integer_cut_expansion Y U V c h hPair hRange hCuts hV with
      ⟨_, _, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, _⟩ | ⟨hc', _⟩
    · norm_num [V] at cut0 cut1 cut2 cut3 cut4 cut5
      linarith only [cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, order7, hLast]
    · rw [hc] at hc'
      norm_num at hc'
theorem long_normalized_integer_row_two_endpoint_score_principle (n : ℕ) (hn : 0 < n) (N : ℕ → ℕ) (hN : ∀ i < n, 0 < N i)
        (Y U m b : ℕ → ℝ) (V T Q : ℕ → ℤ) (W : ℤ)
        (hQ : ∀ i < n, Q i ≤ 0) (hW : 0 < W)
        (a S M K h c h0 c0 h1 c1 theta : ℝ)
        (hK : 0 ≤ K) (hTheta0 : 0 ≤ theta) (hTheta1 : theta ≤ 1)
        (hh : h = (1 - theta) * h0 + theta * h1)
        (hc : c = (1 - theta) * c0 + theta * c1)
        (hLast : Y (n - 1) ≤ h) (hU : ∀ i < n, m i * Y i + b i ≤ U i)
        (hEval : 0 ≤
          (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x)
            ([W] ++ (List.range n).map V ++ (List.range n).map T ++ (List.range n).map Q)
            ([(a + 7) * h / 512 - S] ++ (List.range n).map (fun i => Y i / (3 * (N i : ℝ) ^ 2)) ++
              (List.range n).map (fun i => c * Y i / (N i : ℝ) ^ 2) ++
              (List.range n).map (fun i => U i / (N i : ℝ)))).sum) :
        (fun endpoint : ℝ → ℝ → ℝ => endpoint h0 c0 ≤ 0 → endpoint h1 c1 ≤ 0 → S ≤ M)
          (fun H C =>
            (W : ℝ) * ((a + 7) * H / 512 - M) + K * H +
            (∑ i ∈ Finset.range n, (Q i : ℝ) * b i / (N i : ℝ)) +
            (∑ i ∈ Finset.range n,
              (((V i : ℝ) / (3 * (N i : ℝ) ^ 2) + C * (T i : ℝ) / (N i : ℝ) ^ 2 +
                (Q i : ℝ) * m i / (N i : ℝ) - (if i = n - 1 then K else 0)) * Y i))) := by
    classical
    intro hEnd0 hEnd1
    let R := Finset.range n
    let Eval (X : List ℝ) (row : List ℤ) : ℝ := (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x) row X).sum
    let base : ℝ := (a + 7) * h / 512 - S
    let x1 (i : ℕ) : ℝ := Y i / (3 * (N i : ℝ) ^ 2)
    let x2 (i : ℕ) : ℝ := c * Y i / (N i : ℝ) ^ 2
    let x3 (i : ℕ) : ℝ := U i / (N i : ℝ)
    let xs1 := (List.range n).map x1
    let xs2 := (List.range n).map x2
    let xs3 := (List.range n).map x3
    let vs := (List.range n).map V
    let ts := (List.range n).map T
    let qs := (List.range n).map Q
    let raw (i : ℕ) : ℝ := (V i : ℝ) * x1 i + (T i : ℝ) * x2 i + (Q i : ℝ) * x3 i
    let constant (i : ℕ) : ℝ := (Q i : ℝ) * b i / (N i : ℝ)
    let penalty (i : ℕ) : ℝ := if i = n - 1 then K else 0
    let coeff (C : ℝ) (i : ℕ) : ℝ :=
      (V i : ℝ) / (3 * (N i : ℝ) ^ 2) + C * (T i : ℝ) / (N i : ℝ) ^ 2 +
        (Q i : ℝ) * m i / (N i : ℝ) - penalty i
    let endpoint (H C : ℝ) : ℝ :=
      (W : ℝ) * ((a + 7) * H / 512 - M) + K * H +
        (∑ i ∈ R, constant i) + (∑ i ∈ R, coeff C i * Y i)
    change endpoint h0 c0 ≤ 0 at hEnd0
    change endpoint h1 c1 ≤ 0 at hEnd1
    change 0 ≤ Eval ([base] ++ xs1 ++ xs2 ++ xs3) ([W] ++ vs ++ ts ++ qs) at hEval
    have appendEval (X Z : List ℝ) (v w : List ℤ) (hlen : v.length = X.length) :
        Eval (X ++ Z) (v ++ w) = Eval X v + Eval Z w :=
      long_analytic_integer_row_combination_cancellation_and_range_evaluation.2.2.2.2.2 X Z v w hlen
    have rangeEval (t : ℕ → ℤ) (x : ℕ → ℝ) :
        Eval ((List.range n).map x) ((List.range n).map t) = ∑ i ∈ R, (t i : ℝ) * x i :=
      (long_analytic_integer_row_combination_cancellation_and_range_evaluation.2.2.2.2.1 n t x).symm
    have hExpand : Eval ([base] ++ xs1 ++ xs2 ++ xs3) ([W] ++ vs ++ ts ++ qs) =
        (W : ℝ) * base + ∑ i ∈ R, raw i := by
      simp only [List.append_assoc]
      rw [appendEval [base] (xs1 ++ (xs2 ++ xs3)) [W] (vs ++ (ts ++ qs)) rfl]
      rw [appendEval xs1 (xs2 ++ xs3) vs (ts ++ qs) (by simp [vs, xs1])]
      rw [appendEval xs2 xs3 ts qs (by simp [ts, xs2])]
      have baseEq : Eval [base] [W] = (W : ℝ) * base := by simp [Eval]
      rw [baseEq]
      change (W : ℝ) * base +
        (Eval ((List.range n).map x1) ((List.range n).map V) +
          (Eval ((List.range n).map x2) ((List.range n).map T) +
            Eval ((List.range n).map x3) ((List.range n).map Q))) = _
      rw [rangeEval, rangeEval, rangeEval]
      simp only [raw, Finset.sum_add_distrib]
      ring
    rw [hExpand] at hEval
    have hPoint (i : ℕ) (hi : i < n) : raw i ≤ constant i + coeff c i * Y i + penalty i * Y i := by
      have hQreal : (Q i : ℝ) ≤ 0 := by exact_mod_cast hQ i hi
      have hScaledNonpos : (Q i : ℝ) / (N i : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hQreal (Nat.cast_pos.mpr (hN i hi)).le
      have hScaled := mul_le_mul_of_nonpos_left (hU i hi) hScaledNonpos
      calc
        _ = (V i : ℝ) * x1 i + (T i : ℝ) * x2 i + ((Q i : ℝ) / (N i : ℝ)) * U i := by
          unfold raw x3
          ring
        _ ≤ (V i : ℝ) * x1 i + (T i : ℝ) * x2 i + ((Q i : ℝ) / (N i : ℝ)) * (m i * Y i + b i) :=
          add_le_add le_rfl hScaled
        _ = _ := by unfold x1 x2 constant coeff; ring
    have hIndex : n - 1 ∈ R := Finset.mem_range.mpr (by omega)
    have hPenalty : (∑ i ∈ R, penalty i * Y i) = K * Y (n - 1) := by
      rw [Finset.sum_eq_single (n - 1)]
      · simp [penalty]
      · intro i hi hne
        simp [penalty, hne]
      · intro hNo
        exact (hNo hIndex).elim
    have hRawBound : (∑ i ∈ R, raw i) ≤ (∑ i ∈ R, constant i) + (∑ i ∈ R, coeff c i * Y i) + K * h := by
      calc
        _ ≤ ∑ i ∈ R, (constant i + coeff c i * Y i + penalty i * Y i) :=
          Finset.sum_le_sum (fun i hi => hPoint i (Finset.mem_range.mp hi))
        _ = (∑ i ∈ R, constant i) + (∑ i ∈ R, coeff c i * Y i) + K * Y (n - 1) := by
          simp only [Finset.sum_add_distrib, hPenalty]
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hLast hK)
    have hActual : 0 ≤ (W : ℝ) * base + (∑ i ∈ R, constant i) + (∑ i ∈ R, coeff c i * Y i) + K * h := by
      linarith only [hEval, hRawBound]
    have hSumAffine : (∑ i ∈ R, coeff c i * Y i) =
        (1 - theta) * (∑ i ∈ R, coeff c0 i * Y i) + theta * (∑ i ∈ R, coeff c1 i * Y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      unfold coeff
      rw [hc]
      ring
    have hAffine : endpoint h c = (1 - theta) * endpoint h0 c0 + theta * endpoint h1 c1 := by
      unfold endpoint
      rw [hSumAffine, hh]
      ring
    have hBound : endpoint h c ≤ 0 := by
      rw [hAffine]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hTheta1) hEnd0)
        (mul_nonpos_of_nonneg_of_nonpos hTheta0 hEnd1)
    have hWReal : 0 < (W : ℝ) := Int.cast_pos.mpr hW
    have hScore : (W : ℝ) * S ≤ (W : ℝ) * M := by
      unfold endpoint at hBound
      unfold base at hActual
      nlinarith only [hBound, hActual]
    exact (mul_le_mul_iff_right₀ hWReal).mp hScore
theorem long_executable_grouped_integer_support_with_shift (n m A B : ℕ) (hA : 0 < A) (hB : 0 < B) (d l r : ℕ → ℤ) (C : ℤ)
        (Y : ℕ → ℝ) (P : ℕ → ℕ) (hFirst : P 0 = 0) (hLast : P m = n)
        (hY : ∀ i : ℕ, i + 1 < n → Y i ≤ Y (i + 1))
        (hBox : ∀ i < n, (l i : ℝ) / (B : ℝ) ≤ Y i ∧ Y i ≤ (r i : ℝ) / (B : ℝ)) :
        (fun S : ℕ → (ℕ → ℤ) → ℤ =>
          (fun pre : ℕ → ℤ =>
            (fun s : ℕ → ℤ =>
              (fun (R : ℤ) (V : ℕ → ℤ) =>
                S m V + max 0 (C + R) = 0 →
                (C : ℝ) / ((A : ℝ) * (B : ℝ)) + (∑ i ∈ Finset.range n, ((d i : ℝ) / (A : ℝ)) * Y i) ≤ 0)
                (S m (fun j => max 0 (s j) * r (P j) + min 0 (s j) * l (P (j + 1) - 1)))
                (fun j => max 0 ((P j : ℤ) + 1 - (P (j + 1) : ℤ)) +
                  S (P (j + 1) - P j - 1) (fun u => max 0 (max 0 (s j) - (pre (P j + 1 + u) - pre (P j))))))
              (fun j => pre (P (j + 1)) - pre (P j)))
            (fun t => S t d))
          (fun k f => ((List.range k).map f).sum) := by
      classical
      let S (k : ℕ) (f : ℕ → ℤ) := ((List.range k).map f).sum
      let pre (t : ℕ) := S t d
      let s (j : ℕ) := pre (P (j + 1)) - pre (P j)
      let R : ℤ := S m (fun j => max 0 (s j) * r (P j) + min 0 (s j) * l (P (j + 1) - 1))
      let badOrder (j : ℕ) : ℤ := max 0 ((P j : ℤ) + 1 - (P (j + 1) : ℤ))
      let err (j u : ℕ) : ℤ := max 0 (max 0 (s j) - (pre (P j + 1 + u) - pre (P j)))
      let V (j : ℕ) := badOrder j + S (P (j + 1) - P j - 1) (err j)
      intro hZero
      change S m V + max 0 (C + R) = 0 at hZero
      have hEval (k : ℕ) (f : ℕ → ℤ) : S k f = ∑ i ∈ Finset.range k, f i := by
        induction k with
        | zero => simp [S]
        | succ k ih =>
          change ((List.range (k + 1)).map f).sum = ∑ i ∈ Finset.range (k + 1), f i
          rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ]
          simpa only [S, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
            congrArg (fun v : ℤ => v + f k) ih
      have hSNonneg (k : ℕ) (f : ℕ → ℤ) (hf : ∀ i < k, 0 ≤ f i) : 0 ≤ S k f := by
        rw [hEval]
        exact Finset.sum_nonneg (fun i hi => hf i (Finset.mem_range.mp hi))
      have hZeroAt (k : ℕ) (f : ℕ → ℤ) (hf : ∀ i < k, 0 ≤ f i) (hSum : S k f = 0)
          (i : ℕ) (hi : i < k) : f i = 0 := by
        have hEntry : f i ≤ S k f := by
          rw [hEval]
          exact Finset.single_le_sum (fun j hj => hf j (Finset.mem_range.mp hj)) (Finset.mem_range.mpr hi)
        exact le_antisymm (hEntry.trans_eq hSum) (hf i hi)
      have hErrNonneg (j u : ℕ) : 0 ≤ err j u := le_max_left _ _
      have hVNonneg (j : ℕ) : 0 ≤ V j :=
        add_nonneg (le_max_left _ _) (hSNonneg _ _ (fun u _ => hErrNonneg j u))
      have hVSum : 0 ≤ S m V := hSNonneg m V (fun j _ => hVNonneg j)
      have hRMax : 0 ≤ max 0 (C + R) := le_max_left _ _
      have hVZero : S m V = 0 := by omega
      have hRZero : max 0 (C + R) = 0 := by omega
      have hShift : C + R ≤ 0 := (le_max_right _ _).trans_eq hRZero
      have hParts (j : ℕ) (hj : j < m) :
          badOrder j = 0 ∧ S (P (j + 1) - P j - 1) (err j) = 0 := by
        have hWhole := hZeroAt m V (fun i _ => hVNonneg i) hVZero j hj
        change badOrder j + S (P (j + 1) - P j - 1) (err j) = 0 at hWhole
        have hBad : 0 ≤ badOrder j := le_max_left _ _
        have hInner := hSNonneg (P (j + 1) - P j - 1) (err j) (fun i _ => hErrNonneg j i)
        exact ⟨by omega, by omega⟩
      have hStep (j : ℕ) (hj : j < m) : P j < P (j + 1) := by
        have hBad : (P j : ℤ) + 1 - (P (j + 1) : ℤ) ≤ 0 :=
          (le_max_right _ _).trans_eq (hParts j hj).1
        have hStepZ : (P j : ℤ) < (P (j + 1) : ℤ) := by omega
        exact_mod_cast hStepZ
      have hOrder {a b : ℕ} (hab : a ≤ b) : b ≤ m → P a ≤ P b := by
        induction b, hab using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ b hab ih =>
          intro hbm
          exact (ih (by omega)).trans (hStep b (by omega)).le
      have hMono : StrictMonoOn P (Set.Icc 0 m) := by
        intro a _ b hb hab
        have hbM : b ≤ m := hb.2
        exact (hStep a (hab.trans_le hbM)).trans_le (hOrder (Nat.succ_le_of_lt hab) hbM)
      have hPreDiff (a b : ℕ) (hab : a ≤ b) : pre b - pre a = ∑ i ∈ Finset.Ico a b, d i := by
        have hUnion : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
          ext i
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          omega
        have hDisjoint : Disjoint (Finset.range a) (Finset.Ico a b) := by
          apply Finset.disjoint_left.mpr
          intro i hi hj
          exact (not_le_of_gt (Finset.mem_range.mp hi)) (Finset.mem_Ico.mp hj).1
        have hSum : (∑ i ∈ Finset.range b, d i) =
            (∑ i ∈ Finset.range a, d i) + ∑ i ∈ Finset.Ico a b, d i := by
          rw [← hUnion, Finset.sum_union hDisjoint]
        dsimp only [pre]
        rw [hEval, hEval, hSum]
        ring
      have hBlockSum (j : ℕ) (hj : j < m) : s j = ∑ i ∈ Finset.Ico (P j) (P (j + 1)), d i :=
        hPreDiff (P j) (P (j + 1)) (hStep j hj).le
      have hPrefix (j : ℕ) (hj : j < m) (t : ℕ) (htLo : P j < t) (htHi : t < P (j + 1)) :
          max 0 (∑ i ∈ Finset.Ico (P j) (P (j + 1)), d i) ≤ ∑ i ∈ Finset.Ico (P j) t, d i := by
        let u := t - (P j + 1)
        have hu : u < P (j + 1) - P j - 1 := by dsimp only [u]; omega
        have hIndex : P j + 1 + u = t := by dsimp only [u]; omega
        have hEntry := hZeroAt (P (j + 1) - P j - 1) (err j) (fun i _ => hErrNonneg j i) (hParts j hj).2 u hu
        have hVal : max 0 (s j) - (pre t - pre (P j)) ≤ 0 := by
          change max 0 (max 0 (s j) - (pre (P j + 1 + u) - pre (P j))) = 0 at hEntry
          rw [hIndex] at hEntry
          exact (le_max_right _ _).trans_eq hEntry
        rw [← hBlockSum j hj, ← hPreDiff (P j) t htLo.le]
        omega
      have hR : R = ∑ j ∈ Finset.range m,
          (max 0 (∑ i ∈ Finset.Ico (P j) (P (j + 1)), d i) * r (P j) +
            min 0 (∑ i ∈ Finset.Ico (P j) (P (j + 1)), d i) * l (P (j + 1) - 1)) := by
        dsimp only [R]
        rw [hEval]
        apply Finset.sum_congr rfl
        intro j hj
        rw [hBlockSum j (Finset.mem_range.mp hj)]
      have hBound := long_integer_grouped_monotone_support_with_shift n m A B hA hB d l r Y P
        hFirst hLast hMono hY hBox hPrefix
      exact hBound.2 C (by simpa only [← hR] using hShift)
end Frankl.Literature


#print axioms Frankl.Literature.small_cover_certificate_exists
#check Frankl.Literature.small_cover_certificate_exists

#print axioms Frankl.Literature.long_table_c_residual_pointwise_coefficient_bounds
#check Frankl.Literature.long_table_c_residual_pointwise_coefficient_bounds

#print axioms Frankl.Literature.long_cube_boundary_and_internal_edge_accounting
#check Frankl.Literature.long_cube_boundary_and_internal_edge_accounting

#print axioms Frankl.Literature.critical_pair_coatoms_on_missing_coordinates
#check Frankl.Literature.critical_pair_coatoms_on_missing_coordinates

#print axioms Frankl.Literature.critical_coatom_complete_theorem_four_one
#check Frankl.Literature.critical_coatom_complete_theorem_four_one

#print axioms Frankl.Literature.sum_card_eq_erase_image_add_membership_fiber_card
#check Frankl.Literature.sum_card_eq_erase_image_add_membership_fiber_card

#print axioms Frankl.Literature.poly_power_coeff_support_card_le_degree_mul
#check Frankl.Literature.poly_power_coeff_support_card_le_degree_mul

#print axioms Frankl.Literature.five_private_critical_coordinates_residual_degree_lower_bound
#check Frankl.Literature.five_private_critical_coordinates_residual_degree_lower_bound

#print axioms Frankl.Literature.long_dyadic_boundary_affine_coefficient_above_five_twentyfourths
#check Frankl.Literature.long_dyadic_boundary_affine_coefficient_above_five_twentyfourths

#print axioms Frankl.Literature.sawin_optimizer_three_point_marginal_mean
#check Frankl.Literature.sawin_optimizer_three_point_marginal_mean

#print axioms Frankl.Literature.l_partitioned_slice_counts_bounded_by_choose
#check Frankl.Literature.l_partitioned_slice_counts_bounded_by_choose

#print axioms Frankl.Literature.long_ordered_knot_prefix_maximum_bounds_and_attains
#check Frankl.Literature.long_ordered_knot_prefix_maximum_bounds_and_attains

#print axioms Frankl.Literature.strict_deficit_parity_sum_lower_bound
#check Frankl.Literature.strict_deficit_parity_sum_lower_bound

#print axioms Frankl.Literature.dependent_member_and_insert_preserves_generated_union_closure
#check Frankl.Literature.dependent_member_and_insert_preserves_generated_union_closure

#print axioms Frankl.Literature.forces_support_winner_of_injective_image_subset
#check Frankl.Literature.forces_support_winner_of_injective_image_subset

#print axioms Frankl.Literature.prop21_hyper_share_partition_sum
#check Frankl.Literature.prop21_hyper_share_partition_sum

#print axioms Frankl.Literature.scaled_bad_set_count_reduction_for_partition_bound
#check Frankl.Literature.scaled_bad_set_count_reduction_for_partition_bound

#print axioms Frankl.Literature.xy_le_x_sq_of_y_le_a_le_x
#check Frankl.Literature.xy_le_x_sq_of_y_le_a_le_x

#print axioms Frankl.Literature.hypercube_projection_properties_and_hyper_share
#check Frankl.Literature.hypercube_projection_properties_and_hyper_share

#print axioms Frankl.Literature.long_table_a_first_range_coefficient_cap
#check Frankl.Literature.long_table_a_first_range_coefficient_cap

#print axioms Frankl.Literature.long_folded_profile_chord_on_exact_knot_grid
#check Frankl.Literature.long_folded_profile_chord_on_exact_knot_grid

#print axioms Frankl.Literature.long_cube_increasing_families_attain_internal_edge_bound
#check Frankl.Literature.long_cube_increasing_families_attain_internal_edge_bound

#print axioms Frankl.Literature.long_seven_eight_section_aggregation_and_density_bound
#check Frankl.Literature.long_seven_eight_section_aggregation_and_density_bound

#print axioms Frankl.Literature.long_generator_class_regrouping_and_normalized_prefix_masses
#check Frankl.Literature.long_generator_class_regrouping_and_normalized_prefix_masses

#print axioms Frankl.Literature.longcert_a14_grid_slack_and_ratio_precondition
#check Frankl.Literature.longcert_a14_grid_slack_and_ratio_precondition

#print axioms Frankl.Literature.uc_member_containing_x_covers_at_most_one_member_omitting_x
#check Frankl.Literature.uc_member_containing_x_covers_at_most_one_member_omitting_x

#print axioms Frankl.Literature.long_ordering_stop_and_chosen_section_shadows
#check Frankl.Literature.long_ordering_stop_and_chosen_section_shadows

#print axioms Frankl.Literature.longcert_goodcuts_weight_total_and_normalized_mass
#check Frankl.Literature.longcert_goodcuts_weight_total_and_normalized_mass

#print axioms Frankl.Literature.separated_outside_coordinates_eq_singleton
#check Frankl.Literature.separated_outside_coordinates_eq_singleton

#print axioms Frankl.Literature.long_corollary_eight_from_local_six_row_law
#check Frankl.Literature.long_corollary_eight_from_local_six_row_law

#print axioms Frankl.Literature.joint_fc_nonfc_covering_iff_of_equal_generated_union_closure
#check Frankl.Literature.joint_fc_nonfc_covering_iff_of_equal_generated_union_closure

#print axioms Frankl.Literature.long_theorem_two_from_witnessed_real_section_bound
#check Frankl.Literature.long_theorem_two_from_witnessed_real_section_bound

#print axioms Frankl.Literature.union_closure_fibre_support_for_tilted_union
#check Frankl.Literature.union_closure_fibre_support_for_tilted_union

#print axioms Frankl.Literature.forces_support_winner_of_subset
#check Frankl.Literature.forces_support_winner_of_subset

#print axioms Frankl.Literature.long_chosen_section_ideals_inherit_score_face_hypotheses
#check Frankl.Literature.long_chosen_section_ideals_inherit_score_face_hypotheses

#print axioms Frankl.Literature.dual_image_union_equality_reflects_index_union
#check Frankl.Literature.dual_image_union_equality_reflects_index_union

#print axioms Frankl.Literature.p3_fourth_derivative_sign_pattern
#check Frankl.Literature.p3_fourth_derivative_sign_pattern

#print axioms Frankl.Literature.long_actual_aligned_knot_analytical_cut_aggregate
#check Frankl.Literature.long_actual_aligned_knot_analytical_cut_aggregate

#print axioms Frankl.Literature.proposition7_farkas_six_row_infeasible
#check Frankl.Literature.proposition7_farkas_six_row_infeasible

#print axioms Frankl.Literature.long_real_equation_nine_from_early_threshold_scores
#check Frankl.Literature.long_real_equation_nine_from_early_threshold_scores

#print axioms Frankl.Literature.long_single_leaf_real_score_le_knot_prefix_supremum
#check Frankl.Literature.long_single_leaf_real_score_le_knot_prefix_supremum

#print axioms Frankl.Literature.pointwise_fc_indicator_union_closure_certificate
#check Frankl.Literature.pointwise_fc_indicator_union_closure_certificate

#print axioms Frankl.Literature.long_table_d_analytic_strict_cut_contradiction
#check Frankl.Literature.long_table_d_analytic_strict_cut_contradiction

#print axioms Frankl.Literature.long_analytic_table_a_cap_and_tail_through_five_twentyfourths
#check Frankl.Literature.long_analytic_table_a_cap_and_tail_through_five_twentyfourths

#print axioms Frankl.Literature.long_popcount_prefix_parity_and_cube_split_bound
#check Frankl.Literature.long_popcount_prefix_parity_and_cube_split_bound

#print axioms Frankl.Literature.long_d_g_covered_from_five_scalar_caps
#check Frankl.Literature.long_d_g_covered_from_five_scalar_caps

#print axioms Frankl.Literature.long_real_weighted_late_aggregate_from_threshold_scores
#check Frankl.Literature.long_real_weighted_late_aggregate_from_threshold_scores

#print axioms Frankl.Literature.minimal_hitting_set_yields_all_universe_traces
#check Frankl.Literature.minimal_hitting_set_yields_all_universe_traces

#print axioms Frankl.Literature.longcert_section8_split_witness_preserves_prefix_suffix_bounds
#check Frankl.Literature.longcert_section8_split_witness_preserves_prefix_suffix_bounds

#print axioms Frankl.Literature.long_analytic_table_b_first_four_cut_integer_row_implication
#check Frankl.Literature.long_analytic_table_b_first_four_cut_integer_row_implication

#print axioms Frankl.Literature.binary_conditional_iid_zero_zero_formula
#check Frankl.Literature.binary_conditional_iid_zero_zero_formula

#print axioms Frankl.Literature.long_weighted_twin_erasure_mass_and_density_transport
#check Frankl.Literature.long_weighted_twin_erasure_mass_and_density_transport

#print axioms Frankl.Literature.long_integer_knot_averaged_defect_interval_lift
#check Frankl.Literature.long_integer_knot_averaged_defect_interval_lift

#print axioms Frankl.Literature.long_seven_coordinate_first_section_triple_singleton_dichotomy
#check Frankl.Literature.long_seven_coordinate_first_section_triple_singleton_dichotomy

#print axioms Frankl.Literature.average_half_implies_ground_abundant
#check Frankl.Literature.average_half_implies_ground_abundant

#print axioms Frankl.Literature.long_optimal_half_cube_downset_omits_coordinate
#check Frankl.Literature.long_optimal_half_cube_downset_omits_coordinate

#print axioms Frankl.Literature.weighted_cube_truncation_direction_transfer
#check Frankl.Literature.weighted_cube_truncation_direction_transfer

#print axioms Frankl.Literature.uc_split_on_coordinate_closed_and_larger_omit_fiber
#check Frankl.Literature.uc_split_on_coordinate_closed_and_larger_omit_fiber

#print axioms Frankl.Literature.long_table_e_uniform_dyadic_tail_coefficient_bounds
#check Frankl.Literature.long_table_e_uniform_dyadic_tail_coefficient_bounds

#print axioms Frankl.Literature.joint_fc_nonfc_covering_all_of_irreducible
#check Frankl.Literature.joint_fc_nonfc_covering_all_of_irreducible

#print axioms Frankl.Literature.staircase_full_frequency_dominator
#check Frankl.Literature.staircase_full_frequency_dominator

#print axioms Frankl.Literature.long_weighted_coatom_pairing_and_saturation
#check Frankl.Literature.long_weighted_coatom_pairing_and_saturation

#print axioms Frankl.Literature.long_real_linear_defect_criterion_with_exact_finite_remainder
#check Frankl.Literature.long_real_linear_defect_criterion_with_exact_finite_remainder

#print axioms Frankl.Literature.pairwise_bounds_after_deleting_unique_cover_element
#check Frankl.Literature.pairwise_bounds_after_deleting_unique_cover_element

#print axioms Frankl.Literature.long_exact_table_b_three_dyadic_mixture_endpoint_caps
#check Frankl.Literature.long_exact_table_b_three_dyadic_mixture_endpoint_caps

#print axioms Frankl.Literature.average_rarity_implies_rare_vertex
#check Frankl.Literature.average_rarity_implies_rare_vertex

#print axioms Frankl.Literature.product_family_coordinatewise_intersection_closed
#check Frankl.Literature.product_family_coordinatewise_intersection_closed

#print axioms Frankl.Literature.uc_iff_product_union_image_eq
#check Frankl.Literature.uc_iff_product_union_image_eq

#print axioms Frankl.Literature.fc_relative_share_certificate_yields_winner
#check Frankl.Literature.fc_relative_share_certificate_yields_winner

#print axioms Frankl.Literature.long_partition_algebra_self_complement_half_and_empty_set_correction
#check Frankl.Literature.long_partition_algebra_self_complement_half_and_empty_set_correction

#print axioms Frankl.Literature.long_uniform_late_section_raw_score_bound
#check Frankl.Literature.long_uniform_late_section_raw_score_bound

#print axioms Frankl.Literature.greedy_permutation_sieve_iso_representatives_and_basis
#check Frankl.Literature.greedy_permutation_sieve_iso_representatives_and_basis

#print axioms Frankl.Literature.longcert_tree_valid_inclusive_split_box_chain_coverage
#check Frankl.Literature.longcert_tree_valid_inclusive_split_box_chain_coverage

#print axioms Frankl.Literature.forces_support_winner_iff_permutation_image
#check Frankl.Literature.forces_support_winner_iff_permutation_image

#print axioms Frankl.Literature.long_three_analytic_unit_cut_coefficient_bounds
#check Frankl.Literature.long_three_analytic_unit_cut_coefficient_bounds

#print axioms Frankl.Literature.critical_coatom_height_two_double_avoidance_branch
#check Frankl.Literature.critical_coatom_height_two_double_avoidance_branch

#print axioms Frankl.Literature.entropy_log_midpoint_concavity_step
#check Frankl.Literature.entropy_log_midpoint_concavity_step

#print axioms Frankl.Literature.long_complete_greedy_order_projected_section_geometry
#check Frankl.Literature.long_complete_greedy_order_projected_section_geometry

#print axioms Frankl.Literature.long_separated_weighted_cube_from_coatom_or_saturation_reduction
#check Frankl.Literature.long_separated_weighted_cube_from_coatom_or_saturation_reduction

#print axioms Frankl.Literature.card_le_two_of_fin_le_three_of_not_mem
#check Frankl.Literature.card_le_two_of_fin_le_three_of_not_mem

#print axioms Frankl.Literature.separating_degree_order_tail_sets_exists_and_distinct
#check Frankl.Literature.separating_degree_order_tail_sets_exists_and_distinct

#print axioms Frankl.Literature.minimal_counterexample_induced_lattice_has_external_interior_cover
#check Frankl.Literature.minimal_counterexample_induced_lattice_has_external_interior_cover

#print axioms Frankl.Literature.long_table_d_second_affine_defect_improvement
#check Frankl.Literature.long_table_d_second_affine_defect_improvement

#print axioms Frankl.Literature.long_p_threshold_complete_order_contradiction_from_summed_section_bound
#check Frankl.Literature.long_p_threshold_complete_order_contradiction_from_summed_section_bound

#print axioms Frankl.Literature.prop63_weighted_sum_from_entropy_square_bound
#check Frankl.Literature.prop63_weighted_sum_from_entropy_square_bound

#print axioms Frankl.Literature.long_popcount_quadratic_bound_and_seven_thirds_unit_cut
#check Frankl.Literature.long_popcount_quadratic_bound_and_seven_thirds_unit_cut

#print axioms Frankl.Literature.long_actual_profile_and_bit_sum_certificate_range_soundness
#check Frankl.Literature.long_actual_profile_and_bit_sum_certificate_range_soundness

#print axioms Frankl.Literature.stable_extension_inj_family_card_le
#check Frankl.Literature.stable_extension_inj_family_card_le

#print axioms Frankl.Literature.at_most_one_x_free_member_under_height_two_incomparability
#check Frankl.Literature.at_most_one_x_free_member_under_height_two_incomparability

#print axioms Frankl.Literature.long_dyadic_aggregate_cut_interpolation
#check Frankl.Literature.long_dyadic_aggregate_cut_interpolation

#print axioms Frankl.Literature.long_twin_erasure_intersection_order_bijection
#check Frankl.Literature.long_twin_erasure_intersection_order_bijection

#print axioms Frankl.Literature.long_zero_truncation_fixed_prefix_column_bound_and_equality
#check Frankl.Literature.long_zero_truncation_fixed_prefix_column_bound_and_equality

#print axioms Frankl.Literature.erase_equal_trace_preserves_uc_card_and_counterexample
#check Frankl.Literature.erase_equal_trace_preserves_uc_card_and_counterexample

#print axioms Frankl.Literature.private_cover_chain_card_bounds
#check Frankl.Literature.private_cover_chain_card_bounds

#print axioms Frankl.Literature.long_section8_cost_term_identity
#check Frankl.Literature.long_section8_cost_term_identity

#print axioms Frankl.Literature.padding_missing_proper_subsets_preserves_uc_and_half_degree
#check Frankl.Literature.padding_missing_proper_subsets_preserves_uc_and_half_degree

#print axioms Frankl.Literature.long_six_bit_first_section_four_set_branch_bound
#check Frankl.Literature.long_six_bit_first_section_four_set_branch_bound

#print axioms Frankl.Literature.max_freq_positive_below_half_of_not_winner
#check Frankl.Literature.max_freq_positive_below_half_of_not_winner

#print axioms Frankl.Literature.same_b_and_least_containers_union_repr_eq
#check Frankl.Literature.same_b_and_least_containers_union_repr_eq

#print axioms Frankl.Literature.missing_union_has_generator_blocking_point
#check Frankl.Literature.missing_union_has_generator_blocking_point

#print axioms Frankl.Literature.fc_cover_transfer_of_layer_count_dominance
#check Frankl.Literature.fc_cover_transfer_of_layer_count_dominance

#print axioms Frankl.Literature.long_theorem_two_sixteen_point_parity_arithmetic
#check Frankl.Literature.long_theorem_two_sixteen_point_parity_arithmetic

#print axioms Frankl.Literature.critical_pair_double_absence_eq_double_presence_card
#check Frankl.Literature.critical_pair_double_absence_eq_double_presence_card

#print axioms Frankl.Literature.long_analytic_early_unit_cut_caps_for_tables_a_b_c_e
#check Frankl.Literature.long_analytic_early_unit_cut_caps_for_tables_a_b_c_e

#print axioms Frankl.Literature.erase_member_union_card_in_algorithm_range
#check Frankl.Literature.erase_member_union_card_in_algorithm_range

#print axioms Frankl.Literature.long_table_c_and_e_early_unit_cut_caps
#check Frankl.Literature.long_table_c_and_e_early_unit_cut_caps

#print axioms Frankl.Literature.long_real_weighted_first_four_aggregate_from_threshold_scores
#check Frankl.Literature.long_real_weighted_first_four_aggregate_from_threshold_scores

#print axioms Frankl.Literature.uc_prev_union_sdiff_not_mem
#check Frankl.Literature.uc_prev_union_sdiff_not_mem

#print axioms Frankl.Literature.conditional_product_epsilon_fiber_count_identity
#check Frankl.Literature.conditional_product_epsilon_fiber_count_identity

#print axioms Frankl.Literature.generator_containment_determines_filtered_union
#check Frankl.Literature.generator_containment_determines_filtered_union

#print axioms Frankl.Literature.tilted_union_conditional_support_card_le_fibre_card
#check Frankl.Literature.tilted_union_conditional_support_card_le_fibre_card

#print axioms Frankl.Literature.long_complete_ambient_order_to_finite_subtype_shadow_encoding
#check Frankl.Literature.long_complete_ambient_order_to_finite_subtype_shadow_encoding

#print axioms Frankl.Literature.four_set_unique_membership_lower_bound
#check Frankl.Literature.four_set_unique_membership_lower_bound

#print axioms Frankl.Literature.l12_union_upward_shade_identity_support
#check Frankl.Literature.l12_union_upward_shade_identity_support

#print axioms Frankl.Literature.long_weighted_complete_order_exclusion_from_early_threshold_inputs
#check Frankl.Literature.long_weighted_complete_order_exclusion_from_early_threshold_inputs

#print axioms Frankl.Literature.long_aligned_cut_integer_row_evaluation
#check Frankl.Literature.long_aligned_cut_integer_row_evaluation

#print axioms Frankl.Literature.minimal_covers_incomparable
#check Frankl.Literature.minimal_covers_incomparable

#print axioms Frankl.Literature.long_four_section_three_case_scalar_total_bound
#check Frankl.Literature.long_four_section_three_case_scalar_total_bound

#print axioms Frankl.Literature.long_dyadic_boundary_three_and_nine_fourths_small_density_bounds
#check Frankl.Literature.long_dyadic_boundary_three_and_nine_fourths_small_density_bounds

#print axioms Frankl.Literature.long_table_d_stage_two_block_tightening
#check Frankl.Literature.long_table_d_stage_two_block_tightening

#print axioms Frankl.Literature.longcert_a04_grid_ratio_exact
#check Frankl.Literature.longcert_a04_grid_ratio_exact

#print axioms Frankl.Literature.weighted_union_pushforward_mass_square
#check Frankl.Literature.weighted_union_pushforward_mass_square

#print axioms Frankl.Literature.separating_degree_order_has_later_only_witness
#check Frankl.Literature.separating_degree_order_has_later_only_witness

#print axioms Frankl.Literature.long_table_c_four_region_scalar_score_bound
#check Frankl.Literature.long_table_c_four_region_scalar_score_bound

#print axioms Frankl.Literature.poonen_rational_certificate_iff_nat_extension_abundance
#check Frankl.Literature.poonen_rational_certificate_iff_nat_extension_abundance

#print axioms Frankl.Literature.long_small_separated_weighted_family_has_one_or_two_point_coatom
#check Frankl.Literature.long_small_separated_weighted_family_has_one_or_two_point_coatom

#print axioms Frankl.Literature.conditional_frequency_partition_for_dichotomy
#check Frankl.Literature.conditional_frequency_partition_for_dichotomy

#print axioms Frankl.Literature.long_dyadic_boundary_complement_and_low_range_ratios
#check Frankl.Literature.long_dyadic_boundary_complement_and_low_range_ratios

#print axioms Frankl.Literature.long_finite_face_column_bound_and_equality
#check Frankl.Literature.long_finite_face_column_bound_and_equality

#print axioms Frankl.Literature.binomial_sum_lower_weight_step
#check Frankl.Literature.binomial_sum_lower_weight_step

#print axioms Frankl.Literature.exterior_fiber_share_aggregation_yields_support_abundant
#check Frankl.Literature.exterior_fiber_share_aggregation_yields_support_abundant

#print axioms Frankl.Literature.long_cert_scan_prefix_invariant
#check Frankl.Literature.long_cert_scan_prefix_invariant

#print axioms Frankl.Literature.union_closed_insert_of_immediate_predecessors
#check Frankl.Literature.union_closed_insert_of_immediate_predecessors

#print axioms Frankl.Literature.minimal_member_union_fiber_card_eq_one
#check Frankl.Literature.minimal_member_union_fiber_card_eq_one

#print axioms Frankl.Literature.long_increasing_event_upward_variation_bound_and_equality
#check Frankl.Literature.long_increasing_event_upward_variation_bound_and_equality

#print axioms Frankl.Literature.union_pair_single_pivot_fibre_count_strict_gain
#check Frankl.Literature.union_pair_single_pivot_fibre_count_strict_gain

#print axioms Frankl.Literature.left_modular_join_irreducible_pair_half_bound
#check Frankl.Literature.left_modular_join_irreducible_pair_half_bound

#print axioms Frankl.Literature.long_seven_coordinate_weighted_complete_order_density_bound
#check Frankl.Literature.long_seven_coordinate_weighted_complete_order_density_bound

#print axioms Frankl.Literature.vfc_base_weight_share_from_union_product_certificate
#check Frankl.Literature.vfc_base_weight_share_from_union_product_certificate

#print axioms Frankl.Literature.fc_nonfc_covering_subset_isomorphism_and_empty_erasure
#check Frankl.Literature.fc_nonfc_covering_subset_isomorphism_and_empty_erasure

#print axioms Frankl.Literature.distinct_union_apex_bounds_tent_intersection_card
#check Frankl.Literature.distinct_union_apex_bounds_tent_intersection_card

#print axioms Frankl.Literature.long_strict_signs_force_complete_minimizing_order
#check Frankl.Literature.long_strict_signs_force_complete_minimizing_order

#print axioms Frankl.Literature.fc_and_nonfc_covering_preserve_the_claimed_status
#check Frankl.Literature.fc_and_nonfc_covering_preserve_the_claimed_status

#print axioms Frankl.Literature.long_generator_class_omissions_eq_internal_edges_and_le_popcount
#check Frankl.Literature.long_generator_class_omissions_eq_internal_edges_and_le_popcount

#print axioms Frankl.Literature.projection_inside_nonfull_pair
#check Frankl.Literature.projection_inside_nonfull_pair

#print axioms Frankl.Literature.long_table_d_stage_zero_block_tightening
#check Frankl.Literature.long_table_d_stage_zero_block_tightening

#print axioms Frankl.Literature.long_small_downward_shadow_layer_bounds
#check Frankl.Literature.long_small_downward_shadow_layer_bounds

#print axioms Frankl.Literature.counterexample_top_has_two_lower_covers
#check Frankl.Literature.counterexample_top_has_two_lower_covers

#print axioms Frankl.Literature.strict_majority_after_erasing_empty_implies_abundant
#check Frankl.Literature.strict_majority_after_erasing_empty_implies_abundant

#print axioms Frankl.Literature.minimal_counterexample_chain_card_le_principal_filter
#check Frankl.Literature.minimal_counterexample_chain_card_le_principal_filter

#print axioms Frankl.Literature.long_chosen_ideal_generator_classes_and_normalized_prefix_data
#check Frankl.Literature.long_chosen_ideal_generator_classes_and_normalized_prefix_data

#print axioms Frankl.Literature.iso_representing_collection_preserves_fc_nonfc_and_joint_cover
#check Frankl.Literature.iso_representing_collection_preserves_fc_nonfc_and_joint_cover

#print axioms Frankl.Literature.fc_iff_closure_fc
#check Frankl.Literature.fc_iff_closure_fc

#print axioms Frankl.Literature.projected_member_count_eq_freq_of_not_mem_removed
#check Frankl.Literature.projected_member_count_eq_freq_of_not_mem_removed

#print axioms Frankl.Literature.long_analytic_table_b_caps_and_covered_through_five_twentyfourths
#check Frankl.Literature.long_analytic_table_b_caps_and_covered_through_five_twentyfourths

#print axioms Frankl.Literature.longcert_a02_grid_slack_and_ratio_exact
#check Frankl.Literature.longcert_a02_grid_slack_and_ratio_exact

#print axioms Frankl.Literature.doubly_irreducible_principal_filter_exact_half_plus_one
#check Frankl.Literature.doubly_irreducible_principal_filter_exact_half_plus_one

#print axioms Frankl.Literature.long_g01_inherited_ratio_profile_and_cap_interface
#check Frankl.Literature.long_g01_inherited_ratio_profile_and_cap_interface

#print axioms Frankl.Literature.long_ordered_affine_chain_rounds_to_knots
#check Frankl.Literature.long_ordered_affine_chain_rounds_to_knots

#print axioms Frankl.Literature.long_first_fitting_range_and_inherited_boundary_ratio
#check Frankl.Literature.long_first_fitting_range_and_inherited_boundary_ratio

#print axioms Frankl.Literature.nonprivate_basis_support_ge_two_and_coatom_identity
#check Frankl.Literature.nonprivate_basis_support_ge_two_and_coatom_identity

#print axioms Frankl.Literature.binary_entropy_qder_sign_cleared_integer
#check Frankl.Literature.binary_entropy_qder_sign_cleared_integer

#print axioms Frankl.Literature.long_missing_top_augmentation_makes_signs_strict
#check Frankl.Literature.long_missing_top_augmentation_makes_signs_strict

#print axioms Frankl.Literature.maximal_stable_ordered_pair_count_le_stable_pair_count
#check Frankl.Literature.maximal_stable_ordered_pair_count_le_stable_pair_count

#print axioms Frankl.Literature.long_seven_eight_complete_order_exclusion_from_thresholds
#check Frankl.Literature.long_seven_eight_complete_order_exclusion_from_thresholds

#print axioms Frankl.Literature.long_full_cube_compression
#check Frankl.Literature.long_full_cube_compression

#print axioms Frankl.Literature.sum_card_eq_support_sum_freq
#check Frankl.Literature.sum_card_eq_support_sum_freq

#print axioms Frankl.Literature.minimal_counterexample_at_most_one_doubly_irreducible
#check Frankl.Literature.minimal_counterexample_at_most_one_doubly_irreducible

#print axioms Frankl.Literature.missing_generator_three_collection_inclusion_exclusion
#check Frankl.Literature.missing_generator_three_collection_inclusion_exclusion

#print axioms Frankl.Literature.recursive_incremental_enumeration_is_iso_basis
#check Frankl.Literature.recursive_incremental_enumeration_is_iso_basis

#print axioms Frankl.Literature.freq_sum_lower_bound_with_eq2_bound
#check Frankl.Literature.freq_sum_lower_bound_with_eq2_bound

#print axioms Frankl.Literature.lemma15_failure_event_finset_cover_bound
#check Frankl.Literature.lemma15_failure_event_finset_cover_bound

#print axioms Frankl.Literature.long_scaled_integer_prefix_certificate_bounds_real_leaf
#check Frankl.Literature.long_scaled_integer_prefix_certificate_bounds_real_leaf

#print axioms Frankl.Literature.long_late_section_telescope_and_remainder_bound
#check Frankl.Literature.long_late_section_telescope_and_remainder_bound

#print axioms Frankl.Literature.long_weighted_row_sum_bound_of_relative_ideals
#check Frankl.Literature.long_weighted_row_sum_bound_of_relative_ideals

#print axioms Frankl.Literature.binomial_upper_tail_ge_half_bound
#check Frankl.Literature.binomial_upper_tail_ge_half_bound

#print axioms Frankl.Literature.long_finite_cut_average_and_tail_reduction
#check Frankl.Literature.long_finite_cut_average_and_tail_reduction

#print axioms Frankl.Literature.po_rational_weighted_frequency_iff_signed_balance
#check Frankl.Literature.po_rational_weighted_frequency_iff_signed_balance

#print axioms Frankl.Literature.fc_chain_reachable_target_card_le
#check Frankl.Literature.fc_chain_reachable_target_card_le

#print axioms Frankl.Literature.minimal_counterexample_meet_irreducible_not_below_join_irreducible
#check Frankl.Literature.minimal_counterexample_meet_irreducible_not_below_join_irreducible

#print axioms Frankl.Literature.long_analytical_six_table_coverage_from_residual_ranges
#check Frankl.Literature.long_analytical_six_table_coverage_from_residual_ranges

#print axioms Frankl.Literature.long_analytic_table_e_caps_and_e_c_residual_tails
#check Frankl.Literature.long_analytic_table_e_caps_and_e_c_residual_tails

#print axioms Frankl.Literature.long_integer_knot_aggregate_cut_interpolation
#check Frankl.Literature.long_integer_knot_aggregate_cut_interpolation

#print axioms Frankl.Literature.minimal_counterexample_join_irreducible_below_majority_of_meet_irreducibles
#check Frankl.Literature.minimal_counterexample_join_irreducible_below_majority_of_meet_irreducibles

#print axioms Frankl.Literature.long_dyadic_popcount_and_truncated_coefficient_chord
#check Frankl.Literature.long_dyadic_popcount_and_truncated_coefficient_chord

#print axioms Frankl.Literature.long_dyadic_block_reciprocal_chord_summation
#check Frankl.Literature.long_dyadic_block_reciprocal_chord_summation

#print axioms Frankl.Literature.long_gridnum_knot_membership_iff
#check Frankl.Literature.long_gridnum_knot_membership_iff

#print axioms Frankl.Literature.tail_weighted_prefix_sum_identity
#check Frankl.Literature.tail_weighted_prefix_sum_identity

#print axioms Frankl.Literature.long_small_shadow_weighted_section_score_caps
#check Frankl.Literature.long_small_shadow_weighted_section_score_caps

#print axioms Frankl.Literature.negative_share_search_false_implies_nonnegative_share
#check Frankl.Literature.negative_share_search_false_implies_nonnegative_share

#print axioms Frankl.Literature.two_support_rigidity_residual_count_ge_seven
#check Frankl.Literature.two_support_rigidity_residual_count_ge_seven

#print axioms Frankl.Literature.uc_coordinate_erase_image
#check Frankl.Literature.uc_coordinate_erase_image

#print axioms Frankl.Literature.long_table_d_first_affine_defect_improvement
#check Frankl.Literature.long_table_d_first_affine_defect_improvement

#print axioms Frankl.Literature.ssn_false_nonnegative_share_of_fc_closed_uc_family
#check Frankl.Literature.ssn_false_nonnegative_share_of_fc_closed_uc_family

#print axioms Frankl.Literature.long_real_mixture_coefficient_tail_cap_from_bit_sums
#check Frankl.Literature.long_real_mixture_coefficient_tail_cap_from_bit_sums

#print axioms Frankl.Literature.long_table_d_integer_cut_expansion
#check Frankl.Literature.long_table_d_integer_cut_expansion

#print axioms Frankl.Literature.section8_pointwise_cut_indicator_identity
#check Frankl.Literature.section8_pointwise_cut_indicator_identity

#print axioms Frankl.Literature.minimal_counterexample_incomparables_of_internal_element_not_chain
#check Frankl.Literature.minimal_counterexample_incomparables_of_internal_element_not_chain

#print axioms Frankl.Literature.long_dyadic_boundary_arithmetic_and_lower_bounds
#check Frankl.Literature.long_dyadic_boundary_arithmetic_and_lower_bounds

#print axioms Frankl.Literature.long_monotone_superlevel_variation_and_equality
#check Frankl.Literature.long_monotone_superlevel_variation_and_equality

#print axioms Frankl.Literature.long_theorem_two_from_local_six_row_law
#check Frankl.Literature.long_theorem_two_from_local_six_row_law

#print axioms Frankl.Literature.long_finite_cube_capped_boundary_sub_two_truncated_mass
#check Frankl.Literature.long_finite_cube_capped_boundary_sub_two_truncated_mass

#print axioms Frankl.Literature.separating_monotone_of_finset_subset
#check Frankl.Literature.separating_monotone_of_finset_subset

#print axioms Frankl.Literature.psi_integer_normalization_eq_real_recurrence
#check Frankl.Literature.psi_integer_normalization_eq_real_recurrence

#print axioms Frankl.Literature.long_real_equation_nine_from_local_threshold_scores
#check Frankl.Literature.long_real_equation_nine_from_local_threshold_scores

#print axioms Frankl.Literature.closure_agreement_preserves_forces_support_winner
#check Frankl.Literature.closure_agreement_preserves_forces_support_winner

#print axioms Frankl.Literature.five_private_coordinates_nonempty_on_member
#check Frankl.Literature.five_private_coordinates_nonempty_on_member

#print axioms Frankl.Literature.long_aligned_dyadic_block_popcount_identity_and_increment_bounds
#check Frankl.Literature.long_aligned_dyadic_block_popcount_identity_and_increment_bounds

#print axioms Frankl.Literature.long_grouped_monotone_support_inequality
#check Frankl.Literature.long_grouped_monotone_support_inequality

#print axioms Frankl.Literature.union_representation_counts_positive_and_sum
#check Frankl.Literature.union_representation_counts_positive_and_sum

#print axioms Frankl.Literature.empty_erase_preserves_forces_support_winner
#check Frankl.Literature.empty_erase_preserves_forces_support_winner

#print axioms Frankl.Literature.finite_iid_bar_product_expectation
#check Frankl.Literature.finite_iid_bar_product_expectation

#print axioms Frankl.Literature.long_actual_profile_and_bit_sum_certificate_leaf_soundness
#check Frankl.Literature.long_actual_profile_and_bit_sum_certificate_leaf_soundness

#print axioms Frankl.Literature.cov_all_of_irred_subfamily_same_closure
#check Frankl.Literature.cov_all_of_irred_subfamily_same_closure

#print axioms Frankl.Literature.frankl_weighted_average_criterion
#check Frankl.Literature.frankl_weighted_average_criterion

#print axioms Frankl.Literature.long_table_d_stage_one_block_tightening
#check Frankl.Literature.long_table_d_stage_one_block_tightening

#print axioms Frankl.Literature.generated_member_outside_assembles_subfamily_omitting_self
#check Frankl.Literature.generated_member_outside_assembles_subfamily_omitting_self

#print axioms Frankl.Literature.long_proposition_six_chosen_section_ideal_cut_bound
#check Frankl.Literature.long_proposition_six_chosen_section_ideal_cut_bound

#print axioms Frankl.Literature.hypercube_union_coverage_and_disjoint_bases
#check Frankl.Literature.hypercube_union_coverage_and_disjoint_bases

#print axioms Frankl.Literature.critical_pair_missing_point_frequency_lower_bound
#check Frankl.Literature.critical_pair_missing_point_frequency_lower_bound

#print axioms Frankl.Literature.cycle_member_proper_subsets_are_realized_intersections
#check Frankl.Literature.cycle_member_proper_subsets_are_realized_intersections

#print axioms Frankl.Literature.frankl_of_nonnegative_hyper_shares
#check Frankl.Literature.frankl_of_nonnegative_hyper_shares

#print axioms Frankl.Literature.long_complete_order_exclusion_from_local_six_row_law
#check Frankl.Literature.long_complete_order_exclusion_from_local_six_row_law

#print axioms Frankl.Literature.long_analytic_small_mass_caps_for_tables_d_g_b
#check Frankl.Literature.long_analytic_small_mass_caps_for_tables_d_g_b

#print axioms Frankl.Literature.long_dyadic_defect_nested_normalization
#check Frankl.Literature.long_dyadic_defect_nested_normalization

#print axioms Frankl.Literature.min_card_antichain_member_singleton_extension_in_min_upper_shade
#check Frankl.Literature.min_card_antichain_member_singleton_extension_in_min_upper_shade

#print axioms Frankl.Literature.generated_biunion_family_is_union_closed
#check Frankl.Literature.generated_biunion_family_is_union_closed

#print axioms Frankl.Literature.long_six_bit_first_section_triple_count_bound
#check Frankl.Literature.long_six_bit_first_section_triple_count_bound

#print axioms Frankl.Literature.separating_iff_without_element_unions_ne
#check Frankl.Literature.separating_iff_without_element_unions_ne

#print axioms Frankl.Literature.forces_support_winner_iff_erase_empty
#check Frankl.Literature.forces_support_winner_iff_erase_empty

#print axioms Frankl.Literature.longcert_d_row_endpoint_ratio_precondition
#check Frankl.Literature.longcert_d_row_endpoint_ratio_precondition

#print axioms Frankl.Literature.lemma5_weighted_concavity_redistribution_core
#check Frankl.Literature.lemma5_weighted_concavity_redistribution_core

#print axioms Frankl.Literature.sublattice_member_eq_least_union_biUnion_least_containers
#check Frankl.Literature.sublattice_member_eq_least_union_biUnion_least_containers

#print axioms Frankl.Literature.long_table_d_fourth_affine_defect_improvement
#check Frankl.Literature.long_table_d_fourth_affine_defect_improvement

#print axioms Frankl.Literature.long_linear_defect_criterion_and_table_a_first_range
#check Frankl.Literature.long_linear_defect_criterion_and_table_a_first_range

#print axioms Frankl.Literature.long_dyadic_defect_lower_envelope_and_affine_interval
#check Frankl.Literature.long_dyadic_defect_lower_envelope_and_affine_interval

#print axioms Frankl.Literature.long_integer_block_reciprocal_chord_summation
#check Frankl.Literature.long_integer_block_reciprocal_chord_summation

#print axioms Frankl.Literature.long_analytic_integer_row_combination_cancellation_and_range_evaluation
#check Frankl.Literature.long_analytic_integer_row_combination_cancellation_and_range_evaluation

#print axioms Frankl.Literature.long_normalized_integer_row_two_endpoint_score_principle
#check Frankl.Literature.long_normalized_integer_row_two_endpoint_score_principle

#print axioms Frankl.Literature.long_sum_sign_transfer_and_column_with_capped_boundary
#check Frankl.Literature.long_sum_sign_transfer_and_column_with_capped_boundary

#print axioms Frankl.Literature.long_table_d_third_affine_defect_improvement
#check Frankl.Literature.long_table_d_third_affine_defect_improvement

#print axioms Frankl.Literature.long_zero_cross_transfer_forces_stopped_prefix_saturation
#check Frankl.Literature.long_zero_cross_transfer_forces_stopped_prefix_saturation

#print axioms Frankl.Literature.minimal_hitting_set_card_power_bound
#check Frankl.Literature.minimal_hitting_set_card_power_bound

#print axioms Frankl.Literature.card_no_strict_subset_between_bounded_and_fixed_rank_families
#check Frankl.Literature.card_no_strict_subset_between_bounded_and_fixed_rank_families

#print axioms Frankl.Literature.long_dyadic_boundary_paired_fifth_density_bound
#check Frankl.Literature.long_dyadic_boundary_paired_fifth_density_bound

#print axioms Frankl.Literature.long_generator_mass_and_omission_aggregation
#check Frankl.Literature.long_generator_mass_and_omission_aggregation

#print axioms Frankl.Literature.finite_prefix_mixture_expectation_mem_unit_interval
#check Frankl.Literature.finite_prefix_mixture_expectation_mem_unit_interval

#print axioms Frankl.Literature.realised_intersections_closed_under_binary_inter
#check Frankl.Literature.realised_intersections_closed_under_binary_inter

#print axioms Frankl.Literature.long_early_threshold_caps_from_local_six_row_law
#check Frankl.Literature.long_early_threshold_caps_from_local_six_row_law

#print axioms Frankl.Literature.getnfc_pending_computations_terminate
#check Frankl.Literature.getnfc_pending_computations_terminate

#print axioms Frankl.Literature.ideal_family_has_rare_vertex
#check Frankl.Literature.ideal_family_has_rare_vertex

#print axioms Frankl.Literature.positive_weighted_share_yields_support_abundant
#check Frankl.Literature.positive_weighted_share_yields_support_abundant

#print axioms Frankl.Literature.long_executable_grouped_integer_support_with_shift
#check Frankl.Literature.long_executable_grouped_integer_support_with_shift

#print axioms Frankl.Literature.fiber_cover_excludes_a_problematic_member
#check Frankl.Literature.fiber_cover_excludes_a_problematic_member

#print axioms Frankl.Literature.irreducible_families_eq_of_equal_generated_union_closure
#check Frankl.Literature.irreducible_families_eq_of_equal_generated_union_closure

#print axioms Frankl.Literature.long_integer_grouped_monotone_support_with_shift
#check Frankl.Literature.long_integer_grouped_monotone_support_with_shift

#print axioms Frankl.Literature.long_dyadic_endpoint_tests_bound_adjusted_cut_mixture
#check Frankl.Literature.long_dyadic_endpoint_tests_bound_adjusted_cut_mixture

#print axioms Frankl.Literature.long_section8_cut_probability_cumulative_emix_identity
#check Frankl.Literature.long_section8_cut_probability_cumulative_emix_identity

#print axioms Frankl.Literature.long_aligned_endpoint_rate_shifts_and_increment_bounds
#check Frankl.Literature.long_aligned_endpoint_rate_shifts_and_increment_bounds

#print axioms Frankl.Literature.join_irreducible_remains_in_deleted_subposet
#check Frankl.Literature.join_irreducible_remains_in_deleted_subposet

#print axioms Frankl.Literature.longcert_a15_first_left_leaf_cut_evidence
#check Frankl.Literature.longcert_a15_first_left_leaf_cut_evidence

#print axioms Frankl.Literature.long_finite_boundary_layer_identity
#check Frankl.Literature.long_finite_boundary_layer_identity

#print axioms Frankl.Literature.long_pair_compression_oriented_square_contraction
#check Frankl.Literature.long_pair_compression_oriented_square_contraction

#print axioms Frankl.Literature.tilted_union_support_fibre_pair_counts
#check Frankl.Literature.tilted_union_support_fibre_pair_counts

#print axioms Frankl.Literature.long_single_coordinate_cube_compression
#check Frankl.Literature.long_single_coordinate_cube_compression

#print axioms Frankl.Literature.fixed_exterior_trace_admissible
#check Frankl.Literature.fixed_exterior_trace_admissible

#print axioms Frankl.Literature.minimal_two_good_realizes_every_trace
#check Frankl.Literature.minimal_two_good_realizes_every_trace

#print axioms Frankl.Literature.flexible_noncovered_member_trace_count_two_le
#check Frankl.Literature.flexible_noncovered_member_trace_count_two_le

#print axioms Frankl.Literature.maximal_independent_extension_injective_on_left_trace
#check Frankl.Literature.maximal_independent_extension_injective_on_left_trace

#print axioms Frankl.Literature.long_six_bit_row_count_identity_and_weighted_score_bound
#check Frankl.Literature.long_six_bit_row_count_identity_and_weighted_score_bound

#print axioms Frankl.Literature.hu_staircase_coordinate_avoiding_unions
#check Frankl.Literature.hu_staircase_coordinate_avoiding_unions

#print axioms Frankl.Literature.admissible_nat_share_certificate_yields_union_abundant
#check Frankl.Literature.admissible_nat_share_certificate_yields_union_abundant

#print axioms Frankl.Literature.long_dyadic_boundary_quarter_identities_and_c_e_ratios
#check Frankl.Literature.long_dyadic_boundary_quarter_identities_and_c_e_ratios

#print axioms Frankl.Literature.long_finite_threshold_score_lift_and_mass_sign_bridge
#check Frankl.Literature.long_finite_threshold_score_lift_and_mass_sign_bridge

#print axioms Frankl.Literature.minimal_separating_counterexample_card_odd
#check Frankl.Literature.minimal_separating_counterexample_card_odd

#print axioms Frankl.Literature.long_table_d_stage_three_block_tightening
#check Frankl.Literature.long_table_d_stage_three_block_tightening

#print axioms Frankl.Literature.dyadic_popcount_prefix_sum_identity
#check Frankl.Literature.dyadic_popcount_prefix_sum_identity

#print axioms Frankl.Literature.scaled_random_bipartite_bad_mass_le_tail
#check Frankl.Literature.scaled_random_bipartite_bad_mass_le_tail

#print axioms Frankl.Literature.long_table_c_residual_finite_cut_reduction_to_leading_masses
#check Frankl.Literature.long_table_c_residual_finite_cut_reduction_to_leading_masses

#print axioms Frankl.Literature.long_uniform_score_after_truncated_boundary_transfer
#check Frankl.Literature.long_uniform_score_after_truncated_boundary_transfer

#print axioms Frankl.Literature.generator_count_growth_on_adjunction
#check Frankl.Literature.generator_count_growth_on_adjunction

#print axioms Frankl.Literature.exists_negative_set_share_of_negative_frequency_share
#check Frankl.Literature.exists_negative_set_share_of_negative_frequency_share

#print axioms Frankl.Literature.long_a_b_c_e_covered_from_initial_caps_and_later_tails
#check Frankl.Literature.long_a_b_c_e_covered_from_initial_caps_and_later_tails

#print axioms Frankl.Literature.meet_image_injective_above_join_under_interval_modularity
#check Frankl.Literature.meet_image_injective_above_join_under_interval_modularity

#print axioms Frankl.Literature.singleton_absent_has_distinct_dominator
#check Frankl.Literature.singleton_absent_has_distinct_dominator

#print axioms Frankl.Literature.uniform_share_certificate_for_four_set_vfc
#check Frankl.Literature.uniform_share_certificate_for_four_set_vfc

#print axioms Frankl.Literature.prop5_fc_inequalities_valid_for_closed_support
#check Frankl.Literature.prop5_fc_inequalities_valid_for_closed_support

#print axioms Frankl.Literature.cor51_bx_disjoint_trace_threshold_lower_bound
#check Frankl.Literature.cor51_bx_disjoint_trace_threshold_lower_bound

#print axioms Frankl.Literature.saturated_boolean_fibers_from_five_private_coordinates
#check Frankl.Literature.saturated_boolean_fibers_from_five_private_coordinates

#print axioms Frankl.Literature.long_dyadic_averaged_defect_interval_lift
#check Frankl.Literature.long_dyadic_averaged_defect_interval_lift

#print axioms Frankl.Literature.long_projected_threshold_score_and_next_pivot_geometry
#check Frankl.Literature.long_projected_threshold_score_and_next_pivot_geometry

#print axioms Frankl.Literature.long_cut_tau_split_weight_identity
#check Frankl.Literature.long_cut_tau_split_weight_identity

#print axioms Frankl.Literature.square_le_of_le_nat_sqrt
#check Frankl.Literature.square_le_of_le_nat_sqrt

#print axioms Frankl.Literature.chord_crossmul_forces_right_secant_le
#check Frankl.Literature.chord_crossmul_forces_right_secant_le

#print axioms Frankl.Literature.long_dyadic_profile_iff_increasing_event_bound
#check Frankl.Literature.long_dyadic_profile_iff_increasing_event_bound

#print axioms Frankl.Literature.uniform_prefix_fiber_card_of_coordinate_lift
#check Frankl.Literature.uniform_prefix_fiber_card_of_coordinate_lift

#print axioms Frankl.Literature.long_bounded_half_interval_twice_popcount_sum_bound
#check Frankl.Literature.long_bounded_half_interval_twice_popcount_sum_bound

#print axioms Frankl.Literature.family_share_eq_double_weight_minus_total_card
#check Frankl.Literature.family_share_eq_double_weight_minus_total_card

#print axioms Frankl.Literature.incremental_filtered_product_enumeration
#check Frankl.Literature.incremental_filtered_product_enumeration

#print axioms Frankl.Literature.long_table_e_exact_adjusted_tail_and_six_mass_reduction
#check Frankl.Literature.long_table_e_exact_adjusted_tail_and_six_mass_reduction

#print axioms Frankl.Literature.upper_interval_half_bound_of_top_join_card_le
#check Frankl.Literature.upper_interval_half_bound_of_top_join_card_le

#print axioms Frankl.Literature.long_seven_coordinate_chosen_first_section_score_bound
#check Frankl.Literature.long_seven_coordinate_chosen_first_section_score_bound

#print axioms Frankl.Literature.meet_closed_coat_union_low_frequency_witness
#check Frankl.Literature.meet_closed_coat_union_low_frequency_witness

#print axioms Frankl.Literature.long_partition_conclusion_from_separated_weighted_cube_case
#check Frankl.Literature.long_partition_conclusion_from_separated_weighted_cube_case

#print axioms Frankl.Literature.long_shadow_generator_sign_and_truncation_antitone
#check Frankl.Literature.long_shadow_generator_sign_and_truncation_antitone

#print axioms Frankl.Literature.longcert_a01_scaled_cut_matrix_and_dp_bound
#check Frankl.Literature.longcert_a01_scaled_cut_matrix_and_dp_bound

#print axioms Frankl.Literature.long_table_e_six_mass_exact_linear_certificate
#check Frankl.Literature.long_table_e_six_mass_exact_linear_certificate

#print axioms Frankl.Literature.long_forcing_event_boundary_equality_gives_optimal_complement
#check Frankl.Literature.long_forcing_event_boundary_equality_gives_optimal_complement

#print axioms Frankl.Literature.long_table_d_stage_four_block_tightening
#check Frankl.Literature.long_table_d_stage_four_block_tightening

#print axioms Frankl.Literature.minimal_counterexample_meet_irreducible_has_exact_half_filter_below
#check Frankl.Literature.minimal_counterexample_meet_irreducible_has_exact_half_filter_below

#print axioms Frankl.Literature.union_closed_union_point_slice
#check Frankl.Literature.union_closed_union_point_slice

#print axioms Frankl.Literature.long_twin_erasure_partition_algebra_lift
#check Frankl.Literature.long_twin_erasure_partition_algebra_lift

#print axioms Frankl.Literature.long_weighted_section_row_partition_identity
#check Frankl.Literature.long_weighted_section_row_partition_identity

#print axioms Frankl.Literature.long_terminal_cap_and_first_omitted_difference
#check Frankl.Literature.long_terminal_cap_and_first_omitted_difference

#print axioms Frankl.Literature.longcert_a09_depth5_ratio_tightness_witness
#check Frankl.Literature.longcert_a09_depth5_ratio_tightness_witness

#print axioms Frankl.Literature.optimal_trace_intersection_singleton_and_full_union
#check Frankl.Literature.optimal_trace_intersection_singleton_and_full_union

#print axioms Frankl.Literature.three_trace_normal_form_on_missing_coordinates
#check Frankl.Literature.three_trace_normal_form_on_missing_coordinates

#print axioms Frankl.Literature.long_cube_coordinate_update_directional_variation
#check Frankl.Literature.long_cube_coordinate_update_directional_variation

#print axioms Frankl.Literature.minimal_counterexample_join_irreducible_below_two_meet_irreducibles
#check Frankl.Literature.minimal_counterexample_join_irreducible_below_two_meet_irreducibles

#print axioms Frankl.Literature.d_farkas_dual_certificate_infeasible
#check Frankl.Literature.d_farkas_dual_certificate_infeasible

#print axioms Frankl.Literature.exists_irreducible_subfamily_same_generated_closure
#check Frankl.Literature.exists_irreducible_subfamily_same_generated_closure

#print axioms Frankl.Literature.ideal_deletion_preserves_ideal
#check Frankl.Literature.ideal_deletion_preserves_ideal

#print axioms Frankl.Literature.hyper_share_eq_projection_share_of_zero_on_base
#check Frankl.Literature.hyper_share_eq_projection_share_of_zero_on_base

#print axioms Frankl.Literature.finite_tail_union_strict_descent_of_uc
#check Frankl.Literature.finite_tail_union_strict_descent_of_uc

#print axioms Frankl.Literature.longcert_a08_grid_slack_and_ratio_exact
#check Frankl.Literature.longcert_a08_grid_slack_and_ratio_exact

#print axioms Frankl.Literature.critical_pair_parity_and_double_presence_lower_bound
#check Frankl.Literature.critical_pair_parity_and_double_presence_lower_bound

#print axioms Frankl.Literature.three_trace_layer_closure_and_exact_counts
#check Frankl.Literature.three_trace_layer_closure_and_exact_counts

#print axioms Frankl.Literature.long_unprefixed_column_estimate_all_truncations
#check Frankl.Literature.long_unprefixed_column_estimate_all_truncations

#print axioms Frankl.Literature.long_table_a_first_range_finite_cut_le_cap
#check Frankl.Literature.long_table_a_first_range_finite_cut_le_cap

#print axioms Frankl.Literature.long_ordered_real_chain_reaches_compatible_certificate_leaf
#check Frankl.Literature.long_ordered_real_chain_reaches_compatible_certificate_leaf

#print axioms Frankl.Literature.long_uniform_normalized_finite_cut_with_terminal_defect
#check Frankl.Literature.long_uniform_normalized_finite_cut_with_terminal_defect

#print axioms Frankl.Literature.long_capped_reciprocal_and_absolute_drop_layer_identities
#check Frankl.Literature.long_capped_reciprocal_and_absolute_drop_layer_identities

#print axioms Frankl.Literature.long_dyadic_boundary_coefficient_ratios
#check Frankl.Literature.long_dyadic_boundary_coefficient_ratios

#print axioms Frankl.Literature.cleared_denominator_exponential_eventually_crosses_fixed_threshold
#check Frankl.Literature.cleared_denominator_exponential_eventually_crosses_fixed_threshold

#print axioms Frankl.Literature.long_theorem_two_reduction_to_actual_early_uniform_scores
#check Frankl.Literature.long_theorem_two_reduction_to_actual_early_uniform_scores

#print axioms Frankl.Literature.lemma14_lower_layer_upward_shade_antichain
#check Frankl.Literature.lemma14_lower_layer_upward_shade_antichain

#print axioms Frankl.Literature.uniform_pair_union_frequency_count
#check Frankl.Literature.uniform_pair_union_frequency_count

#print axioms Frankl.Literature.minimal_subset_step_witness
#check Frankl.Literature.minimal_subset_step_witness

#print axioms Frankl.Literature.merge_two_nonzero_support_points_decreases_card
#check Frankl.Literature.merge_two_nonzero_support_points_decreases_card

#print axioms Frankl.Literature.irreducible_unique_of_mutually_dependent_families
#check Frankl.Literature.irreducible_unique_of_mutually_dependent_families

#print axioms Frankl.Literature.iso_cover_filtered_product_of_incremented_count
#check Frankl.Literature.iso_cover_filtered_product_of_incremented_count

#print axioms Frankl.Literature.finite_chi_square_expansion_identity
#check Frankl.Literature.finite_chi_square_expansion_identity

#print axioms Frankl.Literature.deleting_element_leaves_lattice_iff_unique_cover
#check Frankl.Literature.deleting_element_leaves_lattice_iff_unique_cover

#print axioms Frankl.Literature.cube_z_bound_to_y_bound_tail
#check Frankl.Literature.cube_z_bound_to_y_bound_tail

#print axioms Frankl.Literature.long_weighted_complementation_mass_and_sign_transport
#check Frankl.Literature.long_weighted_complementation_mass_and_sign_transport

#print axioms Frankl.Literature.pair_union_image_card_le_of_union_closed
#check Frankl.Literature.pair_union_image_card_le_of_union_closed

#print axioms Frankl.Literature.long_concrete_zero_truncation_stopped_prefix_and_empty_equality
#check Frankl.Literature.long_concrete_zero_truncation_stopped_prefix_and_empty_equality

#print axioms Frankl.Literature.height_two_union_closed_extremal_bound
#check Frankl.Literature.height_two_union_closed_extremal_bound

#print axioms Frankl.Literature.long_aligned_rate_correction_and_affine_multiplier_chord
#check Frankl.Literature.long_aligned_rate_correction_and_affine_multiplier_chord

#print axioms Frankl.Literature.large_single_trace_fiber_two_members_differ_outside_special_point
#check Frankl.Literature.large_single_trace_fiber_two_members_differ_outside_special_point

#print axioms Frankl.Literature.long_six_covered_ranges_imply_local_score_law
#check Frankl.Literature.long_six_covered_ranges_imply_local_score_law

#print axioms Frankl.Literature.minimal_counterexample_internal_element_has_three_incomparables
#check Frankl.Literature.minimal_counterexample_internal_element_has_three_incomparables

#print axioms Frankl.Literature.longcert_a06_first_left_leaf_cut_evidence
#check Frankl.Literature.longcert_a06_first_left_leaf_cut_evidence

#print axioms Frankl.Literature.cor_4_1_threshold_count_combination
#check Frankl.Literature.cor_4_1_threshold_count_combination

#print axioms Frankl.Literature.long_zero_truncation_raw_transfer_row_bound
#check Frankl.Literature.long_zero_truncation_raw_transfer_row_bound

#print axioms Frankl.Literature.averaging_bound_from_bounded_high_left_traces
#check Frankl.Literature.averaging_bound_from_bounded_high_left_traces

#print axioms Frankl.Literature.long_finite_profile_endpoint_tests_certify_dyadic_ratio
#check Frankl.Literature.long_finite_profile_endpoint_tests_certify_dyadic_ratio

#print axioms Frankl.Literature.integer_weighted_markov_high_parameter_mass_le_tenth
#check Frankl.Literature.integer_weighted_markov_high_parameter_mass_le_tenth

#print axioms Frankl.Literature.minimal_counterexample_join_irreducible_two_cover_extension
#check Frankl.Literature.minimal_counterexample_join_irreducible_two_cover_extension

#print axioms Frankl.Literature.long_analytic_table_c_full_cap_and_covered
#check Frankl.Literature.long_analytic_table_c_full_cap_and_covered

#print axioms Frankl.Literature.antichain_member_disjoint_from_level_upper_shade
#check Frankl.Literature.antichain_member_disjoint_from_level_upper_shade

#print axioms Frankl.Literature.four_member_private_cover_six_chain_dichotomy
#check Frankl.Literature.four_member_private_cover_six_chain_dichotomy

#print axioms Frankl.Literature.long_actual_dyadic_cut_aggregate_bound
#check Frankl.Literature.long_actual_dyadic_cut_aggregate_bound

#print axioms Frankl.Literature.long_saturated_projection_preserves_weighted_induction_hypotheses
#check Frankl.Literature.long_saturated_projection_preserves_weighted_induction_hypotheses

#print axioms Frankl.Literature.incremental_relation_preserved_by_injective_image
#check Frankl.Literature.incremental_relation_preserved_by_injective_image

#print axioms Frankl.Literature.doubly_irreducible_has_doubly_reducible_above
#check Frankl.Literature.doubly_irreducible_has_doubly_reducible_above

#print axioms Frankl.Literature.p38_even_family_union_closed
#check Frankl.Literature.p38_even_family_union_closed

#print axioms Frankl.Literature.uc_union_outcomes_card_le
#check Frankl.Literature.uc_union_outcomes_card_le

#print axioms Frankl.Literature.h_minimal_counterexample_avoiding_set_properties
#check Frankl.Literature.h_minimal_counterexample_avoiding_set_properties

#print axioms Frankl.Literature.closure_eq_self_nonempty_filter_union_iff_mem
#check Frankl.Literature.closure_eq_self_nonempty_filter_union_iff_mem

#print axioms Frankl.Literature.height_five_critical_pair_setup_no_four_chain
#check Frankl.Literature.height_five_critical_pair_setup_no_four_chain

#print axioms Frankl.Literature.longcert_a01_knot_and_slack_exact
#check Frankl.Literature.longcert_a01_knot_and_slack_exact

#print axioms Frankl.Literature.sum_left_freq_eq_sum_inter_card
#check Frankl.Literature.sum_left_freq_eq_sum_inter_card

#print axioms Frankl.Literature.long_dual_partition_conclusion_from_complete_order_exclusion
#check Frankl.Literature.long_dual_partition_conclusion_from_complete_order_exclusion

#print axioms Frankl.Literature.singleton_member_iff_two_le_freq_of_ideal_family
#check Frankl.Literature.singleton_member_iff_two_le_freq_of_ideal_family

#print axioms Frankl.Literature.exists_positive_subhalf_pivot_under_no_winner
#check Frankl.Literature.exists_positive_subhalf_pivot_under_no_winner

#print axioms Frankl.Literature.long_actual_chosen_ideal_arrays_satisfy_all_range_cuts
#check Frankl.Literature.long_actual_chosen_ideal_arrays_satisfy_all_range_cuts

#print axioms Frankl.Literature.long_aligned_reciprocal_chord_for_actual_cut_coefficient
#check Frankl.Literature.long_aligned_reciprocal_chord_for_actual_cut_coefficient

#print axioms Frankl.Literature.long_table_e_exact_dyadic_boundary_defect_lines
#check Frankl.Literature.long_table_e_exact_dyadic_boundary_defect_lines

#print axioms Frankl.Literature.acc_uc_iff_biUnion_mem
#check Frankl.Literature.acc_uc_iff_biUnion_mem

#print axioms Frankl.Literature.long_exact_d_g_b_dyadic_mixture_endpoint_caps
#check Frankl.Literature.long_exact_d_g_b_dyadic_mixture_endpoint_caps

#print axioms Frankl.Literature.long_empty_stopped_prefix_boundary_equality_forces_twins
#check Frankl.Literature.long_empty_stopped_prefix_boundary_equality_forces_twins

#print axioms Frankl.Literature.long_uniform_late_section_score_bound
#check Frankl.Literature.long_uniform_late_section_score_bound

#print axioms Frankl.Literature.long_cube_internal_edge_bound_and_exact_face_split
#check Frankl.Literature.long_cube_internal_edge_bound_and_exact_face_split

#print axioms Frankl.Literature.long_two_primal_clauses_from_dual_partition_conclusion
#check Frankl.Literature.long_two_primal_clauses_from_dual_partition_conclusion

#print axioms Frankl.Literature.long_table_e_six_mass_three_defect_cut_reduction
#check Frankl.Literature.long_table_e_six_mass_three_defect_cut_reduction

#print axioms Frankl.Literature.certificate_transport_under_universe_bijection
#check Frankl.Literature.certificate_transport_under_universe_bijection

#print axioms Frankl.Literature.long_aligned_block_integer_normalization
#check Frankl.Literature.long_aligned_block_integer_normalization

#print axioms Frankl.Literature.injective_point_image_of_nonmember_preserves_card_subset_and_nonmembership
#check Frankl.Literature.injective_point_image_of_nonmember_preserves_card_subset_and_nonmembership

#print axioms Frankl.Literature.single_maximal_stable_membership_forces_unstable_count
#check Frankl.Literature.single_maximal_stable_membership_forces_unstable_count

#print axioms Frankl.Literature.long_finite_greedy_shadow_order_exists
#check Frankl.Literature.long_finite_greedy_shadow_order_exists

#print axioms Frankl.Literature.subsets_lt_card_le_pow_right_card
#check Frankl.Literature.subsets_lt_card_le_pow_right_card

#print axioms Frankl.Literature.long_folded_profile_minorizes_dyadic_boundary
#check Frankl.Literature.long_folded_profile_minorizes_dyadic_boundary

#print axioms Frankl.Literature.uc_exists_largest_member_avoiding_point
#check Frankl.Literature.uc_exists_largest_member_avoiding_point

#print axioms Frankl.Literature.up_compression_inverse_preserves_chain
#check Frankl.Literature.up_compression_inverse_preserves_chain

#print axioms Frankl.Literature.longcert_a03_grid_ratio_and_boundary_slack_exact
#check Frankl.Literature.longcert_a03_grid_ratio_and_boundary_slack_exact

#print axioms Frankl.Literature.long_mixture_linear_defect_criterion_with_exact_finite_remainder
#check Frankl.Literature.long_mixture_linear_defect_criterion_with_exact_finite_remainder

#print axioms Frankl.Literature.corollary1_maxfreq_dominating_S_freq_m_minus_one
#check Frankl.Literature.corollary1_maxfreq_dominating_S_freq_m_minus_one

#print axioms Frankl.Literature.technical_subcube_doubled_weight_le_second_max
#check Frankl.Literature.technical_subcube_doubled_weight_le_second_max

#print axioms Frankl.Literature.uc_singleton_member_abundant
#check Frankl.Literature.uc_singleton_member_abundant

#print axioms Frankl.Literature.long_first_fitting_range_supplies_actual_chosen_ideal_cuts
#check Frankl.Literature.long_first_fitting_range_supplies_actual_chosen_ideal_cuts

#print axioms Frankl.Literature.lemma1_second_triple_through_missing_point
#check Frankl.Literature.lemma1_second_triple_through_missing_point
