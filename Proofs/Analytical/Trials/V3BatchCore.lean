import LongTargets
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_signed_integer_endpoint_common_scaling_equality (n : ℕ) (N j : ℕ → ℕ) (hNj : ∀ i < n, N i * j i = 23063040)
        (W alpha H C M kappa : ℤ) (V T Q m b : ℕ → ℤ) (Y : ℕ → ℝ) :
        (fun (Cfix : ℤ) (d : ℕ → ℤ) =>
          (Cfix : ℝ) / 3538649694055956480000000000000 +
            (∑ i ∈ Finset.range n, ((d i : ℝ) / 58977494900932608000000000) * Y i) =
          (W : ℝ) * ((((alpha : ℝ) / 3 + 7) * ((H : ℝ) / 96)) / 512 - (M : ℝ) / 2000) +
            ((kappa : ℝ) / 10000000) * ((H : ℝ) / 96) +
            (∑ i ∈ Finset.range n, (Q i : ℝ) * ((b i : ℝ) / 6144000000000) / (N i : ℝ)) +
            (∑ i ∈ Finset.range n,
              (((V i : ℝ) / (3 * (N i : ℝ) ^ 2) + ((C : ℝ) / 11088) * (T i : ℝ) / (N i : ℝ) ^ 2 +
                (Q i : ℝ) * ((m i : ℝ) / 100000) / (N i : ℝ) -
                (if i = n - 1 then (kappa : ℝ) / 10000000 else 0)) * Y i)))
          (W * (23998004110080000000000000 * (alpha + 21) * H -
              1769324847027978240000000000 * M) +
            3686093431308288000000 * kappa * H +
            24972948000 * ((List.range n).map (fun i => Q i * (j i : ℤ) * b i)).sum)
          (fun i =>
            10000000 * (3696 * V i + C * T i) * (j i : ℤ) ^ 2 +
              25572298752000 * (j i : ℤ) * Q i * m i -
              (if i = n - 1 then 5897749490093260800 * kappa else 0)) := by
    classical
    let R := Finset.range n
    let fixed : ℝ :=
      (W : ℝ) * ((((alpha : ℝ) / 3 + 7) * ((H : ℝ) / 96)) / 512 - (M : ℝ) / 2000) +
        ((kappa : ℝ) / 10000000) * ((H : ℝ) / 96)
    let d (i : ℕ) : ℤ :=
      10000000 * (3696 * V i + C * T i) * (j i : ℤ) ^ 2 +
        25572298752000 * (j i : ℤ) * Q i * m i -
        (if i = n - 1 then 5897749490093260800 * kappa else 0)
    let g (i : ℕ) : ℤ := Q i * (j i : ℤ) * b i
    let Cfix : ℤ := W * (23998004110080000000000000 * (alpha + 21) * H -
        1769324847027978240000000000 * M) +
      3686093431308288000000 * kappa * H + 24972948000 * ((List.range n).map g).sum
    let coeff (i : ℕ) : ℝ :=
      (V i : ℝ) / (3 * (N i : ℝ) ^ 2) + ((C : ℝ) / 11088) * (T i : ℝ) / (N i : ℝ) ^ 2 +
        (Q i : ℝ) * ((m i : ℝ) / 100000) / (N i : ℝ) -
        (if i = n - 1 then (kappa : ℝ) / 10000000 else 0)
    change (Cfix : ℝ) / 3538649694055956480000000000000 +
        (∑ i ∈ R, ((d i : ℝ) / 58977494900932608000000000) * Y i) =
      fixed + (∑ i ∈ R, (Q i : ℝ) * ((b i : ℝ) / 6144000000000) / (N i : ℝ)) +
        (∑ i ∈ R, coeff i * Y i)
    have invN (i : ℕ) (hi : i < n) : (N i : ℝ)⁻¹ = (j i : ℝ) / 23063040 := by
      have hMul : (N i : ℝ) * (j i : ℝ) = 23063040 := by exact_mod_cast hNj i hi
      have hn0 : (N i : ℝ) ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at hMul
        norm_num at hMul
      apply (eq_div_iff_mul_eq (by norm_num : (23063040 : ℝ) ≠ 0)).mpr
      rw [← hMul, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    have divN (i : ℕ) (hi : i < n) (x : ℝ) :
        x / (N i : ℝ) = x * ((j i : ℝ) / 23063040) := by
      rw [div_eq_mul_inv x (N i : ℝ), invN i hi]
    have divSq (i : ℕ) (hi : i < n) (x : ℝ) :
        x / (N i : ℝ) ^ 2 = x * ((j i : ℝ) / 23063040) ^ 2 := by
      rw [div_eq_mul_inv x ((N i : ℝ) ^ 2), ← inv_pow, invN i hi]
    have divThreeSq (i : ℕ) (hi : i < n) (x : ℝ) :
        x / (3 * (N i : ℝ) ^ 2) = (x / 3) * ((j i : ℝ) / 23063040) ^ 2 := by
      rw [← div_div, divSq i hi]
    have hCoeff (i : ℕ) (hi : i < n) : (d i : ℝ) / 58977494900932608000000000 = coeff i := by
      unfold coeff
      rw [divThreeSq i hi, divSq i hi, divN i hi]
      by_cases h : i = n - 1
      · simp only [d, ite_eq_left h]
        push_cast
        ring
      · simp only [d, ite_eq_right h]
        push_cast
        ring
    have listSum (l : ℕ) (f : ℕ → ℤ) :
        ((List.range l).map f).sum = ∑ i ∈ Finset.range l, f i := by
      induction l with
      | zero => simp
      | succ l ih =>
        rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
        simp
    have hIntercept :
        (24972948000 : ℝ) * (∑ i ∈ R, (Q i : ℝ) * (j i : ℝ) * (b i : ℝ)) / 3538649694055956480000000000000 =
          ∑ i ∈ R, (Q i : ℝ) * ((b i : ℝ) / 6144000000000) / (N i : ℝ) := by
      simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [invN i (Finset.mem_range.mp hi)]
      ring
    have hFixed : (Cfix : ℝ) / 3538649694055956480000000000000 =
        fixed + ∑ i ∈ R, (Q i : ℝ) * ((b i : ℝ) / 6144000000000) / (N i : ℝ) := by
      unfold Cfix
      rw [listSum]
      push_cast
      unfold g
      push_cast
      rw [add_div, add_div, hIntercept]
      unfold fixed
      ring
    rw [hFixed]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hCoeff i (Finset.mem_range.mp hi)]
theorem long_signed_threshold_chain_propagation (n m B : ℕ) (_hB : 0 < B) (S target : ℝ) (Y : ℕ → ℝ)
        (hY : ∀ i : ℕ, i + 1 < n → Y i ≤ Y (i + 1)) (lo hi t v : ℕ → ℤ) :
        (fun (Holds : (ℕ → ℤ × ℤ) → Prop) (shift : ℤ → ℤ → ℕ → (ℤ × ℤ) → ℤ × ℤ) =>
          (fun before : ℕ → ℕ → ℤ × ℤ =>
            Holds (fun i => (lo i, hi i)) →
            (∀ j < m, Holds (fun i => shift (t j) (v j) i (before j i)) → S ≤ target) →
            (Holds (before m) → S ≤ target) → S ≤ target)
            (fun j i => (List.range j).foldl (fun box k => shift (-t k) (v k) i box) (lo i, hi i)))
          (fun F => ∀ i < n, ((F i).1 : ℝ) / (B : ℝ) ≤ Y i ∧ Y i ≤ ((F i).2 : ℝ) / (B : ℝ))
          (fun s w i box =>
            (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
             if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2)) := by
      classical
      let Holds (F : ℕ → ℤ × ℤ) : Prop :=
        ∀ i < n, ((F i).1 : ℝ) / (B : ℝ) ≤ Y i ∧ Y i ≤ ((F i).2 : ℝ) / (B : ℝ)
      let shift (s w : ℤ) (i : ℕ) (box : ℤ × ℤ) : ℤ × ℤ :=
        (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
         if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2)
      let before (j i : ℕ) :=
        (List.range j).foldl (fun box k => shift (-t k) (v k) i box) (lo i, hi i)
      intro hInitial hTrials hFinal
      have hMono (i j : ℕ) (hij : i ≤ j) : j < n → Y i ≤ Y j := by
        induction j, hij using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ j hij ih =>
          intro hj
          exact (ih (by omega)).trans (hY j hj)
      have hSplit (s w : ℤ) :
          (∀ i < n, s.natAbs ≤ i + 1 → (w : ℝ) / (B : ℝ) ≤ Y i) ∨
            (∀ i < n, i + 1 ≤ s.natAbs → Y i ≤ (w : ℝ) / (B : ℝ)) := by
        by_cases h : ∀ i < n, s.natAbs ≤ i + 1 → (w : ℝ) / (B : ℝ) ≤ Y i
        · exact Or.inl h
        · obtain ⟨j, hj⟩ := not_forall.mp h
          have hjN : j < n := by
            by_contra hn
            exact hj (fun hIn _ => (hn hIn).elim)
          have hjAbs : s.natAbs ≤ j + 1 := by
            by_contra hAbs
            exact hj (fun _ hIn => (hAbs hIn).elim)
          have hjLow : Y j < (w : ℝ) / (B : ℝ) := lt_of_not_ge (fun hBound => hj (fun _ _ => hBound))
          refine Or.inr ?_
          intro i _ hiAbs
          exact (hMono i j (by omega) hjN).trans hjLow.le
      have hLift (s w : ℤ) (F : ℕ → ℤ × ℤ) (hF : Holds F)
          (hLower : 0 < s → ∀ i < n, s.natAbs ≤ i + 1 → (w : ℝ) / (B : ℝ) ≤ Y i)
          (hUpper : s < 0 → ∀ i < n, i + 1 ≤ s.natAbs → Y i ≤ (w : ℝ) / (B : ℝ)) :
          Holds (fun i => shift s w i (F i)) := by
        intro i hi
        obtain ⟨hOldLo, hOldHi⟩ := hF i hi
        constructor
        · change ((if 0 < s ∧ s.natAbs ≤ i + 1 then max (F i).1 w else (F i).1 : ℤ) : ℝ) /
            (B : ℝ) ≤ Y i
          by_cases hAct : 0 < s ∧ s.natAbs ≤ i + 1
          · rw [ite_eq_left hAct]
            rcases le_total (F i).1 w with hw | hw
            · rw [max_eq_right hw]
              exact hLower hAct.1 i hi hAct.2
            · rw [max_eq_left hw]
              exact hOldLo
          · rw [ite_eq_right hAct]
            exact hOldLo
        · change Y i ≤ ((if s < 0 ∧ i + 1 ≤ s.natAbs then min (F i).2 w else (F i).2 : ℤ) : ℝ) /
            (B : ℝ)
          by_cases hAct : s < 0 ∧ i + 1 ≤ s.natAbs
          · rw [ite_eq_left hAct]
            rcases le_total w (F i).2 with hw | hw
            · rw [min_eq_right hw]
              exact hUpper hAct.1 i hi hAct.2
            · rw [min_eq_left hw]
              exact hOldHi
          · rw [ite_eq_right hAct]
            exact hOldHi
      have hEither (s w : ℤ) (F : ℕ → ℤ × ℤ) (hF : Holds F) :
          Holds (fun i => shift s w i (F i)) ∨ Holds (fun i => shift (-s) w i (F i)) := by
        rcases hSplit s w with hLower | hUpper
        · by_cases hs : 0 ≤ s
          · exact Or.inl (hLift s w F hF (fun _ => hLower) (fun h => (by omega : False).elim))
          · refine Or.inr (hLift (-s) w F hF ?_ (fun h => (by omega : False).elim))
            intro _ i hi habs
            exact hLower i hi (by simpa only [Int.natAbs_neg] using habs)
        · by_cases hs : s ≤ 0
          · exact Or.inl (hLift s w F hF (fun h => (by omega : False).elim) (fun _ => hUpper))
          · refine Or.inr (hLift (-s) w F hF (fun h => (by omega : False).elim) ?_)
            intro _ i hi habs
            exact hUpper i hi (by simpa only [Int.natAbs_neg] using habs)
      have hExtend (j : ℕ) : before (j + 1) = fun i => shift (-t j) (v j) i (before j i) := by
        funext i
        simp only [before, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_contra! hBad
      have hBefore (j : ℕ) (hj : j ≤ m) : Holds (before j) := by
        induction j with
        | zero => simpa only [before, List.range_zero, List.foldl_nil] using hInitial
        | succ j ih =>
          have hjm : j < m := by omega
          rcases hEither (t j) (v j) (before j) (ih hjm.le) with hTrial | hOpp
          · exact (not_le_of_gt hBad (hTrials j hjm hTrial)).elim
          · rw [hExtend]
            exact hOpp
      exact not_le_of_gt hBad (hFinal (hBefore m le_rfl))
theorem long_signed_profile_endpoint_scaling_soundness (m b x : ℤ) (k i : ℕ) :
        (fun Z M D I : ℤ =>
          (fun w L : ℤ =>
            I * w ≤ Z → I * L ≤ M * min (I * (i : ℤ) * w) (Z + I * ((i : ℤ) - 3) * w) →
            (fun z : ℝ =>
              (fun y : ℝ =>
                (2 : ℝ) ^ i * y ≤ 1 ∧
                ((m : ℝ) / 100000) * z + (b : ℝ) / 6144000000000 ≤
                  (if k = 0 then min ((i : ℝ) * y) (1 / (2 : ℝ) ^ i + ((i : ℝ) - 3) * y)
                  else ((k : ℝ) - 2) * z + 1 / (2 : ℝ) ^ k *
                    (2 * max 0 (1 - (2 : ℝ) ^ k * z) +
                      min ((i : ℝ) * y) (1 / (2 : ℝ) ^ i + ((i : ℝ) - 3) * y))))
                (if k = 0 then z else |(2 : ℝ) ^ k * z - 1|))
              ((x : ℝ) / 61440000))
            (if k = 0 then x else |D * x - Z|)
            (if k = 0 then m * x + b else
              D * (m * x + b) - M * (((k : ℤ) - 2) * D * x + 2 * max 0 (Z - D * x))))
          61440000 100000 (2 ^ k) (2 ^ i) := by
    classical
    let I : ℝ := (2 : ℝ) ^ i
    let D : ℝ := (2 : ℝ) ^ k
    let z : ℝ := (x : ℝ) / 61440000
    let line : ℝ := ((m : ℝ) / 100000) * z + (b : ℝ) / 6144000000000
    let envelope (y : ℝ) : ℝ := min ((i : ℝ) * y) (1 / I + ((i : ℝ) - 3) * y)
    have hI : 0 < I := pow_pos (by norm_num) _
    have hD : 0 < D := pow_pos (by norm_num) _
    have convert (w L : ℤ) (hW : (2 : ℤ) ^ i * w ≤ 61440000)
        (hL : (2 : ℤ) ^ i * L ≤
          100000 * min ((2 : ℤ) ^ i * (i : ℤ) * w) (61440000 + (2 : ℤ) ^ i * ((i : ℤ) - 3) * w)) :
        I * ((w : ℝ) / 61440000) ≤ 1 ∧ (L : ℝ) / 6144000000000 ≤ envelope ((w : ℝ) / 61440000) := by
      have hw : I * (w : ℝ) ≤ 61440000 := by
        change ((2 : ℝ) ^ i) * (w : ℝ) ≤ (61440000 : ℝ)
        exact_mod_cast hW
      have hFirst := hL.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0 : ℤ) ≤ 100000))
      have hSecond := hL.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0 : ℤ) ≤ 100000))
      have hFirstR : I * (L : ℝ) ≤ 100000 * (I * (i : ℝ) * (w : ℝ)) := by
        unfold I
        exact_mod_cast hFirst
      have hSecondR : I * (L : ℝ) ≤ 100000 * (61440000 + I * ((i : ℝ) - 3) * (w : ℝ)) := by
        unfold I
        exact_mod_cast hSecond
      constructor
      · rw [← mul_div_assoc]
        exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 61440000)).mpr (by simpa only [one_mul] using hw)
      · unfold envelope
        apply le_min
        · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 6144000000000)).mpr
          apply (mul_le_mul_iff_right₀ hI).mp
          calc
            _ ≤ 100000 * (I * (i : ℝ) * (w : ℝ)) := hFirstR
            _ = _ := by ring
        · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 6144000000000)).mpr
          apply (mul_le_mul_iff_right₀ hI).mp
          calc
            _ ≤ 100000 * (61440000 + I * ((i : ℝ) - 3) * (w : ℝ)) := hSecondR
            _ = 100000 * (61440000 * (I * (1 / I)) + I * ((i : ℝ) - 3) * (w : ℝ)) := by
              rw [mul_one_div, div_self (ne_of_gt hI), mul_one]
            _ = _ := by ring
    by_cases hk : k = 0
    · simp only [hk, ite_true]
      intro hW hL
      obtain ⟨hw, hFit⟩ := convert x (m * x + b) hW hL
      change I * z ≤ 1 ∧ line ≤ envelope z
      refine ⟨hw, ?_⟩
      calc
        line = ((m * x + b : ℤ) : ℝ) / 6144000000000 := by unfold line z; push_cast; ring
        _ ≤ _ := hFit
    · simp only [ite_eq_right hk]
      intro hW hL
      let d : ℤ := 2 ^ k
      let w : ℤ := |d * x - 61440000|
      let L : ℤ := d * (m * x + b) - 100000 *
        (((k : ℤ) - 2) * d * x + 2 * max 0 (61440000 - d * x))
      let y : ℝ := |D * z - 1|
      let gap : ℝ := max 0 (1 - D * z)
      change I * y ≤ 1 ∧ line ≤ ((k : ℝ) - 2) * z + 1 / D * (2 * gap + envelope y)
      obtain ⟨hw, hFit⟩ := convert w L hW hL
      have hd : (d : ℝ) = D := by simp [d, D]
      have hAbs : (w : ℝ) / 61440000 = y := by
        have h : ((d * x - 61440000 : ℤ) : ℝ) / 61440000 = D * z - 1 := by
          push_cast
          rw [hd]
          unfold z
          ring
        unfold w y
        rw [Int.cast_abs, ← h, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 61440000)]
      have maxScale (v : ℤ) : ((max 0 v : ℤ) : ℝ) / 61440000 = max 0 ((v : ℝ) / 61440000) := by
        by_cases hv : 0 ≤ v
        · have hvR : 0 ≤ (v : ℝ) := by exact_mod_cast hv
          rw [max_eq_right hv, max_eq_right (div_nonneg hvR (by norm_num))]
        · have hv' : v ≤ 0 := le_of_not_ge hv
          have hvR : (v : ℝ) ≤ 0 := by exact_mod_cast hv'
          rw [max_eq_left hv', max_eq_left (div_nonpos_of_nonpos_of_nonneg hvR (by norm_num))]
          norm_num
      have hMax : ((max 0 (61440000 - d * x) : ℤ) : ℝ) / 61440000 = gap := by
        unfold gap
        rw [maxScale]
        congr 1
        push_cast
        rw [hd]
        unfold z
        ring
      have hLine : (L : ℝ) / 6144000000000 = D * line - ((k : ℝ) - 2) * D * z - 2 * gap := by
        calc
          _ = D * line - ((k : ℝ) - 2) * D * z -
              2 * (((max 0 (61440000 - d * x) : ℤ) : ℝ) / 61440000) := by
            unfold L line z
            push_cast
            rw [hd]
            ring
          _ = _ := by rw [hMax]
      rw [hAbs] at hw hFit
      rw [hLine] at hFit
      refine ⟨hw, ?_⟩
      have hDiv : line - ((k : ℝ) - 2) * z ≤ (2 * gap + envelope y) / D := by
        apply (le_div_iff₀ hD).mpr
        linarith only [hFit]
      rw [one_div_mul_eq_div]
      linarith only [hDiv]
theorem long_g01_witness_obligations_imply_covered_endpoint (c top δ : ℚ) (hpos : 0 < c) (hle : c ≤ 1) (hG01 : (LongCert.G01.num : ℚ) / (LongCert.G01.den : ℚ) = (7 : ℚ) / 24) (hB : ∀ (d m : ℕ), (m : ℝ) ≤ (7 : ℝ) / 10 * (2 : ℝ) ^ d → (c : ℝ) * (m : ℝ) ≤ (LongAudit.B d m : ℝ)) (hcapTop : LongAudit.Cap ((4 : ℝ) / 3) ((LongCert.G01.num : ℝ) / (LongCert.G01.den : ℝ)) (c : ℝ) (top : ℝ)) (hδ : 0 ≤ δ) (htop : top + δ ≤ (11 : ℚ) / 400) : LongAudit.Covered ((4 : ℝ) / 3) ((7 : ℝ) / 24) ((3 : ℝ) / 10) ((11 : ℝ) / 400) := by
    intro u β hu0 huH huβ hβ3 hβb
    have hhpos : (0 : ℝ) < (7 : ℝ) / 24 := by norm_num
    have hhle : (7 : ℝ) / 24 ≤ (1 : ℝ) / 3 := by norm_num
    have hcposR : (0 : ℝ) < (c : ℝ) := Rat.cast_pos.mpr hpos
    have hcnonneg : (0 : ℝ) ≤ (c : ℝ) := hcposR.le
    have hcleCast : (c : ℝ) ≤ ((1 : ℚ) : ℝ) := Rat.cast_le.mpr hle
    have hc_le_one : (c : ℝ) ≤ (1 : ℝ) := by simpa using hcleCast
    have hratioR : ((LongCert.G01.num : ℝ) / (LongCert.G01.den : ℝ)) = (7 : ℝ) / 24 := by
      have hcast := congrArg (fun q : ℚ => (q : ℝ)) hG01
      simpa using hcast
    have htopQ : top ≤ (11 : ℚ) / 400 := by linarith
    have htopCast : (top : ℝ) ≤ (((11 : ℚ) / 400 : ℚ) : ℝ) := Rat.cast_le.mpr htopQ
    have htopR : (top : ℝ) ≤ (11 : ℝ) / 400 := by simpa using htopCast
    have hbound : ∀ (d m : ℕ), (m : ℝ) ≤ (1 - β) * (2 : ℝ) ^ d → (c : ℝ) * (m : ℝ) ≤ (LongAudit.B d m : ℝ) := by
      intro d m hm
      have hb : (1 : ℝ) - β ≤ (7 : ℝ) / 10 := by linarith
      have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
      have hmul : ((1 : ℝ) - β) * (2 : ℝ) ^ d ≤ ((7 : ℝ) / 10) * (2 : ℝ) ^ d := mul_le_mul_of_nonneg_right hb hpow
      have hm' : (m : ℝ) ≤ ((7 : ℝ) / 10) * (2 : ℝ) ^ d := le_trans hm hmul
      exact hB d m hm'
    have hcap7 : LongAudit.Cap ((4 : ℝ) / 3) ((7 : ℝ) / 24) (c : ℝ) (top : ℝ) := by
      simpa [hratioR] using hcapTop
    have hcapFinal : LongAudit.Cap ((4 : ℝ) / 3) ((7 : ℝ) / 24) (c : ℝ) ((11 : ℝ) / 400) := by
      intro d T S x m hT hx hsum hm hcoeff
      have hleTop : S ≤ (top : ℝ) := hcap7 d T S x m hT hx hsum hm hcoeff
      exact le_trans hleTop htopR
    exact ⟨(7 : ℝ) / 24, (c : ℝ), hhpos, hhle, huH, hcnonneg, hc_le_one, hbound, hcapFinal⟩
theorem longcert_node_inclusive_split_child_coverage (H j s : Nat) (l r : LongCert.Tree) (low high z : Fin H → Nat) : LongCert.Tree.valid H (LongCert.Tree.node j s l r) = true → (∀ i : Fin H, low i ≤ z i ∧ z i ≤ high i) → (∀ i k : Fin H, i.val ≤ k.val → z i ≤ z k) → (∀ (hj : j - 1 < H), z ⟨j - 1, hj⟩ ≤ s → LongCert.Tree.rec (fun (_weights : List (Nat × Nat)) (low0 high0 z0 : Fin H → Nat) => ∀ i : Fin H, low0 i ≤ z0 i ∧ z0 i ≤ high0 i) (fun (j0 s0 : Nat) (left right : LongCert.Tree) (ihL ihR : (Fin H → Nat) → (Fin H → Nat) → (Fin H → Nat) → Prop) (low0 high0 z0 : Fin H → Nat) => ihL low0 (fun i : Fin H => if i.val + 1 ≤ j0 then min (high0 i) s0 else high0 i) z0 ∨ ihR (fun i : Fin H => if j0 ≤ i.val + 1 then max (low0 i) s0 else low0 i) high0 z0) l low (fun i : Fin H => if i.val + 1 ≤ j then min (high i) s else high i) z) ∧ (∀ (hj : j - 1 < H), s ≤ z ⟨j - 1, hj⟩ → LongCert.Tree.rec (fun (_weights : List (Nat × Nat)) (low0 high0 z0 : Fin H → Nat) => ∀ i : Fin H, low0 i ≤ z0 i ∧ z0 i ≤ high0 i) (fun (j0 s0 : Nat) (left right : LongCert.Tree) (ihL ihR : (Fin H → Nat) → (Fin H → Nat) → (Fin H → Nat) → Prop) (low0 high0 z0 : Fin H → Nat) => ihL low0 (fun i : Fin H => if i.val + 1 ≤ j0 then min (high0 i) s0 else high0 i) z0 ∨ ihR (fun i : Fin H => if j0 ≤ i.val + 1 then max (low0 i) s0 else low0 i) high0 z0) r (fun i : Fin H => if j ≤ i.val + 1 then max (low i) s else low i) high z) := by
    intro hvalid hbox hchain
    have hparts := hvalid
    simp [LongCert.Tree.valid, and_assoc] at hparts
    rcases hparts with ⟨hjpos, hjle, hs, hl, hr⟩
    constructor
    · intro hj hle
      have hsplit := Frankl.Literature.longcert_section8_split_witness_preserves_prefix_suffix_bounds H j s l r low high z hj hvalid hbox hchain
      have hboxL : ∀ i : Fin H, low i ≤ z i ∧ z i ≤ (if i.val + 1 ≤ j then min (high i) s else high i) := hsplit.1 hle
      exact Frankl.Literature.longcert_tree_valid_inclusive_split_box_chain_coverage H l low (fun i : Fin H => if i.val + 1 ≤ j then min (high i) s else high i) z hl hboxL hchain
    · intro hj hge
      have hsplit := Frankl.Literature.longcert_section8_split_witness_preserves_prefix_suffix_bounds H j s l r low high z hj hvalid hbox hchain
      have hboxR : ∀ i : Fin H, (if j ≤ i.val + 1 then max (low i) s else low i) ≤ z i ∧ z i ≤ high i := hsplit.2.1 hge
      exact Frankl.Literature.longcert_tree_valid_inclusive_split_box_chain_coverage H r (fun i : Fin H => if j ≤ i.val + 1 then max (low i) s else low i) high z hr hboxR hchain
theorem longcert_a02_first_left_box_and_scan_witness (z : Nat → Nat) : ((∀ i : Nat, i < LongCert.A02.height → 0 ≤ z i ∧ z i ≤ 12) → (∀ i j : Nat, i ≤ j → j < LongCert.A02.height → z i ≤ z j) → z 3 ≤ 1 → z 4 ≤ 1 → z 5 ≤ 1 → z 7 ≤ 5 → ∀ i : Nat, i < LongCert.A02.height → 0 ≤ z i ∧ z i ≤ (if i < 6 then 1 else if i < 8 then 5 else 12)) ∧ (∀ hi : Nat, hi ∈ ({1, 5, 12} : Finset Nat) → ∀ vals : List Int, vals.length = 13 → (LongCert.scan (LongCert.firstRow 13) vals 0 hi 0 none).length = 13 ∧ (∀ x : Option Int, x ∈ LongCert.scan (LongCert.firstRow 13) vals 0 hi 0 none → x ≠ none)) ∧ LongCert.cell (some (0 : Int)) 0 0 1 2 = none ∧ LongCert.stepMax (some (0 : Int)) none = some 0 ∧ LongCert.scan [none] [0] 0 1 0 none = [none] := by
  constructor
  · intro hbound hmono h3 h4 h5 h7 i hi
    let profile : ℕ → ℚ → ℚ :=
      fun d z =>
        Nat.rec (motive := fun _ : ℕ => ℚ → ℚ)
          (fun z : ℚ => min (2 * min z (1 - z)) (1 - min z (1 - z)))
          (fun (_ : ℕ) (prev : ℚ → ℚ) (z : ℚ) =>
            min z (1 - z) + prev (2 * min z (1 - z)) / 2)
          d z
    have hprofile0 : ∀ z : ℚ, profile 0 z = min (2 * min z (1 - z)) (1 - min z (1 - z)) := by
      intro z
      rfl
    have hprofilestep : ∀ (d : ℕ) (z : ℚ), profile (d + 1) z = min z (1 - z) + profile d (2 * min z (1 - z)) / 2 := by
      intro d z
      rfl
    have hheight : LongCert.A02.height = 16 :=
      (Frankl.Literature.longcert_a02_grid_slack_and_ratio_exact profile hprofile0 hprofilestep).2.2.2.1
    have h5lt : 5 < LongCert.A02.height := by
      rw [hheight]
      norm_num
    have h7lt : 7 < LongCert.A02.height := by
      rw [hheight]
      norm_num
    constructor
    · exact (hbound i hi).1
    · by_cases h6 : i < 6
      · have hle5 : i ≤ 5 := by omega
        have hzi5 : z i ≤ z 5 := hmono i 5 hle5 h5lt
        rw [if_pos h6]
        exact le_trans hzi5 h5
      · by_cases h8 : i < 8
        · have hle7 : i ≤ 7 := by omega
          have hzi7 : z i ≤ z 7 := hmono i 7 hle7 h7lt
          rw [if_neg h6, if_pos h8]
          exact le_trans hzi7 h7
        · rw [if_neg h6, if_neg h8]
          exact (hbound i hi).2
  constructor
  · have hlen : ∀ (prior : List (Option Int)) (vals : List Int) (lo hi k : Nat) (best : Option Int),
        prior.length = vals.length →
        (LongCert.scan prior vals lo hi k best).length = vals.length := by
      intro prior
      induction prior with
      | nil =>
          intro vals lo hi k best hp
          cases vals with
          | nil => simp [LongCert.scan]
          | cons v vs => simp at hp
      | cons a xs ih =>
          intro vals lo hi k best hp
          cases vals with
          | nil => simp at hp
          | cons v vs =>
              have htail : xs.length = vs.length := by
                simp only [List.length_cons] at hp
                omega
              simp only [LongCert.scan, List.length_cons]
              exact congrArg (fun n : Nat => n + 1)
                (ih vs lo hi (k + 1) (LongCert.stepMax best (LongCert.cell a v lo hi k)) htail)
    have hsome : ∀ (prior : List (Option Int)) (vals : List Int) (lo hi k : Nat) (b : Int) (x : Option Int),
        x ∈ LongCert.scan prior vals lo hi k (some b) → x ≠ none := by
      intro prior
      induction prior with
      | nil =>
          intro vals lo hi k b x hx
          simp [LongCert.scan] at hx
      | cons a xs ih =>
          intro vals lo hi k b x hx
          cases vals with
          | nil => simp [LongCert.scan] at hx
          | cons v vs =>
              have hz : ∃ c : Int, LongCert.stepMax (some b) (LongCert.cell a v lo hi k) = some c := by
                cases hcellCase : LongCert.cell a v lo hi k with
                | none => exact ⟨b, by simp [hcellCase, LongCert.stepMax]⟩
                | some c => exact ⟨max b c, by simp [hcellCase, LongCert.stepMax]⟩
              rcases hz with ⟨c, hc⟩
              simp only [LongCert.scan] at hx
              rw [List.mem_cons] at hx
              rw [hc] at hx
              rcases hx with hx | hx
              · rw [hx]
                simp
              · exact ih vs lo hi (k + 1) c x hx
    intro hi hhi vals hvals
    have hhi0 : 0 ≤ hi := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hhi
      rcases hhi with rfl | rfl | rfl <;> norm_num
    constructor
    · have hp : (LongCert.firstRow 13).length = vals.length := by
        simp [LongCert.firstRow, hvals]
      exact (hlen (LongCert.firstRow 13) vals 0 hi 0 none hp).trans hvals
    · intro x hx
      cases vals with
      | nil => simp at hvals
      | cons v vs =>
          have hfirst : LongCert.firstRow 13 = some (0 : Int) :: LongCert.firstRow 12 := rfl
          have hcell : LongCert.cell (some (0 : Int)) v 0 hi 0 = some (0 + v) := by
            simp [LongCert.cell, hhi0]
          have hz : LongCert.stepMax none (LongCert.cell (some (0 : Int)) v 0 hi 0) = some (0 + v) := by
            simpa [LongCert.stepMax] using hcell
          rw [hfirst] at hx
          simp only [LongCert.scan] at hx
          rw [hz] at hx
          rw [List.mem_cons] at hx
          rcases hx with hx | hx
          · rw [hx]
            simp
          · exact hsome (LongCert.firstRow 12) vs 0 hi 1 (0 + v) x hx
  constructor
  · simp [LongCert.cell]
  constructor
  · simp [LongCert.stepMax]
  · simp [LongCert.scan, LongCert.cell, LongCert.stepMax]
theorem longcert_goodcuts_sparse_to_dense_normalized_sum (w : List (Nat × Nat)) (f : ℕ → ℝ) (h : LongCert.goodCuts w = true) : (w.map (fun p => ((p.2 : ℝ) / (LongCert.weightTotal w : ℝ)) * f p.1)).sum = ∑ j ∈ Finset.Icc 1 512, (((LongCert.mass w j : ℝ) / (LongCert.weightTotal w : ℝ)) * f j) := by
    have hpos : 0 < LongCert.weightTotal w :=
      (Frankl.Literature.longcert_goodcuts_weight_total_and_normalized_mass w h).1
    let T : ℝ := (LongCert.weightTotal w : ℝ)
    change (w.map (fun p => ((p.2 : ℝ) / T) * f p.1)).sum =
      ∑ j ∈ Finset.Icc 1 512, (((LongCert.mass w j : ℝ) / T) * f j)
    have hall : w.all (fun p => 0 < p.1 && p.1 ≤ 512 && 0 < p.2) = true := by
      have hh := h
      simp only [LongCert.goodCuts, Bool.and_eq_true] at hh
      exact hh.2
    have hmem : ∀ p ∈ w, p.1 ∈ Finset.Icc 1 512 := by
      intro p hp
      have hpall := (List.all_eq_true.mp hall) p hp
      simp at hpall
      rcases hpall with ⟨hp12, hp3⟩
      rcases hp12 with ⟨hp1, hp2⟩
      exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt hp1, hp2⟩
    have hregroup : ∀ u : List (Nat × Nat),
        (∀ p ∈ u, p.1 ∈ Finset.Icc 1 512) →
        (u.map (fun p => (p.2 : ℝ) * f p.1)).sum =
          ∑ j ∈ Finset.Icc 1 512, (LongCert.mass u j : ℝ) * f j := by
      intro u
      induction u with
      | nil =>
          intro hu
          simp [LongCert.mass]
      | cons p t ih =>
          intro hu
          rcases p with ⟨a, b⟩
          have ha : a ∈ Finset.Icc 1 512 := hu (a, b) (by simp)
          have ht : ∀ q ∈ t, q.1 ∈ Finset.Icc 1 512 := by
            intro q hq
            exact hu q (by simp [hq])
          have iht := ih ht
          have hmasscons : ∀ j : ℕ,
              LongCert.mass ((a, b) :: t) j =
                (if a = j then b else 0) + LongCert.mass t j := by
            intro j
            simp [LongCert.mass]
          have hsingle :
              (∑ j ∈ Finset.Icc 1 512,
                (((if a = j then b else 0 : ℕ) : ℝ) * f j)) =
                (b : ℝ) * f a := by
            calc
              (∑ j ∈ Finset.Icc 1 512,
                (((if a = j then b else 0 : ℕ) : ℝ) * f j))
                  = (((if a = a then b else 0 : ℕ) : ℝ) * f a) := by
                    apply Finset.sum_eq_single a
                    · intro j hj hja
                      have haj : a ≠ j := Ne.symm hja
                      simp [haj]
                    · intro ha_not
                      exact False.elim (ha_not ha)
              _ = (b : ℝ) * f a := by simp
          have hsplit :
              (∑ j ∈ Finset.Icc 1 512,
                (LongCert.mass ((a, b) :: t) j : ℝ) * f j) =
                (∑ j ∈ Finset.Icc 1 512,
                  (((if a = j then b else 0 : ℕ) : ℝ) * f j)) +
                (∑ j ∈ Finset.Icc 1 512,
                  (LongCert.mass t j : ℝ) * f j) := by
            calc
              (∑ j ∈ Finset.Icc 1 512,
                (LongCert.mass ((a, b) :: t) j : ℝ) * f j)
                  = ∑ j ∈ Finset.Icc 1 512,
                      ((((if a = j then b else 0 : ℕ) : ℝ) +
                        (LongCert.mass t j : ℝ)) * f j) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [hmasscons j, Nat.cast_add]
              _ = ∑ j ∈ Finset.Icc 1 512,
                      ((((if a = j then b else 0 : ℕ) : ℝ) * f j) +
                        ((LongCert.mass t j : ℝ) * f j)) := by
                    apply Finset.sum_congr rfl
                    intro j hj
                    rw [add_mul]
              _ = (∑ j ∈ Finset.Icc 1 512,
                      (((if a = j then b else 0 : ℕ) : ℝ) * f j)) +
                    (∑ j ∈ Finset.Icc 1 512,
                      (LongCert.mass t j : ℝ) * f j) := by
                    rw [Finset.sum_add_distrib]
          calc
            ((((a, b) :: t).map (fun p => (p.2 : ℝ) * f p.1)).sum)
                = (b : ℝ) * f a +
                    (t.map (fun p => (p.2 : ℝ) * f p.1)).sum := by simp
            _ = (b : ℝ) * f a +
                  (∑ j ∈ Finset.Icc 1 512,
                    (LongCert.mass t j : ℝ) * f j) := by rw [iht]
            _ = (∑ j ∈ Finset.Icc 1 512,
                  (((if a = j then b else 0 : ℕ) : ℝ) * f j)) +
                  (∑ j ∈ Finset.Icc 1 512,
                    (LongCert.mass t j : ℝ) * f j) := by rw [← hsingle]
            _ = ∑ j ∈ Finset.Icc 1 512,
                  (LongCert.mass ((a, b) :: t) j : ℝ) * f j := hsplit.symm
    have hlist : ∀ u : List (Nat × Nat),
        (u.map (fun p => ((p.2 : ℝ) / T) * f p.1)).sum =
          ((u.map (fun p => (p.2 : ℝ) * f p.1)).sum) / T := by
      intro u
      induction u with
      | nil => simp
      | cons p t ih =>
          rcases p with ⟨a, b⟩
          calc
            ((((a, b) :: t).map
                (fun p => ((p.2 : ℝ) / T) * f p.1)).sum)
                = ((b : ℝ) / T) * f a +
                    (t.map (fun p => ((p.2 : ℝ) / T) * f p.1)).sum := by simp
            _ = ((b : ℝ) / T) * f a +
                  ((t.map (fun p => (p.2 : ℝ) * f p.1)).sum) / T := by rw [ih]
            _ = (((b : ℝ) * f a +
                    (t.map (fun p => (p.2 : ℝ) * f p.1)).sum) / T) := by ring
            _ = (((((a, b) :: t).map
                    (fun p => (p.2 : ℝ) * f p.1)).sum) / T) := by simp
    have hdense :
        (∑ j ∈ Finset.Icc 1 512,
          (((LongCert.mass w j : ℝ) / T) * f j)) =
          ((∑ j ∈ Finset.Icc 1 512,
            (LongCert.mass w j : ℝ) * f j)) / T := by
      calc
        (∑ j ∈ Finset.Icc 1 512,
          (((LongCert.mass w j : ℝ) / T) * f j))
            = ∑ j ∈ Finset.Icc 1 512,
                (((LongCert.mass w j : ℝ) * f j) / T) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  ring
        _ = ∑ j ∈ Finset.Icc 1 512,
                (((LongCert.mass w j : ℝ) * f j) * T⁻¹) := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  rw [div_eq_mul_inv]
        _ = (∑ j ∈ Finset.Icc 1 512,
                (LongCert.mass w j : ℝ) * f j) * T⁻¹ := by
                  rw [Finset.sum_mul]
        _ = ((∑ j ∈ Finset.Icc 1 512,
                (LongCert.mass w j : ℝ) * f j)) / T := by
                  rw [div_eq_mul_inv]
    calc
      (w.map (fun p => ((p.2 : ℝ) / T) * f p.1)).sum
          = ((w.map (fun p => (p.2 : ℝ) * f p.1)).sum) / T := hlist w
      _ = ((∑ j ∈ Finset.Icc 1 512,
            (LongCert.mass w j : ℝ) * f j)) / T := by
          rw [hregroup w hmem]
      _ = ∑ j ∈ Finset.Icc 1 512,
            (((LongCert.mass w j : ℝ) / T) * f j) := hdense.symm
theorem longcert_a01_interval_width_getd_path_identity (j k : ℕ) (hj1 : 1 ≤ j) (hj10 : j ≤ 10) (hk : k < 5) : LongCert.A01.num = 1 ∧ LongCert.A01.den = 8 ∧ LongCert.A01.depth = 3 ∧ LongCert.A01.height = 10 ∧ LongCert.A01.tree = LongCert.Tree.leaf [(2, 10000000)] ∧ LongCert.Tree.valid 10 LongCert.A01.tree = true ∧ LongCert.Tree.count LongCert.A01.tree = 1 ∧ LongCert.gridNum LongCert.A01.depth LongCert.A01.num LongCert.A01.den ++ [6] = [0, 2, 3, 4, 6] ∧ LongCert.A01.depth ≤ 10 ∧ 0 < LongCert.A01.height ∧ LongCert.A01.height < 512 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < (LongCert.A01.num : ℝ) / (LongCert.A01.den : ℝ) ∧ (LongCert.A01.num : ℝ) / (LongCert.A01.den : ℝ) ≤ (1 : ℝ) / 3 ∧ LongCert.A01inputs.length = 10 ∧ (LongCert.A01inputs.getD (j - 1) (0, 0, [])).1 = 0 ∧ (LongCert.A01inputs.getD (j - 1) (0, 0, [])).2.1 = 4 ∧ (LongCert.A01inputs.getD (j - 1) (0, 0, [])).2.2.length = 5 ∧ (LongCert.A01inputs.getD (j - 1) (0, 0, [])).2.2.getD k 0 = (([[0, 14553000, 21829500, 29106000, 43659000], [0, -48510000, -50935500, -67914000, -58212000], [0, -31531500, -36382500, -48510000, -50935500], [0, -7276500, -4365900, -5821200, 4365900], [0, -9702000, -10187100, -13582800, -11642400], [0, -5742000, -5494500, -7326000, -4752000], [0, -6385500, -7239375, -9652500, -9801000], [0, 269500, 2223375, 2964500, 8085000], [0, -1724800, -1131900, -1509200, 646800], [0, -1411200, -926100, -1234800, 529200]] : List (List Int)).getD (j - 1) []).getD k 0 := by
    have hnum : LongCert.A01.num = 1 := rfl
    have hden : LongCert.A01.den = 8 := rfl
    have hdepth : LongCert.A01.depth = 3 := rfl
    have hheight : LongCert.A01.height = 10 := rfl
    have htree : LongCert.A01.tree = LongCert.Tree.leaf [(2, 10000000)] := LongCert.A01_input_test
    have hvalid : LongCert.Tree.valid 10 LongCert.A01.tree = true := by
      simpa [htree, LongCert.Tree.valid, LongCert.goodCuts]
    have hcount : LongCert.Tree.count LongCert.A01.tree = 1 := by
      simpa [htree, LongCert.Tree.count]
    have hgrid : LongCert.gridNum LongCert.A01.depth LongCert.A01.num LongCert.A01.den ++ [6] = [0, 2, 3, 4, 6] := LongCert.A01_grid_test
    have hdepthle : LongCert.A01.depth ≤ 10 := by
      norm_num [hdepth]
    have hheightpos : 0 < LongCert.A01.height := by
      norm_num [hheight]
    have hheightlt : LongCert.A01.height < 512 := by
      norm_num [hheight]
    have hratio0 : (0 : ℝ) < (LongCert.A01.num : ℝ) / (LongCert.A01.den : ℝ) := by
      norm_num [hnum, hden]
    have hratiole : (LongCert.A01.num : ℝ) / (LongCert.A01.den : ℝ) ≤ (1 : ℝ) / 3 := by
      norm_num [hnum, hden]
    have hinputslen : LongCert.A01inputs.length = 10 := rfl
    have hrowProp : ∀ (l : List (Nat × Nat × List Int)) (n : Nat) (d : Nat × Nat × List Int),
        n < l.length →
        (∀ x ∈ l, x.1 = 0 ∧ x.2.1 = 4 ∧ x.2.2.length = 5) →
        (l.getD n d).1 = 0 ∧ (l.getD n d).2.1 = 4 ∧ (l.getD n d).2.2.length = 5 := by
      intro l
      induction l with
      | nil =>
          intro n d hn hall
          exact absurd hn (Nat.not_lt_zero n)
      | cons a l ih =>
          intro n d hn hall
          cases n with
          | zero =>
              have ha : a.1 = 0 ∧ a.2.1 = 4 ∧ a.2.2.length = 5 := hall a (by simp)
              simpa using ha
          | succ n =>
              simp only [List.length_cons] at hn
              have hn' : n < l.length := Nat.succ_lt_succ_iff.mp hn
              have hall' : ∀ x ∈ l, x.1 = 0 ∧ x.2.1 = 4 ∧ x.2.2.length = 5 := by
                intro x hx
                exact hall x (by simp [hx])
              simpa using ih n d hn' hall'
    have hrowList : ∀ (l : List (Nat × Nat × List Int)) (n : Nat) (d : Nat × Nat × List Int),
        n < l.length →
        (l.getD n d).2.2 = (l.map (fun x => x.2.2)).getD n [] := by
      intro l
      induction l with
      | nil =>
          intro n d hn
          exact absurd hn (Nat.not_lt_zero n)
      | cons a l ih =>
          intro n d hn
          cases n with
          | zero => rfl
          | succ n =>
              simp only [List.length_cons] at hn
              have hn' : n < l.length := Nat.succ_lt_succ_iff.mp hn
              simpa using ih n d hn'
    have hlen : j - 1 < LongCert.A01inputs.length := by
      rw [hinputslen]
      have hpos : 0 < j := lt_of_lt_of_le Nat.zero_lt_one hj1
      have hsub : j - 1 < j := Nat.sub_lt hpos Nat.zero_lt_one
      exact lt_of_lt_of_le hsub hj10
    have hallA : ∀ x ∈ LongCert.A01inputs, x.1 = 0 ∧ x.2.1 = 4 ∧ x.2.2.length = 5 := by
      simp [LongCert.A01inputs]
    have hrow := hrowProp LongCert.A01inputs (j - 1) (0, 0, []) hlen hallA
    have hget := hrowList LongCert.A01inputs (j - 1) (0, 0, []) hlen
    have hlast1 :
        (LongCert.A01inputs.getD (j - 1) (0, 0, [])).2.2.getD k 0 =
          ((LongCert.A01inputs.map (fun x => x.2.2)).getD (j - 1) []).getD k 0 :=
      congrArg (fun L : List Int => L.getD k 0) hget
    exact ⟨hnum, hden, hdepth, hheight, htree, hvalid, hcount, hgrid,
      hdepthle, hheightpos, hheightlt, le_rfl, hratio0, hratiole,
      hinputslen, hrow.1, hrow.2.1, hrow.2.2,
      by simpa [LongCert.A01inputs] using hlast1⟩
theorem long_exact_grouped_signed_test_implies_real_score_endpoint (n g : ℕ) (N j : ℕ → ℕ) (hNj : ∀ i < n, N i * j i = 23063040)
        (W alpha H C M kappa : ℤ) (V T Q m b l r : ℕ → ℤ)
        (Y : ℕ → ℝ) (P : ℕ → ℕ) (hFirst : P 0 = 0) (hLast : P g = n)
        (hY : ∀ i : ℕ, i + 1 < n → Y i ≤ Y (i + 1))
        (hBox : ∀ i < n, (l i : ℝ) / 60000 ≤ Y i ∧ Y i ≤ (r i : ℝ) / 60000) :
        (fun (S : ℕ → (ℕ → ℤ) → ℤ) (d : ℕ → ℤ) (Cfix : ℤ) =>
          (fun pre : ℕ → ℤ =>
            (fun s : ℕ → ℤ =>
              (fun (R : ℤ) (error : ℕ → ℤ) =>
                S g error + max 0 (Cfix + R) = 0 →
                (W : ℝ) * ((((alpha : ℝ) / 3 + 7) * ((H : ℝ) / 96)) / 512 - (M : ℝ) / 2000) +
                  ((kappa : ℝ) / 10000000) * ((H : ℝ) / 96) +
                  (∑ i ∈ Finset.range n, (Q i : ℝ) * ((b i : ℝ) / 6144000000000) / (N i : ℝ)) +
                  (∑ i ∈ Finset.range n,
                    (((V i : ℝ) / (3 * (N i : ℝ) ^ 2) + ((C : ℝ) / 11088) * (T i : ℝ) / (N i : ℝ) ^ 2 +
                      (Q i : ℝ) * ((m i : ℝ) / 100000) / (N i : ℝ) -
                      (if i = n - 1 then (kappa : ℝ) / 10000000 else 0)) * Y i)) ≤ 0)
              (S g (fun q => max 0 (s q) * r (P q) + min 0 (s q) * l (P (q + 1) - 1)))
              (fun q => max 0 ((P q : ℤ) + 1 - (P (q + 1) : ℤ)) +
                S (P (q + 1) - P q - 1) (fun u => max 0 (max 0 (s q) - (pre (P q + 1 + u) - pre (P q))))))
            (fun q => pre (P (q + 1)) - pre (P q)))
          (fun t => S t d))
          (fun k f => ((List.range k).map f).sum)
          (fun i => 10000000 * (3696 * V i + C * T i) * (j i : ℤ) ^ 2 +
            25572298752000 * (j i : ℤ) * Q i * m i -
            (if i = n - 1 then 5897749490093260800 * kappa else 0))
          (W * (23998004110080000000000000 * (alpha + 21) * H -
              1769324847027978240000000000 * M) +
            3686093431308288000000 * kappa * H +
            24972948000 * ((List.range n).map (fun i => Q i * (j i : ℤ) * b i)).sum) := by
    intro hZero
    let d (i : ℕ) : ℤ :=
      10000000 * (3696 * V i + C * T i) * (j i : ℤ) ^ 2 +
        25572298752000 * (j i : ℤ) * Q i * m i -
        (if i = n - 1 then 5897749490093260800 * kappa else 0)
    let Cfix : ℤ := W * (23998004110080000000000000 * (alpha + 21) * H -
        1769324847027978240000000000 * M) +
      3686093431308288000000 * kappa * H +
      24972948000 * ((List.range n).map (fun i => Q i * (j i : ℤ) * b i)).sum
    have hBoxCast : ∀ i < n,
        (l i : ℝ) / ((60000 : ℕ) : ℝ) ≤ Y i ∧
          Y i ≤ (r i : ℝ) / ((60000 : ℕ) : ℝ) := by
      simpa only [Nat.cast_ofNat] using hBox
    have hBound := long_executable_grouped_integer_support_with_shift
      n g 58977494900932608000000000 60000 (by norm_num) (by norm_num)
      d l r Cfix Y P hFirst hLast hY hBoxCast hZero
    change (Cfix : ℝ) / (((58977494900932608000000000 : ℕ) : ℝ) * ((60000 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range n, ((d i : ℝ) / ((58977494900932608000000000 : ℕ) : ℝ)) * Y i) ≤ 0 at hBound
    have hScale : (58977494900932608000000000 : ℝ) * 60000 = 3538649694055956480000000000000 := by
      norm_num
    rw [Nat.cast_ofNat, Nat.cast_ofNat, hScale] at hBound
    have hEndpoint := long_signed_integer_endpoint_common_scaling_equality
      n N j hNj W alpha H C M kappa V T Q m b Y
    exact hEndpoint.ge.trans hBound
theorem long_table_d_two_analytic_bit_sum_caps (F B : ℕ → ℕ → ℕ)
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
                (fun l q => if l ≤ q then 1 / ((q : ℝ) * ((q : ℝ) + 1)) else 0)) → S ≤ M) :
      Cap (1 / 3) (5 / 16) (15 / 17) (7 / 1000) ∧ Cap (1 / 3) (1 / 3) (10 / 11) (7 / 1000) := by
    let a : ℝ := 1 / 3
    have ha : 0 ≤ a := by norm_num [a]
    have cut_indices (p : ℕ) (hp : p < 9) : 1 ≤ (2 : ℕ) ^ p ∧ (2 : ℕ) ^ p ≤ 512 := by
      have hTwo : 0 < (2 : ℕ) := by norm_num
      have hPow := Nat.pow_le_pow_right hTwo (Nat.le_of_lt hp)
      have hp9 : (2 : ℕ) ^ 9 = 512 := by norm_num
      rw [hp9] at hPow
      exact ⟨pow_pos hTwo p, hPow⟩
    have cap (c h : ℝ) (hPair : (c = 15 / 17 ∧ h = 5 / 16) ∨ (c = 10 / 11 ∧ h = 1 / 3)) :
        Cap (1 / 3) h c (7 / 1000) := by
      apply (hCap (1 / 3) h c (7 / 1000)).2
      intro d T S x m hT hx hMass hm hScore
      apply le_of_not_gt
      intro hAbove
      have hh : h ≤ 1 / 3 := by rcases hPair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
      have hc0 : 0 ≤ c := by rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
      have hc1 : c ≤ 1 := by rcases hPair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
      let L (q : ℕ) : ℕ := 2 ^ q
      let N := (2 : ℝ) ^ d
      let z (j : ℕ) := ∑ r ∈ Finset.range j, x r
      let LiftData (u Y U : ℕ → ℝ) : Prop :=
        (∀ j : ℕ, 1 ≤ j → j ≤ T → 0 ≤ u j) ∧
        Y 0 = z 1 ∧
        (∀ q < 9, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) ∧
        (∀ q < 8, Y q ≤ Y (q + 1)) ∧
        ∀ q < 8, ∀ l h₁ a b : ℝ,
          (q = 0 ∧ l ≤ 0 ∧ Y 0 ≤ h₁) ∨ (0 < q ∧ l ≤ Y (q - 1) ∧ Y (q + 1) ≤ h₁) →
          (∀ v e : ℝ, 0 ≤ v → v ≤ 1 / 3 → l ≤ v → v ≤ h₁ → 0 ≤ e →
            (∀ k : ℕ, (2 : ℝ) ^ k * v ≤ 1 →
              min ((k : ℝ) * v) (1 / (2 : ℝ) ^ k + ((k : ℝ) - 3) * v) ≤ e) →
            a * v + b ≤ e) →
          a * Y q + b ≤ U q
      let StrictCuts (Y U : ℕ → ℝ) : Prop :=
        ∀ p : ℕ, p < 9 → (7 : ℝ) / 1000 < ((1 : ℝ) / 3 + 7) * h / 512 +
          ∑ q ∈ Finset.range 9,
            (((if q < p then (1 : ℝ) / 3 + (1 - c) * ((q : ℝ) - 1) else
              if q = p then (1 : ℝ) / 3 - 3 + (1 - 2 * c) * (q : ℝ) else (1 : ℝ) / 3 + (q : ℝ) - 3) * Y q -
              (if p ≤ q then (1 : ℝ) else 0) * U q) / (2 * ((2 ^ q : ℕ) : ℝ)))
      have contradict (u Y U : ℕ → ℝ) (data : LiftData u Y U) (cuts : StrictCuts Y U) : False :=
        long_table_d_analytic_strict_cut_contradiction Y U c h hPair
          data.2.2.1 data.2.2.2.1 cuts data.2.2.2.2
      let u (j : ℕ) := (B d (m (j - 1)) : ℝ) / N - 2 * z j
      let w (q j : ℕ) := 2 * (L q : ℝ) * (1 / ((j : ℝ) * ((j : ℝ) + 1)))
      let Y (q : ℕ) := ∑ j ∈ Finset.Ico (L q) (2 * L q), w q j * z j
      let U (q : ℕ) := ∑ j ∈ Finset.Ico (L q) (2 * L q), w q j * u j
      let coeff (l q : ℕ) : ℝ := ((1 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (q : ℝ) / (l : ℝ)))) *
        (2 * (F q q : ℝ) / (q : ℝ))) / (q : ℝ) - 2 / ((max q l : ℕ) : ℝ)
      let pcut (l q : ℕ) : ℝ := if l ≤ q then 1 / ((q : ℝ) * ((q : ℝ) + 1)) else 0
      let score (l : ℕ) := ∑ r ∈ Finset.range T, (coeff l (r + 1) * x r - pcut l (r + 1) * u (r + 1))
      have data : LiftData u Y U := by
        dsimp only [LiftData, u, Y, U, w, L, N, z]
        exact long_dyadic_averaged_defect_interval_lift F B hF hB d T hT x m h hx hMass hh hm
      have hu : ∀ j : ℕ, 1 ≤ j → j ≤ T → 0 ≤ u j := data.1
      have score_bound (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ 512) : S ≤ score l := by
        have hs := hScore l hl1 hl2
        change S ≤ ∑ r ∈ Finset.range T, (coeff l (r + 1) * x r - pcut l (r + 1) *
          ((B d (m r) : ℝ) / N - 2 * ((m r : ℝ) / N))) at hs
        refine hs.trans_eq (Finset.sum_congr rfl ?_)
        intro r hr
        have hrz : (m r : ℝ) / N = z (r + 1) := (hm r (Finset.mem_range.mp hr)).2
        have hDef : (B d (m r) : ℝ) / N - 2 * ((m r : ℝ) / N) = u (r + 1) := by
          change (B d (m r) : ℝ) / N - 2 * ((m r : ℝ) / N) = (B d (m r) : ℝ) / N - 2 * z (r + 1)
          rw [hrz]
        rw [hDef]
      refine contradict u Y U data ?_
      intro p hp
      have hIndices := cut_indices p hp
      have hRaw := score_bound (L p) hIndices.1 hIndices.2
      have hAggregate := long_actual_dyadic_cut_aggregate_bound F hF T p hT hp a c h ha hc0 hc1 x u hx hu hMass
      exact hAbove.trans_le (hRaw.trans hAggregate)
    exact ⟨cap (15 / 17) (5 / 16) (Or.inl ⟨rfl, rfl⟩), cap (10 / 11) (1 / 3) (Or.inr ⟨rfl, rfl⟩)⟩
theorem long_cert_scan_runrows_width_and_a01_getd (prior : List (Option Int)) (vals : List Int) (lo hi k : Nat) (best : Option Int) (states : List (Option Int)) (rows : List (Nat × Nat × List Int)) : ((prior.length = vals.length) → (LongCert.scan prior vals lo hi k best).length = prior.length) ∧ ((∀ r ∈ rows, r.2.2.length = states.length) → (LongCert.runRows states rows).length = states.length) ∧ ((LongCert.runRows (LongCert.firstRow 5) LongCert.A01inputs).length = 5 ∧ (LongCert.runRows (LongCert.firstRow 5) LongCert.A01inputs).getD 4 none = some (9261000 : Int)) := by
    have hscan : ∀ (p : List (Option Int)) (v : List Int) (lo hi k : Nat) (best : Option Int),
        p.length = v.length → (LongCert.scan p v lo hi k best).length = p.length := by
      intro p
      induction p with
      | nil =>
        intro v lo hi k best h
        cases v with
        | nil => rfl
        | cons b bs => simp at h
      | cons a xs ih =>
        intro v lo hi k best h
        cases v with
        | nil => simp at h
        | cons b bs =>
          simp at h
          simp only [LongCert.scan, List.length_cons]
          rw [ih bs lo hi (k + 1) (LongCert.stepMax best (LongCert.cell a b lo hi k)) h]
    have hrun : ∀ (rows : List (Nat × Nat × List Int)) (states : List (Option Int)),
        (∀ r ∈ rows, r.2.2.length = states.length) →
        (LongCert.runRows states rows).length = states.length := by
      intro rows
      induction rows with
      | nil =>
        intro states h
        rfl
      | cons r rs ih =>
        intro states h
        have hr : r.2.2.length = states.length := h r (by simp)
        have hscanEq : (LongCert.scan states r.2.2 r.1 r.2.1 0 none).length = states.length :=
          hscan states r.2.2 r.1 r.2.1 0 none hr.symm
        have htail : ∀ s ∈ rs, s.2.2.length =
            (LongCert.scan states r.2.2 r.1 r.2.1 0 none).length := by
          intro s hs
          have hs' : s.2.2.length = states.length := h s (by simp [hs])
          exact hs'.trans hscanEq.symm
        have hrec := ih (LongCert.scan states r.2.2 r.1 r.2.1 0 none) htail
        change (LongCert.runRows (LongCert.scan states r.2.2 r.1 r.2.1 0 none) rs).length = states.length
        rw [hrec, hscanEq]
    constructor
    · exact hscan prior vals lo hi k best
    · constructor
      · exact hrun rows states
      · have hcond : ∀ r ∈ LongCert.A01inputs, r.2.2.length = (LongCert.firstRow 5).length := by
          simp [LongCert.A01inputs, LongCert.firstRow]
        have hlen5 : (LongCert.runRows (LongCert.firstRow 5) LongCert.A01inputs).length = 5 := by
          have h := hrun LongCert.A01inputs (LongCert.firstRow 5) hcond
          simpa [LongCert.firstRow] using h
        constructor
        · exact hlen5
        · simp [List.getD, LongCert.A01_dp_test]
theorem long_exact_signed_endpoints_imply_interpolated_score_bound (n : ℕ) (hn : 0 < n) (N j : ℕ → ℕ) (hNj : ∀ i < n, N i * j i = 23063040)
        (W alpha M kappa H0 C0 H1 C1 : ℤ) (V T Q m b : ℕ → ℤ)
        (hW : 0 < W) (hQ : ∀ i < n, Q i ≤ 0) (hKappa : 0 ≤ kappa)
        (Y U : ℕ → ℝ) (S h c theta : ℝ)
        (hTheta0 : 0 ≤ theta) (hTheta1 : theta ≤ 1)
        (hh : h = (1 - theta) * ((H0 : ℝ) / 96) + theta * ((H1 : ℝ) / 96))
        (hc : c = (1 - theta) * ((C0 : ℝ) / 11088) + theta * ((C1 : ℝ) / 11088))
        (hLast : Y (n - 1) ≤ h)
        (hU : ∀ i < n, ((m i : ℝ) / 100000) * Y i + (b i : ℝ) / 6144000000000 ≤ U i)
        (hEval : 0 ≤
          (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x)
            ([W] ++ (List.range n).map V ++ (List.range n).map T ++ (List.range n).map Q)
            ([((alpha : ℝ) / 3 + 7) * h / 512 - S] ++
              (List.range n).map (fun i => Y i / (3 * (N i : ℝ) ^ 2)) ++
              (List.range n).map (fun i => c * Y i / (N i : ℝ) ^ 2) ++
              (List.range n).map (fun i => U i / (N i : ℝ)))).sum) :
        (fun endpoint : ℤ → ℤ → ℝ =>
          endpoint H0 C0 ≤ 0 → endpoint H1 C1 ≤ 0 → S ≤ (M : ℝ) / 2000)
          (fun H C =>
            (fun (Cfix : ℤ) (d : ℕ → ℤ) =>
              (Cfix : ℝ) / 3538649694055956480000000000000 +
                (∑ i ∈ Finset.range n, ((d i : ℝ) / 58977494900932608000000000) * Y i))
              (W * (23998004110080000000000000 * (alpha + 21) * H -
                  1769324847027978240000000000 * M) +
                3686093431308288000000 * kappa * H +
                24972948000 * ((List.range n).map (fun i => Q i * (j i : ℤ) * b i)).sum)
              (fun i =>
                10000000 * (3696 * V i + C * T i) * (j i : ℤ) ^ 2 +
                  25572298752000 * (j i : ℤ) * Q i * m i -
                  (if i = n - 1 then 5897749490093260800 * kappa else 0))) := by
    intro hEndpoint0 hEndpoint1
    have hN (i : ℕ) (hi : i < n) : 0 < N i := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hProd := hNj i hi
      rw [hz, zero_mul] at hProd
      norm_num at hProd
    have hK : 0 ≤ (kappa : ℝ) / 10000000 :=
      div_nonneg (by exact_mod_cast hKappa) (by norm_num)
    have hRow := long_normalized_integer_row_two_endpoint_score_principle n hn N hN
      Y U (fun i => (m i : ℝ) / 100000) (fun i => (b i : ℝ) / 6144000000000)
      V T Q W hQ hW ((alpha : ℝ) / 3) S ((M : ℝ) / 2000) ((kappa : ℝ) / 10000000)
      h c ((H0 : ℝ) / 96) ((C0 : ℝ) / 11088) ((H1 : ℝ) / 96) ((C1 : ℝ) / 11088) theta
      hK hTheta0 hTheta1 hh hc hLast hU hEval
    have hEq0 := long_signed_integer_endpoint_common_scaling_equality
      n N j hNj W alpha H0 C0 M kappa V T Q m b Y
    have hEq1 := long_signed_integer_endpoint_common_scaling_equality
      n N j hNj W alpha H1 C1 M kappa V T Q m b Y
    exact hRow (hEq0.ge.trans hEndpoint0) (hEq1.ge.trans hEndpoint1)
theorem long_dyadic_defect_of_exact_affine_endpoint_tests (d m k i : ℕ) (hm : 3 * m ≤ 2 ^ d) (l r a b : ℝ)
        (hlz : l ≤ (m : ℝ) / (2 : ℝ) ^ d) (hzr : (m : ℝ) / (2 : ℝ) ^ d ≤ r)
        (hSegment : k = 0 ∨
          ((2 : ℝ) / 3 ≤ (2 : ℝ) ^ k * l ∧
            (2 : ℝ) ^ k * l ≤ (2 : ℝ) ^ k * r ∧ (2 : ℝ) ^ k * r ≤ 1) ∨
          (1 ≤ (2 : ℝ) ^ k * l ∧
            (2 : ℝ) ^ k * l ≤ (2 : ℝ) ^ k * r ∧ (2 : ℝ) ^ k * r ≤ 4 / 3)) :
        (fun z D : ℝ =>
          (fun envelope : ℝ → ℝ =>
            (fun test : ℝ → Prop => test l → test r →
              a * z + b ≤ (LongAudit.B d m : ℝ) / (2 : ℝ) ^ d - 2 * z)
              (fun x =>
                (fun y : ℝ =>
                  (2 : ℝ) ^ i * y ≤ 1 ∧ a * x + b ≤
                    if k = 0 then envelope y else
                      ((k : ℝ) - 2) * x + (1 / D) * (2 * max 0 (1 - D * x) + envelope y))
                  (if k = 0 then x else |D * x - 1|)))
            (fun y => min ((i : ℝ) * y) (1 / (2 : ℝ) ^ i + ((i : ℝ) - 3) * y)))
          ((m : ℝ) / (2 : ℝ) ^ d) ((2 : ℝ) ^ k) := by
    intro hLeft hRight
    by_cases hk : k = 0
    · simp only [ite_eq_left hk] at hLeft hRight
      have hSimple := long_dyadic_defect_lower_envelope_and_affine_interval
        LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) d m hm
      exact hSimple.2.2 i l r a b hlz hzr hRight.1 hLeft.2 hRight.2
    · let D : ℝ := (2 : ℝ) ^ k
      let z : ℝ := (m : ℝ) / (2 : ℝ) ^ d
      let envelope (y : ℝ) := min ((i : ℝ) * y) (1 / (2 : ℝ) ^ i + ((i : ℝ) - 3) * y)
      let defect (e s : ℕ) : ℝ := (LongAudit.B e s : ℝ) / (2 : ℝ) ^ e -
        2 * ((s : ℝ) / (2 : ℝ) ^ e)
      let slope := a - ((k : ℝ) - 2)
      let intercept := slope + D * b
      have hD : 0 < D := by unfold D; positivity
      have hInv : D * (1 / D) = 1 := by rw [one_div, mul_inv_cancel₀ (ne_of_gt hD)]
      have hLZ : D * l ≤ D * z := mul_le_mul_of_nonneg_left hlz hD.le
      have hZR : D * z ≤ D * r := mul_le_mul_of_nonneg_left hzr hD.le
      have hSide : ((2 : ℝ) / 3 ≤ D * l ∧ D * l ≤ D * r ∧ D * r ≤ 1) ∨
          (1 ≤ D * l ∧ D * l ≤ D * r ∧ D * r ≤ 4 / 3) := hSegment.resolve_left hk
      have hBounds : (2 : ℝ) / 3 ≤ D * z ∧ D * z ≤ 4 / 3 := by
        rcases hSide with ⟨hl, _, hr⟩ | ⟨hl, _, hr⟩
        · exact ⟨hl.trans hLZ, hZR.trans (hr.trans (by norm_num))⟩
        · exact ⟨(by norm_num : (2 : ℝ) / 3 ≤ 1).trans (hl.trans hLZ), hZR.trans hr⟩
      obtain ⟨e, s, hs, hFold, hNorm⟩ := long_dyadic_defect_nested_normalization
        LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) d m k
        (by omega) hBounds.1 hBounds.2
      change (s : ℝ) / (2 : ℝ) ^ e = |D * z - 1| at hFold
      change defect d m = ((k : ℝ) - 2) * z +
        (1 / D) * (2 * max 0 (1 - D * z) + defect e s) at hNorm
      have hInterval := (long_dyadic_defect_lower_envelope_and_affine_interval
        LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) e s hs).2.2
      simp only [ite_eq_right hk] at hLeft hRight
      let shifted (x : ℝ) := D * (a * x + b - ((k : ℝ) - 2) * x) - 2 * max 0 (1 - D * x)
      have clearScale (x : ℝ)
          (hx : a * x + b ≤ ((k : ℝ) - 2) * x +
            (1 / D) * (2 * max 0 (1 - D * x) + envelope |D * x - 1|)) :
          shifted x ≤ envelope |D * x - 1| := by
        have h := mul_le_mul_of_nonneg_left hx hD.le
        rw [mul_add D (((k : ℝ) - 2) * x), ← mul_assoc D (1 / D), hInv, one_mul] at h
        unfold shifted
        linarith only [h]
      have hLeftFit := clearScale l hLeft.2
      have hRightFit := clearScale r hRight.2
      have lower (x : ℝ) (hx : D * x ≤ 1) :
          |D * x - 1| = 1 - D * x ∧ shifted x = -(slope + 2) * (1 - D * x) + intercept := by
        constructor
        · rw [abs_of_nonpos (sub_nonpos.mpr hx)]
          ring
        · unfold shifted intercept slope
          rw [max_eq_right (sub_nonneg.mpr hx)]
          ring
      have upper (x : ℝ) (hx : 1 ≤ D * x) :
          |D * x - 1| = D * x - 1 ∧ shifted x = slope * (D * x - 1) + intercept := by
        constructor
        · exact abs_of_nonneg (sub_nonneg.mpr hx)
        · unfold shifted intercept slope
          rw [max_eq_left (sub_nonpos.mpr hx)]
          ring
      have hFit : shifted z ≤ defect e s := by
        rcases hSide with ⟨_, _, hr⟩ | ⟨hl, _, _⟩
        · have hR := lower r hr
          have hZ := lower z (hZR.trans hr)
          have hL := lower l (hLZ.trans (hZR.trans hr))
          have hCap : (2 : ℝ) ^ i * |D * l - 1| ≤ 1 := hLeft.1
          rw [hL.1] at hCap
          rw [hR.1, hR.2] at hRightFit
          rw [hL.1, hL.2] at hLeftFit
          have hFoldLower := hFold.trans hZ.1
          have hAt := hInterval i (1 - D * r) (1 - D * l) (-(slope + 2)) intercept
            (by rw [hFoldLower]; exact sub_le_sub_left hZR 1)
            (by rw [hFoldLower]; exact sub_le_sub_left hLZ 1) hCap hRightFit hLeftFit
          rw [hZ.2, ← hFoldLower]
          exact hAt
        · have hL := upper l hl
          have hZ := upper z (hl.trans hLZ)
          have hR := upper r (hl.trans (hLZ.trans hZR))
          have hCap : (2 : ℝ) ^ i * |D * r - 1| ≤ 1 := hRight.1
          rw [hR.1] at hCap
          rw [hL.1, hL.2] at hLeftFit
          rw [hR.1, hR.2] at hRightFit
          have hFoldUpper := hFold.trans hZ.1
          have hAt := hInterval i (D * l - 1) (D * r - 1) slope intercept
            (by rw [hFoldUpper]; exact sub_le_sub_right hLZ 1)
            (by rw [hFoldUpper]; exact sub_le_sub_right hZR 1) hCap hLeftFit hRightFit
          rw [hZ.2, ← hFoldUpper]
          exact hAt
      change a * z + b ≤ defect d m
      rw [hNorm]
      apply le_of_not_gt
      intro hOpp
      have hMult := mul_lt_mul_of_pos_left hOpp hD
      rw [mul_add, ← mul_assoc D (1 / D), hInv, one_mul] at hMult
      unfold shifted at hFit
      linarith only [hFit, hMult]
theorem long_table_g_cap_of_aligned_knot_strict_cut_contradiction (n : ℕ) (P : ℕ → ℕ) (hFirst : P 0 = 1) (hLast : P n = 512)
    (hMono : StrictMonoOn P (Set.Icc 0 n))
    (hAligned : ∀ q < n, ∃ i k : ℕ, 1 ≤ i ∧ i ≤ 15 ∧ (i = 8 → 2 ^ k ≤ 2) ∧
      P q = i * 2 ^ k ∧ P (q + 1) = (i + 1) * 2 ^ k)
    (hImpossible :
      (fun (a h c M : ℝ) (H : ℕ → ℝ) =>
        (fun coeff : ℕ → ℕ → ℝ =>
          ∀ (d : ℕ) (Y U : ℕ → ℝ),
            (∀ q < n, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) →
            (∀ q : ℕ, q + 1 < n → Y q ≤ Y (q + 1)) →
            (∀ q < n, ∀ lo hi s b : ℝ,
              ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
                ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
                  (if q + 1 = n then h ≤ hi else Y (q + 1) ≤ hi))) →
              (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
                lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
                s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
                  (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
              s * Y q + b ≤ U q) →
            (∀ p < n, (∃ r ≤ n, P r = 2 * P p) →
              M < (a + 7) * h / 512 + ∑ q ∈ Finset.range n,
                ((coeff (P p) (P q) - coeff (P p) (P (q + 1))) * Y q -
                  (if p ≤ q then (1 : ℝ) else 0) * H q * U q)) →
            False)
          (fun l j => (a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
            (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)))
        (4 / 3) (7 / 24) (101 / 112) (11 / 400)
        (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ))) : LongTargets.G_cap := by
    let a : ℝ := 4 / 3
    let h : ℝ := 7 / 24
    let c : ℝ := 101 / 112
    let M : ℝ := 11 / 400
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    let coeff (l j : ℕ) : ℝ :=
      (a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
      (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    have hh : h ≤ 1 / 3 := by norm_num [h]
    have ha : 0 ≤ a := by norm_num [a]
    have hc0 : 0 ≤ c := by norm_num [c]
    have hc1 : c ≤ 1 := by norm_num [c]
    have hF : ∀ d j : ℕ, LongAudit.F d j =
        ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2 := fun _ _ => rfl
    have hB : ∀ d j : ℕ, LongAudit.B d j = d * j - 2 * LongAudit.F d j := fun _ _ => rfl
    have knot_le (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : P i ≤ P j := by
      rcases lt_or_eq_of_le hij with hlt | rfl
      · exact (hMono ⟨Nat.zero_le i, hlt.le.trans hj⟩ ⟨Nat.zero_le j, hj⟩ hlt).le
      · exact le_rfl
    change LongAudit.Cap a h c M
    intro d T S x m hT hx hMass hm hScore
    apply le_of_not_gt
    intro hAbove
    let N := (2 : ℝ) ^ d
    let z (j : ℕ) := ∑ r ∈ Finset.range j, x r
    let LiftData (u Y U : ℕ → ℝ) : Prop :=
      (∀ j : ℕ, 1 ≤ j → j ≤ T → 0 ≤ u j) ∧
      (∀ q < n, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) ∧
      (∀ q : ℕ, q + 1 < n → Y q ≤ Y (q + 1)) ∧
      (∀ q < n, P (q + 1) = P q + 1 → Y q = z (P q) ∧ U q = u (P q)) ∧
      ∀ q < n, ∀ lo hi s b : ℝ,
        ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
          ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
            (if q + 1 = n then h ≤ hi else Y (q + 1) ≤ hi))) →
        (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
          lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
          s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
            (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
        s * Y q + b ≤ U q
    have contradict (u Y U : ℕ → ℝ) (data : LiftData u Y U) :
        (∀ p < n, (∃ r ≤ n, P r = 2 * P p) →
        M < (a + 7) * h / 512 + ∑ q ∈ Finset.range n,
          ((coeff (P p) (P q) - coeff (P p) (P (q + 1))) * Y q -
            (if p ≤ q then (1 : ℝ) else 0) * H q * U q)) → False :=
      hImpossible d Y U data.2.1 data.2.2.1 data.2.2.2.2
    let u (j : ℕ) := (LongAudit.B d (m (j - 1)) : ℝ) / N - 2 * z j
    let w (q j : ℕ) : ℝ := (1 / ((j : ℝ) * ((j : ℝ) + 1))) / H q
    let Y (q : ℕ) := ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * z j
    let U (q : ℕ) := ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * u j
    let pcut (l j : ℕ) : ℝ := if l ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0
    let score (l : ℕ) := ∑ r ∈ Finset.range T,
      (coeff l (r + 1) * x r - pcut l (r + 1) * u (r + 1))
    have data : LiftData u Y U := by
      dsimp only [LiftData, u, Y, U, w, H, N, z]
      exact long_integer_knot_averaged_defect_interval_lift LongAudit.F LongAudit.B hF hB
        d T n hT P hFirst hLast hMono x m h hx hMass hh hm
    have hu : ∀ j : ℕ, 1 ≤ j → j ≤ T → 0 ≤ u j := data.1
    have score_bound (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ 512) : S ≤ score l := by
      have hs := hScore l hl1 hl2
      change S ≤ ∑ r ∈ Finset.range T, (coeff l (r + 1) * x r - pcut l (r + 1) *
        ((LongAudit.B d (m r) : ℝ) / N - 2 * ((m r : ℝ) / N))) at hs
      refine hs.trans_eq (Finset.sum_congr rfl ?_)
      intro r hr
      have hrz : (m r : ℝ) / N = z (r + 1) := (hm r (Finset.mem_range.mp hr)).2
      have hDef : (LongAudit.B d (m r) : ℝ) / N - 2 * ((m r : ℝ) / N) = u (r + 1) := by
        change (LongAudit.B d (m r) : ℝ) / N - 2 * ((m r : ℝ) / N) =
          (LongAudit.B d (m r) : ℝ) / N - 2 * z (r + 1)
        rw [hrz]
      rw [hDef]
    refine contradict u Y U data ?_
    intro p hp hDouble
    have hPos : 1 ≤ P p := by simpa only [hFirst] using knot_le 0 p (Nat.zero_le p) hp.le
    have hBound : P p ≤ 512 := by simpa only [hLast] using knot_le p n hp.le le_rfl
    have hRaw := score_bound (P p) hPos hBound
    have hAggregate := long_actual_aligned_knot_analytical_cut_aggregate LongAudit.F hF
      T p n hT hp P hFirst hLast hMono hDouble hAligned a c h ha hc0 hc1 x u hx hu hMass
    exact hAbove.trans_le (hRaw.trans hAggregate)
theorem long_analytic_normalized_integer_cut_list_combination (n : ℕ) (base : ℝ) (x y z : ℕ → ℝ) (W : ℕ → ℤ) (V T Q : ℕ → ℕ → ℤ)
        (pairs : List (ℕ × ℕ)) (hPositive : 0 < (pairs.map Prod.snd).sum) :
        (fun (Eval : List ℝ → List ℤ → ℝ) (X : List ℝ)
          (row : ℤ → (ℕ → ℤ) → (ℕ → ℤ) → (ℕ → ℤ) → List ℤ) (mix : (ℕ → ℤ) → ℤ) =>
          (∀ p ∈ pairs, 0 < W p.1 ∧ (∀ i < n, Q p.1 i ≤ 0) ∧
            0 ≤ Eval X (row (W p.1) (V p.1) (T p.1) (Q p.1))) →
          0 < mix W ∧ (∀ i < n, mix (fun k => Q k i) ≤ 0) ∧
            0 ≤ Eval X (row (mix W) (fun i => mix (fun k => V k i))
              (fun i => mix (fun k => T k i)) (fun i => mix (fun k => Q k i))))
          (fun X c => (List.zipWith (fun (k : ℤ) (u : ℝ) => (k : ℝ) * u) c X).sum)
          ([base] ++ (List.range n).map x ++ (List.range n).map y ++ (List.range n).map z)
          (fun w v t q => [w] ++ (List.range n).map v ++ (List.range n).map t ++ (List.range n).map q)
          (fun f => (pairs.map (fun p => (p.2 : ℤ) * f p.1)).sum) := by
      let Eval (X : List ℝ) (c : List ℤ) : ℝ :=
        (List.zipWith (fun (k : ℤ) (u : ℝ) => (k : ℝ) * u) c X).sum
      let X := [base] ++ (List.range n).map x ++ (List.range n).map y ++ (List.range n).map z
      let row (w : ℤ) (v t q : ℕ → ℤ) :=
        [w] ++ (List.range n).map v ++ (List.range n).map t ++ (List.range n).map q
      let mix (ps : List (ℕ × ℕ)) (f : ℕ → ℤ) := (ps.map (fun p => (p.2 : ℤ) * f p.1)).sum
      let Good (p : ℕ × ℕ) : Prop := 0 < W p.1 ∧ (∀ i < n, Q p.1 i ≤ 0) ∧
        0 ≤ Eval X (row (W p.1) (V p.1) (T p.1) (Q p.1))
      change (∀ p ∈ pairs, Good p) → 0 < mix pairs W ∧ (∀ i < n, mix pairs (fun k => Q k i) ≤ 0) ∧
        0 ≤ Eval X (row (mix pairs W) (fun i => mix pairs (fun k => V k i))
          (fun i => mix pairs (fun k => T k i)) (fun i => mix pairs (fun k => Q k i)))
      intro hRows
      have hRange (f : ℕ → ℤ) (u : ℕ → ℝ) :
          (∑ i ∈ Finset.range n, (f i : ℝ) * u i) = Eval ((List.range n).map u) ((List.range n).map f) :=
        long_analytic_integer_row_combination_cancellation_and_range_evaluation.2.2.2.2.1 n f u
      have hAppend (A B : List ℝ) (a b : List ℤ) (ha : a.length = A.length) :
          Eval (A ++ B) (a ++ b) = Eval A a + Eval B b :=
        long_analytic_integer_row_combination_cancellation_and_range_evaluation.2.2.2.2.2 A B a b ha
      have hEval (w : ℤ) (v t q : ℕ → ℤ) :
          Eval X (row w v t q) = (w : ℝ) * base +
            ((∑ i ∈ Finset.range n, (v i : ℝ) * x i) +
              ((∑ i ∈ Finset.range n, (t i : ℝ) * y i) + (∑ i ∈ Finset.range n, (q i : ℝ) * z i))) := by
        have hx : ((List.range n).map v).length = ((List.range n).map x).length := by simp
        have hy : ((List.range n).map t).length = ((List.range n).map y).length := by simp
        dsimp only [X, row]
        simp only [List.append_assoc]
        rw [hAppend _ _ _ _ rfl, hAppend _ _ _ _ hx, hAppend _ _ _ _ hy,
          ← hRange v x, ← hRange t y, ← hRange q z]
        simp [Eval]
      have hSumMix (r : ℕ) (f g : ℕ → ℤ) (u : ℕ → ℝ) :
          (∑ i ∈ Finset.range n, (((r : ℤ) * f i + g i : ℤ) : ℝ) * u i) =
            (r : ℝ) * (∑ i ∈ Finset.range n, (f i : ℝ) * u i) +
              ∑ i ∈ Finset.range n, (g i : ℝ) * u i := by
        calc
          _ = ∑ i ∈ Finset.range n, ((r : ℝ) * ((f i : ℝ) * u i) + (g i : ℝ) * u i) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            push_cast
            ring
          _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      have hEvalMix (r : ℕ) (w₀ w₁ : ℤ) (v₀ v₁ t₀ t₁ q₀ q₁ : ℕ → ℤ) :
          Eval X (row ((r : ℤ) * w₀ + w₁) (fun i => (r : ℤ) * v₀ i + v₁ i)
            (fun i => (r : ℤ) * t₀ i + t₁ i) (fun i => (r : ℤ) * q₀ i + q₁ i)) =
            (r : ℝ) * Eval X (row w₀ v₀ t₀ q₀) + Eval X (row w₁ v₁ t₁ q₁) := by
        simp only [hEval, hSumMix]
        push_cast
        ring
      have hAll (ps : List (ℕ × ℕ)) (hs : ∀ p ∈ ps, Good p) :
          ((ps.map Prod.snd).sum : ℤ) ≤ mix ps W ∧ (∀ i < n, mix ps (fun k => Q k i) ≤ 0) ∧
            0 ≤ Eval X (row (mix ps W) (fun i => mix ps (fun k => V k i))
              (fun i => mix ps (fun k => T k i)) (fun i => mix ps (fun k => Q k i))) := by
        induction ps with
        | nil =>
          refine ⟨le_rfl, ?_, ?_⟩
          · intro i hi
            simp [mix]
          · rw [hEval]
            simp [mix]
        | cons p ps ih =>
          have hHead : Good p := hs p List.mem_cons_self
          obtain ⟨hW, hQ, hE⟩ := hHead
          obtain ⟨hTailW, hTailQ, hTailE⟩ := ih (fun q hq => hs q (List.mem_cons_of_mem p hq))
          have hr : 0 ≤ (p.2 : ℤ) := Nat.cast_nonneg _
          have hWOne : 1 ≤ W p.1 := Int.add_one_le_iff.mpr hW
          refine ⟨?_, ?_, ?_⟩
          · change ((p.2 + (ps.map Prod.snd).sum : ℕ) : ℤ) ≤ (p.2 : ℤ) * W p.1 + mix ps W
            rw [Nat.cast_add]
            have hPart : (p.2 : ℤ) ≤ (p.2 : ℤ) * W p.1 := calc
              (p.2 : ℤ) = (p.2 : ℤ) * 1 := (mul_one _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hWOne hr
            exact add_le_add hPart hTailW
          · intro i hi
            change (p.2 : ℤ) * Q p.1 i + mix ps (fun k => Q k i) ≤ 0
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hr (hQ i hi)) (hTailQ i hi)
          · change 0 ≤ Eval X (row ((p.2 : ℤ) * W p.1 + mix ps W)
              (fun i => (p.2 : ℤ) * V p.1 i + mix ps (fun k => V k i))
              (fun i => (p.2 : ℤ) * T p.1 i + mix ps (fun k => T k i))
              (fun i => (p.2 : ℤ) * Q p.1 i + mix ps (fun k => Q k i)))
            rw [hEvalMix]
            exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hE) hTailE
      obtain ⟨hWMix, hQMix, hEvalMixNonneg⟩ := hAll pairs hRows
      exact ⟨(Nat.cast_pos.mpr hPositive).trans_le hWMix, hQMix, hEvalMixNonneg⟩
theorem long_dyadic_defect_of_signed_profile_interval_cover (s : ℕ) (hs : 0 < s) (X : ℕ → ℤ) (k i : ℕ → ℕ) (m b : ℤ) :
        (fun Z M : ℤ =>
          (fun w Ltest : ℕ → ℤ → ℤ =>
            (fun (E : ℕ → ℤ → ℤ) (side : ℕ → ℤ) =>
              ((List.range s).map (fun t => E t (X t) + E t (X (t + 1)) + side t)).sum = 0 →
              ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
                (fun z : ℝ =>
                  (X 0 : ℝ) / (Z : ℝ) ≤ z → z ≤ (X s : ℝ) / (Z : ℝ) →
                  ((m : ℝ) / (M : ℝ)) * z + (b : ℝ) / 6144000000000 ≤
                    (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z)
                  ((n : ℝ) / (2 : ℝ) ^ d))
              (fun t x =>
                (fun I : ℤ =>
                  max 0 (I * w t x - Z) +
                    max 0 (I * Ltest t x - M * min
                      (I * (i t : ℤ) * w t x) (Z + I * ((i t : ℤ) - 3) * w t x)))
                  (2 ^ i t))
              (fun t =>
                (fun DL DR : ℤ =>
                  if k t = 0 then 0 else
                    min (max 0 (2 * Z - 3 * DL) + max 0 (DR - Z))
                      (max 0 (Z - DL) + max 0 (3 * DR - 4 * Z)))
                  ((2 : ℤ) ^ k t * X t) ((2 : ℤ) ^ k t * X (t + 1))))
            (fun t x => if k t = 0 then x else |(2 : ℤ) ^ k t * x - Z|)
            (fun t x => if k t = 0 then m * x + b else
              (2 : ℤ) ^ k t * (m * x + b) -
                M * (((k t : ℤ) - 2) * (2 : ℤ) ^ k t * x + 2 * max 0 (Z - (2 : ℤ) ^ k t * x))))
          61440000 100000 := by
    intro hZero d n hn hStart hEnd
    let z : ℝ := (n : ℝ) / (2 : ℝ) ^ d
    let x (t : ℕ) : ℝ := (X t : ℝ) / 61440000
    have covers (p : ℕ) (hp : 0 < p) (hEndP : z ≤ x p) :
        ∃ t < p, x t ≤ z ∧ z ≤ x (t + 1) := by
      induction p with
      | zero => omega
      | succ p ih =>
        by_cases hp0 : p = 0
        · refine ⟨p, by omega, ?_, hEndP⟩
          rw [hp0]
          exact hStart
        · by_cases hz : z ≤ x p
          · obtain ⟨t, ht, hLo, hHi⟩ := ih (Nat.pos_of_ne_zero hp0) hz
            exact ⟨t, by omega, hLo, hHi⟩
          · exact ⟨p, by omega, (lt_of_not_ge hz).le, hEndP⟩
    obtain ⟨t, ht, hLo, hHi⟩ := covers s hs hEnd
    let Z : ℤ := 61440000
    let M : ℤ := 100000
    let D (q : ℕ) : ℤ := 2 ^ k q
    let I (q : ℕ) : ℤ := 2 ^ i q
    let w (q : ℕ) (u : ℤ) : ℤ := if k q = 0 then u else |D q * u - Z|
    let Ltest (q : ℕ) (u : ℤ) : ℤ := if k q = 0 then m * u + b else
      D q * (m * u + b) - M * (((k q : ℤ) - 2) * D q * u + 2 * max 0 (Z - D q * u))
    let E (q : ℕ) (u : ℤ) : ℤ := max 0 (I q * w q u - Z) +
      max 0 (I q * Ltest q u - M * min
        (I q * (i q : ℤ) * w q u) (Z + I q * ((i q : ℤ) - 3) * w q u))
    let lower (q : ℕ) : ℤ :=
      max 0 (2 * Z - 3 * (D q * X q)) + max 0 (D q * X (q + 1) - Z)
    let upper (q : ℕ) : ℤ :=
      max 0 (Z - D q * X q) + max 0 (3 * (D q * X (q + 1)) - 4 * Z)
    let side (q : ℕ) : ℤ := if k q = 0 then 0 else min (lower q) (upper q)
    let bad (q : ℕ) : ℤ := E q (X q) + E q (X (q + 1)) + side q
    change ((List.range s).map bad).sum = 0 at hZero
    have hENonneg (q : ℕ) (u : ℤ) : 0 ≤ E q u := add_nonneg (le_max_left _ _) (le_max_left _ _)
    have hLowerNonneg (q : ℕ) : 0 ≤ lower q := add_nonneg (le_max_left _ _) (le_max_left _ _)
    have hUpperNonneg (q : ℕ) : 0 ≤ upper q := add_nonneg (le_max_left _ _) (le_max_left _ _)
    have hSideNonneg (q : ℕ) : 0 ≤ side q := by
      by_cases h : k q = 0
      · simp only [side, ite_eq_left h, le_rfl]
      · simpa only [side, ite_eq_right h] using le_min (hLowerNonneg q) (hUpperNonneg q)
    have hBadNonneg (q : ℕ) : 0 ≤ bad q :=
      add_nonneg (add_nonneg (hENonneg q (X q)) (hENonneg q (X (q + 1)))) (hSideNonneg q)
    have listSum (p : ℕ) : ((List.range p).map bad).sum = ∑ q ∈ Finset.range p, bad q := by
      induction p with
      | zero => simp
      | succ p ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
    have hFinsetZero : (∑ q ∈ Finset.range s, bad q) = 0 := (listSum s).symm.trans hZero
    have hEntry : bad t ≤ ∑ q ∈ Finset.range s, bad q :=
      Finset.single_le_sum (fun q _ => hBadNonneg q) (Finset.mem_range.mpr ht)
    have hBadZero := le_antisymm (hEntry.trans_eq hFinsetZero) (hBadNonneg t)
    change E t (X t) + E t (X (t + 1)) + side t = 0 at hBadZero
    have hLeftNonneg := hENonneg t (X t)
    have hRightNonneg := hENonneg t (X (t + 1))
    have hSegNonneg := hSideNonneg t
    have hLeftZero : E t (X t) = 0 := by omega
    have hRightZero : E t (X (t + 1)) = 0 := by omega
    have hSegZero : side t = 0 := by omega
    have maxPair {u v : ℤ} (h : max 0 u + max 0 v = 0) : u ≤ 0 ∧ v ≤ 0 := by
      have hu0 : 0 ≤ max 0 u := le_max_left _ _
      have hv0 : 0 ≤ max 0 v := le_max_left _ _
      have hu : u ≤ max 0 u := le_max_right _ _
      have hv : v ≤ max 0 v := le_max_right _ _
      omega
    have endpoint (u : ℤ) (hu : E t u = 0) :
        I t * w t u ≤ Z ∧ I t * Ltest t u ≤ M * min
          (I t * (i t : ℤ) * w t u) (Z + I t * ((i t : ℤ) - 3) * w t u) := by
      exact ⟨sub_nonpos.mp (maxPair hu).1, sub_nonpos.mp (maxPair hu).2⟩
    obtain ⟨hLCap, hLTest⟩ := endpoint (X t) hLeftZero
    obtain ⟨hRCap, hRTest⟩ := endpoint (X (t + 1)) hRightZero
    have hLeft := long_signed_profile_endpoint_scaling_soundness
      m b (X t) (k t) (i t) hLCap hLTest
    have hRight := long_signed_profile_endpoint_scaling_soundness
      m b (X (t + 1)) (k t) (i t) hRCap hRTest
    let K : ℝ := (2 : ℝ) ^ k t
    let P (u : ℕ) : ℤ := D t * X u
    have hK : 0 < K := by unfold K; positivity
    have hOrd : K * x t ≤ K * x (t + 1) :=
      mul_le_mul_of_nonneg_left (hLo.trans hHi) hK.le
    have hScale (u : ℕ) : K * x u * 61440000 = (P u : ℝ) := by
      unfold K x P D
      push_cast
      ring
    have hSide : k t = 0 ∨
        ((2 : ℝ) / 3 ≤ K * x t ∧ K * x t ≤ K * x (t + 1) ∧ K * x (t + 1) ≤ 1) ∨
        (1 ≤ K * x t ∧ K * x t ≤ K * x (t + 1) ∧ K * x (t + 1) ≤ 4 / 3) := by
      by_cases hk : k t = 0
      · exact Or.inl hk
      have hMin : min (lower t) (upper t) = 0 := by
        simpa only [side, ite_eq_right hk] using hSegZero
      right
      rcases le_total (lower t) (upper t) with hLU | hUL
      · rw [min_eq_left hLU] at hMin
        change max 0 (2 * 61440000 - 3 * P t) + max 0 (P (t + 1) - 61440000) = 0 at hMin
        obtain ⟨hL, hR⟩ := maxPair hMin
        have hLR : 2 * (61440000 : ℝ) - 3 * (P t : ℝ) ≤ 0 := by exact_mod_cast hL
        have hRR : (P (t + 1) : ℝ) - 61440000 ≤ 0 := by exact_mod_cast hR
        rw [← hScale t] at hLR
        rw [← hScale (t + 1)] at hRR
        exact Or.inl ⟨by linarith only [hLR], hOrd, by linarith only [hRR]⟩
      · rw [min_eq_right hUL] at hMin
        change max 0 (61440000 - P t) + max 0 (3 * P (t + 1) - 4 * 61440000) = 0 at hMin
        obtain ⟨hL, hR⟩ := maxPair hMin
        have hLR : (61440000 : ℝ) - (P t : ℝ) ≤ 0 := by exact_mod_cast hL
        have hRR : 3 * (P (t + 1) : ℝ) - 4 * 61440000 ≤ 0 := by exact_mod_cast hR
        rw [← hScale t] at hLR
        rw [← hScale (t + 1)] at hRR
        exact Or.inr ⟨by linarith only [hLR], hOrd, by linarith only [hRR]⟩
    exact long_dyadic_defect_of_exact_affine_endpoint_tests d n (k t) (i t) hn
      (x t) (x (t + 1)) ((m : ℝ) / 100000) ((b : ℝ) / 6144000000000)
      hLo hHi hSide hLeft hRight
theorem long_analytic_dyadic_knot_doubled_four_bit_prefix (p k : ℕ) (hp : p ≤ 16) :
        (fun g : List ℕ => 2 * LongAudit.F (p * 2 ^ k) (p * 2 ^ k) =
          2 ^ k * (2 * (g[p]?).getD 0 + k * p))
          [0, 0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32] := by
      let g : List ℕ := [0, 0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32]
      let fourBits (j : ℕ) : ℕ :=
        ((List.range j).map (fun b => ((List.range 4).map (fun i => (b / 2 ^ i) % 2)).sum)).sum
      change 2 * LongAudit.F (p * 2 ^ k) (p * 2 ^ k) = 2 ^ k * (2 * (g[p]?).getD 0 + k * p)
      have hList (m : ℕ) (f : ℕ → ℕ) : ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
          simp
      have hTable : (List.range 17).map fourBits = g := by rfl
      have hp17 : p < 17 := Nat.lt_succ_of_le hp
      have hg : fourBits p = (g[p]?).getD 0 := by
        simpa [List.getElem?_map, List.getElem?_range, hp17] using
          congrArg (fun values : List ℕ => (values[p]?).getD 0) hTable
      have hFour : LongAudit.F 4 p = fourBits p := by
        simp only [LongAudit.F, fourBits, hList]
      have hWidth : LongAudit.F 4 p = LongAudit.F p p :=
        (long_popcount_prefix_parity_and_cube_split_bound LongAudit.F (fun _ _ => rfl)).2.2.2 4 p hp
      have hZero : LongAudit.F 0 0 = 0 := by simp [LongAudit.F]
      have hBlock := (long_aligned_dyadic_block_popcount_identity_and_increment_bounds LongAudit.F
        (fun _ _ => rfl)).1 p k 0 (Nat.zero_le _)
      have hClosed : 2 * LongAudit.F (p * 2 ^ k) (p * 2 ^ k) =
          2 * 2 ^ k * LongAudit.F p p + k * p * 2 ^ k := by
        simpa only [Nat.add_zero, Nat.zero_mul, mul_zero, hZero] using hBlock
      rw [hClosed, ← hWidth, hFour, hg]
      ring
theorem long_table_b_g_shared_aligned_knots_scales_and_doubles : (fun P p D E J K R : ℕ → ℕ =>
      P 0 = 1 ∧ P 31 = 512 ∧ StrictMonoOn P (Set.Icc 0 31) ∧
      (∀ q < 31,
        1 ≤ p q ∧ p q ≤ 15 ∧ 1 ≤ D q ∧ D q = (2 : ℕ) ^ E q ∧
        (p q = 8 → D q ≤ 2) ∧ P q = p q * D q ∧
        P (q + 1) = (p q + 1) * D q ∧ p q * P (q + 1) * J q = 23063040) ∧
      (∀ t < 24, K t < 31 ∧ R t ≤ 31 ∧ P (R t) = 2 * P (K t)))
      (fun q => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64, 96, 128, 256, 512] : List ℕ)[q]?.getD 0)
      (fun q => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 2, 3, 1, 1] : List ℕ)[q]?.getD 0)
      (fun q => ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 32, 32, 128, 256] : List ℕ)[q]?.getD 0)
      (fun q => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5, 7, 8] : List ℕ)[q]?.getD 0)
      (fun q => ([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 209664, 174720, 147840, 126720, 109824, 96096, 160160, 128128, 104832, 87360, 73920, 63360, 54912, 48048, 144144, 96096, 68640, 51480, 120120, 60060, 90090, 45045] : List ℕ)[q]?.getD 0)
      (fun q => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[q]?.getD 0)
      (fun q => ([1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ)[q]?.getD 0) := by
    let P (q : ℕ) : ℕ := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64, 96, 128, 256, 512] : List ℕ)[q]?.getD 0
    let p (q : ℕ) : ℕ := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 2, 3, 1, 1] : List ℕ)[q]?.getD 0
    let D (q : ℕ) : ℕ := ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 32, 32, 128, 256] : List ℕ)[q]?.getD 0
    let E (q : ℕ) : ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5, 7, 8] : List ℕ)[q]?.getD 0
    let J (q : ℕ) : ℕ := ([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 209664, 174720, 147840, 126720, 109824, 96096, 160160, 128128, 104832, 87360, 73920, 63360, 54912, 48048, 144144, 96096, 68640, 51480, 120120, 60060, 90090, 45045] : List ℕ)[q]?.getD 0
    let K (q : ℕ) : ℕ := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[q]?.getD 0
    let R (q : ℕ) : ℕ := ([1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ)[q]?.getD 0
    change P 0 = 1 ∧ P 31 = 512 ∧ StrictMonoOn P (Set.Icc 0 31) ∧
      (∀ q < 31,
        1 ≤ p q ∧ p q ≤ 15 ∧ 1 ≤ D q ∧ D q = (2 : ℕ) ^ E q ∧
        (p q = 8 → D q ≤ 2) ∧ P q = p q * D q ∧
        P (q + 1) = (p q + 1) * D q ∧ p q * P (q + 1) * J q = 23063040) ∧
      (∀ t < 24, K t < 31 ∧ R t ≤ 31 ∧ P (R t) = 2 * P (K t))
    let blockResidual (q : ℕ) : ℕ :=
      (1 - p q) + (p q - 15) + (1 - D q) +
      (D q - 2 ^ E q) + (2 ^ E q - D q) +
      (if p q = 8 then D q - 2 else 0) +
      (P q - p q * D q) + (p q * D q - P q) +
      (P (q + 1) - (p q + 1) * D q) + ((p q + 1) * D q - P (q + 1))
    let scale (q : ℕ) : ℕ := p q * P (q + 1) * J q
    let cutResidual (t : ℕ) : ℕ :=
      (K t - 30) + (R t - 31) + (P (R t) - 2 * P (K t)) + (2 * P (K t) - P (R t))
    have blockFirst : (List.range 16).map blockResidual = List.replicate 16 0 := by rfl
    have blockLast : (List.range 15).map (fun q => blockResidual (q + 16)) = List.replicate 15 0 := by rfl
    have cutZeros : (List.range 24).map cutResidual = List.replicate 24 0 := by rfl
    let scaleInput (q : ℕ) : ℕ × ℕ × ℕ := (p q, P (q + 1), J q)
    let scaleProduct (row : ℕ × ℕ × ℕ) : ℕ := row.1 * row.2.1 * row.2.2
    let scaleRows : List (ℕ × ℕ × ℕ) :=
      [(1, 2, 11531520), (2, 3, 3843840), (3, 4, 1921920), (4, 5, 1153152),
       (5, 6, 768768), (6, 7, 549120), (7, 8, 411840), (8, 9, 320320),
       (9, 10, 256256), (10, 11, 209664), (11, 12, 174720), (12, 13, 147840),
       (13, 14, 126720), (14, 15, 109824), (15, 16, 96096), (8, 18, 160160),
       (9, 20, 128128), (10, 22, 104832), (11, 24, 87360), (12, 26, 73920),
       (13, 28, 63360), (14, 30, 54912), (15, 32, 48048), (4, 40, 144144),
       (5, 48, 96096), (6, 56, 68640), (7, 64, 51480), (2, 96, 120120),
       (3, 128, 60060), (1, 256, 90090), (1, 512, 45045)]
    have scaleLookups : (List.range 31).map scaleInput = scaleRows := by rfl
    have scaleProducts : scaleRows.map scaleProduct = List.replicate 31 23063040 := by rfl
    have scaleValues : (List.range 31).map scale = List.replicate 31 23063040 := by
      change (List.range 31).map (scaleProduct ∘ scaleInput) = _
      rw [← List.map_map, scaleLookups]
      exact scaleProducts
    have map_value (N v : ℕ) (f : ℕ → ℕ) (h : (List.range N).map f = List.replicate N v)
        (j : ℕ) (hj : j < N) : f j = v := by
      have hm : f j ∈ (List.range N).map f := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      rw [h] at hm
      exact (List.mem_replicate.mp hm).2
    have hBlock : ∀ q < 31,
      1 ≤ p q ∧ p q ≤ 15 ∧ 1 ≤ D q ∧ D q = (2 : ℕ) ^ E q ∧
      (p q = 8 → D q ≤ 2) ∧ P q = p q * D q ∧
      P (q + 1) = (p q + 1) * D q ∧ p q * P (q + 1) * J q = 23063040 := by
      intro q hq
      have hz : blockResidual q = 0 := by
        by_cases hFirst : q < 16
        · exact map_value 16 0 blockResidual blockFirst q hFirst
        · have hIndex : q - 16 < 15 := by omega
          have hLast := map_value 15 0 (fun i => blockResidual (i + 16)) blockLast (q - 16) hIndex
          change blockResidual (q - 16 + 16) = 0 at hLast
          rwa [Nat.sub_add_cancel (by omega : 16 ≤ q)] at hLast
      dsimp only [blockResidual] at hz
      have hEight : p q = 8 → D q ≤ 2 := by
        intro hq8
        rw [ite_eq_left hq8] at hz
        omega
      refine ⟨?_, ?_, ?_, ?_, hEight, ?_, ?_, map_value 31 23063040 scale scaleValues q hq⟩ <;> omega
    have hCut : ∀ t < 24, K t < 31 ∧ R t ≤ 31 ∧ P (R t) = 2 * P (K t) := by
      intro t ht
      have hz := map_value 24 0 cutResidual cutZeros t ht
      dsimp only [cutResidual] at hz
      exact ⟨by omega, by omega, by omega⟩
    have adjacent (q : ℕ) (hq : q < 31) : P q < P (q + 1) := by
      obtain ⟨_, _, hd, _, _, hStart, hEnd, _⟩ := hBlock q hq
      rw [hStart, hEnd, Nat.add_mul, one_mul]
      omega
    have ordered (j : ℕ) : j ≤ 31 → ∀ i < j, P i < P j := by
      induction j with
      | zero =>
        intro _ i hi
        omega
      | succ j ih =>
        intro hj i hi
        have hj' : j < 31 := by omega
        have hStep := adjacent j hj'
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hij | rfl
        · exact (ih hj'.le i hij).trans hStep
        · exact hStep
    have hOrder : StrictMonoOn P (Set.Icc 0 31) := by
      intro i _ j hj hij
      exact ordered j hj.2 i hij
    exact ⟨rfl, rfl, hOrder, hBlock, hCut⟩
theorem long_analytical_table_b_first_trial_signed_endpoint_bounds (Y : ℕ → ℝ) (hY : ∀ i : ℕ, i + 1 < 31 → Y i ≤ Y (i + 1))
        (hBox : ∀ i < 31,
          ((if i < 5 then (0 : ℤ) else 2940) : ℝ) / 60000 ≤ Y i ∧ Y i ≤ 20000 / 60000) :
        (fun (W kappa : ℤ) (Vs Ts Qs Ms Bs : List ℤ) (Js : List ℕ) =>
          (fun (V T Q m b : ℕ → ℤ) (j : ℕ → ℕ) =>
            (fun (Cfix : ℤ → ℤ) (d : ℤ → ℕ → ℤ) =>
              (fun endpoint : ℤ → ℤ → Prop => endpoint 24 7392 ∧ endpoint 32 10976)
                (fun H C => (Cfix H : ℝ) / 3538649694055956480000000000000 +
                  (∑ i ∈ Finset.range 31, ((d C i : ℝ) / 58977494900932608000000000) * Y i) ≤ 0))
              (fun H => W * (23998004110080000000000000 * (1 + 21) * H -
                    1769324847027978240000000000 * 20) +
                  3686093431308288000000 * kappa * H +
                  24972948000 * ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum)
              (fun C i => 10000000 * (3696 * V i + C * T i) * (j i : ℤ) ^ 2 +
                  25572298752000 * (j i : ℤ) * Q i * m i -
                  (if i = 31 - 1 then 5897749490093260800 * kappa else 0)))
            (fun i => (Vs[i]?).getD 0)
            (fun i => (Ts[i]?).getD 0)
            (fun i => (Qs[i]?).getD 0)
            (fun i => (Ms[i]?).getD 0)
            (fun i => (Bs[i]?).getD 0)
            (fun i => (Js[i]?).getD 0))
          1153163531520 969349264595712000
          [-5632086620160, 8463213158400, -24587460817920, 136015892812800, -33302799129600,
           849642393600, -257175774535680, 744752794705920, 308232686361600, 453606407654400,
           -216760241617920, 981697439923200, -97887060311040, 140394549335040, -1543116087152640,
           1642456165109760, 807653592345600, 1140887305958400, -153111094456320, 2294787793858560,
           458565791523840, 1035796689607680, -1425676688916480, 1845061650432000, 1383796237824000,
           2601536927109120, 1402246854328320, 2435481378570240, 3542518368829440, 3837728232898560,
           9446715650211840]
          [2136421647360, -2651188700160, 5971851325440, -42658321305600, -40384882137600,
           -105951628823040, -111172782809088, -348434268069888, -330293521958400, -192581265676800,
           -139917559541760, -187692923658240, -156701963658240, -222203800304640, -374553477365760,
           -528659842056192, -538377751296000, -695449590528000, -787979237455872, -1116232261208064,
           -882158703089664, -1105322852874240, -15176956354560, -68986165248000, -94855977216000,
           -149355047761920, -215236835573760, 0, 0, 0,
           0]
          [-84952707840, -149298589440, -149298589440, -211891680000, -569403394560,
           -710491541760, -710491541760, -710491541760, -710491541760, -710491541760,
           -710491541760, -710491541760, -833071599360, -833071599360, -1110047178240,
           -1110047178240, -1110047178240, -1110047178240, -1110047178240, -1110047178240,
           -1110047178240, -1110047178240, -1110047178240, -1153163531520, -1153163531520,
           -1153163531520, -1153163531520, -1153163531520, -1153163531520, -1153163531520,
           -1153163531520]
          [0, 0, 0, 0, 0,
           -64300, -64300, -64300, -64300, -64300,
           -64300, -64300, -64300, -64300, -64300,
           -64300, -64300, -64300, -64300, -64300,
           -64300, -64300, -64300, 0, 0,
           0, 0, 0, 0, 0,
           0]
          [0, 0, 0, 0, 0,
           987648000000, 987648000000, 987648000000, 987648000000, 987648000000,
           987648000000, 987648000000, 987648000000, 987648000000, 987648000000,
           987648000000, 987648000000, 987648000000, 987648000000, 987648000000,
           987648000000, 987648000000, 987648000000, 0, 0,
           0, 0, 0, 0, 0,
           0]
          [11531520, 3843840, 1921920, 1153152, 768768,
           549120, 411840, 320320, 256256, 209664,
           174720, 147840, 126720, 109824, 96096,
           160160, 128128, 104832, 87360, 73920,
           63360, 54912, 48048, 144144, 96096,
           68640, 51480, 120120, 60060, 90090,
           45045] := by
    let W : ℤ := 1153163531520
    let kappa : ℤ := 969349264595712000
    let Vs : List ℤ := [-5632086620160, 8463213158400, -24587460817920, 136015892812800,
      -33302799129600, 849642393600, -257175774535680, 744752794705920,
      308232686361600, 453606407654400, -216760241617920, 981697439923200,
      -97887060311040, 140394549335040, -1543116087152640, 1642456165109760,
      807653592345600, 1140887305958400, -153111094456320, 2294787793858560,
      458565791523840, 1035796689607680, -1425676688916480, 1845061650432000,
      1383796237824000, 2601536927109120, 1402246854328320, 2435481378570240,
      3542518368829440, 3837728232898560, 9446715650211840]
    let Ts : List ℤ := [2136421647360, -2651188700160, 5971851325440, -42658321305600,
      -40384882137600, -105951628823040, -111172782809088, -348434268069888,
      -330293521958400, -192581265676800, -139917559541760, -187692923658240,
      -156701963658240, -222203800304640, -374553477365760, -528659842056192,
      -538377751296000, -695449590528000, -787979237455872, -1116232261208064,
      -882158703089664, -1105322852874240, -15176956354560, -68986165248000,
      -94855977216000, -149355047761920, -215236835573760, 0,
      0, 0, 0]
    let Qs : List ℤ := [-84952707840, -149298589440, -149298589440, -211891680000,
      -569403394560, -710491541760, -710491541760, -710491541760,
      -710491541760, -710491541760, -710491541760, -710491541760,
      -833071599360, -833071599360, -1110047178240, -1110047178240,
      -1110047178240, -1110047178240, -1110047178240, -1110047178240,
      -1110047178240, -1110047178240, -1110047178240, -1153163531520,
      -1153163531520, -1153163531520, -1153163531520, -1153163531520,
      -1153163531520, -1153163531520, -1153163531520]
    let Ms : List ℤ := [0, 0, 0, 0, 0, -64300,
      -64300, -64300, -64300, -64300, -64300, -64300,
      -64300, -64300, -64300, -64300, -64300, -64300,
      -64300, -64300, -64300, -64300, -64300, 0,
      0, 0, 0, 0, 0, 0,
      0]
    let Bs : List ℤ := [0, 0, 0, 0, 0, 987648000000,
      987648000000, 987648000000, 987648000000, 987648000000, 987648000000, 987648000000,
      987648000000, 987648000000, 987648000000, 987648000000, 987648000000, 987648000000,
      987648000000, 987648000000, 987648000000, 987648000000, 987648000000, 0,
      0, 0, 0, 0, 0, 0,
      0]
    let Js : List ℕ := [11531520, 3843840, 1921920, 1153152, 768768, 549120,
      411840, 320320, 256256, 209664, 174720, 147840,
      126720, 109824, 96096, 160160, 128128, 104832,
      87360, 73920, 63360, 54912, 48048, 144144,
      96096, 68640, 51480, 120120, 60060, 90090,
      45045]
    let V (i : ℕ) := (Vs[i]?).getD 0
    let T (i : ℕ) := (Ts[i]?).getD 0
    let Q (i : ℕ) := (Qs[i]?).getD 0
    let m (i : ℕ) := (Ms[i]?).getD 0
    let b (i : ℕ) := (Bs[i]?).getD 0
    let j (i : ℕ) := (Js[i]?).getD 0
    let Cfix (H : ℤ) : ℤ :=
      W * (23998004110080000000000000 * (1 + 21) * H -
        1769324847027978240000000000 * 20) +
      3686093431308288000000 * kappa * H +
      24972948000 * ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum
    let d (C : ℤ) (i : ℕ) : ℤ :=
      10000000 * (3696 * V i + C * T i) * (j i : ℤ) ^ 2 +
      25572298752000 * (j i : ℤ) * Q i * m i -
      (if i = 31 - 1 then 5897749490093260800 * kappa else 0)
    let l (i : ℕ) : ℤ := if i < 5 then 0 else 2940
    let r (_ : ℕ) : ℤ := 20000
    let sumPrefix (p : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range p).map f).sum
    let block (D : ℕ → ℤ) (P : ℕ → ℕ) (q : ℕ) :=
      sumPrefix (P (q + 1)) D - sumPrefix (P q) D
    let support (D : ℕ → ℤ) (P : ℕ → ℕ) (q : ℕ) :=
      max 0 (block D P q) * r (P q) + min 0 (block D P q) * l (P (q + 1) - 1)
    let discrepancy (D : ℕ → ℤ) (P : ℕ → ℕ) (q : ℕ) :=
      max 0 ((P q : ℤ) + 1 - (P (q + 1) : ℤ)) +
        sumPrefix (P (q + 1) - P q - 1) (fun u =>
          max 0 (max 0 (block D P q) - (sumPrefix (P q + 1 + u) D - sumPrefix (P q) D)))
    have hCastBox : ∀ i < 31, (l i : ℝ) / ((60000 : ℕ) : ℝ) ≤ Y i ∧
        Y i ≤ (r i : ℝ) / ((60000 : ℕ) : ℝ) := by
      intro i hi
      by_cases h : i < 5 <;> simpa [l, r, h] using hBox i hi
    have hScale : (58977494900932608000000000 : ℝ) * 60000 = 3538649694055956480000000000000 := by
      norm_num
    have grouped (H C fixed : ℤ) (g : ℕ) (P : ℕ → ℕ) (row : List ℤ)
        (hCoefficients : (List.range 31).map (d C) = row)
        (hFixed : Cfix H = fixed) (hFirst : P 0 = 0) (hLast : P g = 31)
        (hZero : sumPrefix g (discrepancy (fun i => (row[i]?).getD 0) P) +
          max 0 (fixed + sumPrefix g (support (fun i => (row[i]?).getD 0) P)) = 0) :
        (Cfix H : ℝ) / 3538649694055956480000000000000 +
          (∑ i ∈ Finset.range 31, ((d C i : ℝ) / 58977494900932608000000000) * Y i) ≤ 0 := by
      let D (i : ℕ) : ℤ := (row[i]?).getD 0
      have hSum : (∑ i ∈ Finset.range 31, ((d C i : ℝ) / 58977494900932608000000000) * Y i) =
          ∑ i ∈ Finset.range 31, ((D i : ℝ) / 58977494900932608000000000) * Y i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hAt : d C i = D i := by
          simpa [D, List.getElem?_map, List.getElem?_range, hi'] using
            congrArg (fun values : List ℤ => (values[i]?).getD 0) hCoefficients
        rw [hAt]
      have hBound := long_executable_grouped_integer_support_with_shift
        31 g 58977494900932608000000000 60000 (by norm_num) (by norm_num)
        D l r fixed Y P hFirst hLast hY hCastBox hZero
      change (fixed : ℝ) / (((58977494900932608000000000 : ℕ) : ℝ) * ((60000 : ℕ) : ℝ)) +
          (∑ i ∈ Finset.range 31, ((D i : ℝ) / ((58977494900932608000000000 : ℕ) : ℝ)) * Y i) ≤ 0 at hBound
      rw [hFixed, hSum]
      simpa only [Nat.cast_ofNat, hScale] using hBound
    change (Cfix 24 : ℝ) / 3538649694055956480000000000000 +
        (∑ i ∈ Finset.range 31, ((d 7392 i : ℝ) / 58977494900932608000000000) * Y i) ≤ 0 ∧
      (Cfix 32 : ℝ) / 3538649694055956480000000000000 +
        (∑ i ∈ Finset.range 31, ((d 10976 i : ℝ) / 58977494900932608000000000) * Y i) ≤ 0
    constructor
    · let row : List ℤ := [-6680397191272023454604328960000000000, 1726094211156006060246958080000000000, -1726150886169506060445941760000000000,
        2491762308538308748476678144000000000, -2491745935756630970641416192000000000, -1710603807518456212209983815680000000,
        -2524918845999213186316511477760000000, 555807551842704763146228203520000000, -555810515945910813156635049984000000,
        356144582074678940216384815104000000, -356180563151582973676046254080000000, 662507678996204916767446794240000000,
        -70518664365131103885726842880000000, 14914183846259635024878895104000000, -606947912301894546781535993856000000,
        847081853389048567849801482240000000, 70584090531673304038209748992000000, 89794432760226847029825896448000000,
        -328265232056030208222780456960000000, 147508957915872722697458810880000000, -78093802475669153586830376960000000,
        -30704739608818777644368658432000000, -36538035800728964394676912128000000, 1310935568515129602641756160000000000,
        407546873466640319769477120000000000, 401003158415862519016980480000000000, 95186191200156584194867200000000000,
        1298815380732264976754933760000000000, 472296502084459991547248640000000000, 1151222723830871229396418560000000000,
        -5008534377864947804761614817689600000]
      let P (i : ℕ) := (([0, 1, 3, 6, 7, 9, 11, 15, 19, 23, 31] : List ℕ)[i]?).getD 0
      let D (i : ℕ) : ℤ := (row[i]?).getD 0
      have hFixed : Cfix 24 = -3934064976838522757535315787776000000000 := by rfl
      have hCoefficients : (List.range 31).map (d 7392) = row := by
        change [d 7392 0, d 7392 1, d 7392 2, d 7392 3, d 7392 4]
          ++ [d 7392 5, d 7392 6, d 7392 7, d 7392 8, d 7392 9]
          ++ [d 7392 10, d 7392 11, d 7392 12, d 7392 13, d 7392 14]
          ++ [d 7392 15, d 7392 16, d 7392 17, d 7392 18, d 7392 19]
          ++ [d 7392 20, d 7392 21, d 7392 22, d 7392 23, d 7392 24]
          ++ [d 7392 25, d 7392 26, d 7392 27, d 7392 28, d 7392 29]
          ++ [d 7392 30] = row
        have h0 : [d 7392 0, d 7392 1, d 7392 2, d 7392 3, d 7392 4] =
            [-6680397191272023454604328960000000000, 1726094211156006060246958080000000000, -1726150886169506060445941760000000000,
             2491762308538308748476678144000000000, -2491745935756630970641416192000000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h5 : [d 7392 5, d 7392 6, d 7392 7, d 7392 8, d 7392 9] =
            [-1710603807518456212209983815680000000, -2524918845999213186316511477760000000, 555807551842704763146228203520000000,
             -555810515945910813156635049984000000, 356144582074678940216384815104000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h10 : [d 7392 10, d 7392 11, d 7392 12, d 7392 13, d 7392 14] =
            [-356180563151582973676046254080000000, 662507678996204916767446794240000000, -70518664365131103885726842880000000,
             14914183846259635024878895104000000, -606947912301894546781535993856000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h15 : [d 7392 15, d 7392 16, d 7392 17, d 7392 18, d 7392 19] =
            [847081853389048567849801482240000000, 70584090531673304038209748992000000, 89794432760226847029825896448000000,
             -328265232056030208222780456960000000, 147508957915872722697458810880000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h20 : [d 7392 20, d 7392 21, d 7392 22, d 7392 23, d 7392 24] =
            [-78093802475669153586830376960000000, -30704739608818777644368658432000000, -36538035800728964394676912128000000,
             1310935568515129602641756160000000000, 407546873466640319769477120000000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h25 : [d 7392 25, d 7392 26, d 7392 27, d 7392 28, d 7392 29] =
            [401003158415862519016980480000000000, 95186191200156584194867200000000000, 1298815380732264976754933760000000000,
             472296502084459991547248640000000000, 1151222723830871229396418560000000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h30 : [d 7392 30] =
            [-5008534377864947804761614817689600000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        rw [h0, h5, h10, h15, h20, h25, h30] <;> rfl
      apply grouped 24 7392 (-3934064976838522757535315787776000000000) 10 P row hCoefficients hFixed rfl rfl
      change ((List.range 10).map (discrepancy D P)).sum +
        max 0 ((-3934064976838522757535315787776000000000) + ((List.range 10).map (support D P)).sum) = 0
      have hDiscrepancy : (List.range 10).map (discrepancy D P) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl
      have hSupport : (List.range 10).map (support D P) =
          [0, 0, -5029127058126128597061682279219200000000,
           -7423261407237686767770543744614400000000, -8714463425787030596128604160000000, -105784366097858371404630589440000000,
           -131458644209630692315213332480000000, 13583902892498370213901133414400000000000, 43447600613116541431657267200000000000,
           2569440407608748371201342046208000000000] := by rfl
      rw [hDiscrepancy, hSupport] <;> rfl
    · let row : List ℤ := [3501485379509103202664448000000000000, 322184284825172848347709440000000000, -935567651387765911002808320000000000,
        458727215784071307542396928000000000, -3347162027463052829191569408000000000, -2855616134627431853273571655680000000,
        -3200727156785182658619255029760000000, -725510584358941635996266004480000000, -1333159691937435278275441065984000000,
        52734665000636168637046063104000000, -509263034410083218964432814080000000, 515479760787225140502189834240000000,
        -160703344277355401667548282880000000, -81139493970894239049235562496000000, -730911020054227248263259488256000000,
        361063753576152608387880714240000000, -246185293000791130811828011008000000, -184124089181309442536402583552000000,
        -543795379532143293138689064960000000, -71089194859929578870270853120000000, -205018185573118666385349672960000000,
        -150156257819084286018906488832000000, -37793786173923042877639753728000000, 1259563962339008210156912640000000000,
        376153114136788357695406080000000000, 375783310939376619985305600000000000, 74742388742312356573347840000000000,
        1298815380732264976754933760000000000, 472296502084459991547248640000000000, 1151222723830871229396418560000000000,
        -5008534377864947804761614817689600000]
      let P (i : ℕ) := (([0, 5, 6, 7, 8, 9, 11, 15, 18, 19, 20, 21, 22, 23, 31] : List ℕ)[i]?).getD 0
      let D (i : ℕ) : ℤ := (row[i]?).getD 0
      have hFixed : Cfix 32 = 29521388355865659865708124700672000000000 := by rfl
      have hCoefficients : (List.range 31).map (d 10976) = row := by
        change [d 10976 0, d 10976 1, d 10976 2, d 10976 3, d 10976 4]
          ++ [d 10976 5, d 10976 6, d 10976 7, d 10976 8, d 10976 9]
          ++ [d 10976 10, d 10976 11, d 10976 12, d 10976 13, d 10976 14]
          ++ [d 10976 15, d 10976 16, d 10976 17, d 10976 18, d 10976 19]
          ++ [d 10976 20, d 10976 21, d 10976 22, d 10976 23, d 10976 24]
          ++ [d 10976 25, d 10976 26, d 10976 27, d 10976 28, d 10976 29]
          ++ [d 10976 30] = row
        have h0 : [d 10976 0, d 10976 1, d 10976 2, d 10976 3, d 10976 4] =
            [3501485379509103202664448000000000000, 322184284825172848347709440000000000, -935567651387765911002808320000000000,
             458727215784071307542396928000000000, -3347162027463052829191569408000000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h5 : [d 10976 5, d 10976 6, d 10976 7, d 10976 8, d 10976 9] =
            [-2855616134627431853273571655680000000, -3200727156785182658619255029760000000, -725510584358941635996266004480000000,
             -1333159691937435278275441065984000000, 52734665000636168637046063104000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h10 : [d 10976 10, d 10976 11, d 10976 12, d 10976 13, d 10976 14] =
            [-509263034410083218964432814080000000, 515479760787225140502189834240000000, -160703344277355401667548282880000000,
             -81139493970894239049235562496000000, -730911020054227248263259488256000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h15 : [d 10976 15, d 10976 16, d 10976 17, d 10976 18, d 10976 19] =
            [361063753576152608387880714240000000, -246185293000791130811828011008000000, -184124089181309442536402583552000000,
             -543795379532143293138689064960000000, -71089194859929578870270853120000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h20 : [d 10976 20, d 10976 21, d 10976 22, d 10976 23, d 10976 24] =
            [-205018185573118666385349672960000000, -150156257819084286018906488832000000, -37793786173923042877639753728000000,
             1259563962339008210156912640000000000, 376153114136788357695406080000000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h25 : [d 10976 25, d 10976 26, d 10976 27, d 10976 28, d 10976 29] =
            [375783310939376619985305600000000000, 74742388742312356573347840000000000, 1298815380732264976754933760000000000,
             472296502084459991547248640000000000, 1151222723830871229396418560000000000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        have h30 : [d 10976 30] =
            [-5008534377864947804761614817689600000] := by
          norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
        rw [h0, h5, h10, h15, h20, h25, h30] <;> rfl
      apply grouped 32 10976 (29521388355865659865708124700672000000000) 14 P row hCoefficients hFixed rfl rfl
      change ((List.range 14).map (discrepancy D P)).sum +
        max 0 ((29521388355865659865708124700672000000000) + ((List.range 14).map (support D P)).sum) = 0
      have hDiscrepancy : (List.range 14).map (discrepancy D P) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by rfl
      have hSupport : (List.range 14).map (support D P) =
          [0, -8395511435804649648624300667699200000000, -9410137840948437016340609787494400000000,
           -2133001118015288409829022053171200000000, -3919489494296059718129796733992960000000, -1342193406063774327962517047869440000000,
           -1344385846694840140524889288212480000000, -203582148101487016983428648140800000000, -1598758415824501281827745850982400000000,
           -209002232888192961878596308172800000000, -602753465584968879172928038502400000000, -441459397988107800895585077166080000000,
           -111113731351333746060260875960320000000, 860098802678746959166046208000000000] := by rfl
      rw [hDiscrepancy, hSupport] <;> rfl
theorem long_table_g_ordered_trial_boxes_imply_strict_cut_contradiction (Y A : ℕ → ℝ) (hBox : ∀ i < 31, 0 ≤ Y i ∧ Y i ≤ 7 / 24)
      (hMono : ∀ i : ℕ, i + 1 < 31 → Y i ≤ Y (i + 1))
      (hCut : ∀ k < 24, (11 : ℝ) / 400 < A k) :
      (fun t v : ℕ → ℤ =>
        (fun (shift : ℤ → ℤ → ℕ → ℤ × ℤ → ℤ × ℤ) (Holds : (ℕ → ℤ × ℤ) → Prop) =>
          (fun before : ℕ → ℕ → ℤ × ℤ =>
            (∀ j < 18, ∀ S : ℝ, (11 : ℝ) / 400 < S → (∀ k < 24, S ≤ A k) →
              Holds (fun i => shift (t j) (v j) i (before j i)) → S ≤ (11 : ℝ) / 400) → False)
            (fun j i => (List.range j).foldl (fun box k => shift (-t k) (v k) i box) (0, 17500)))
          (fun s w i box =>
            (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
             if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2))
          (fun F => ∀ i < 31, ((F i).1 : ℝ) / 60000 ≤ Y i ∧ Y i ≤ ((F i).2 : ℝ) / 60000))
        (fun j => ([2, 5, -9, 3, 7, -6, 1, 4, -9, 2, 5, 9, -10, -6, 3, 12, 4, 0] : List ℤ)[j]?.getD 0)
        (fun j => ([2994, 9150, 1824, 3108, 11220, 690, 498, 6120, 3084, 1524, 4884, 9642, 4920, 2604, 1176, 8586, 2112, 0] : List ℤ)[j]?.getD 0) := by
    let t (j : ℕ) : ℤ := ([2, 5, -9, 3, 7, -6, 1, 4, -9, 2, 5, 9, -10, -6, 3, 12, 4, 0] : List ℤ)[j]?.getD 0
    let v (j : ℕ) : ℤ := ([2994, 9150, 1824, 3108, 11220, 690, 498, 6120, 3084, 1524, 4884, 9642, 4920, 2604, 1176, 8586, 2112, 0] : List ℤ)[j]?.getD 0
    let shift (s w : ℤ) (i : ℕ) (box : ℤ × ℤ) : ℤ × ℤ :=
      (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
       if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2)
    let Holds (F : ℕ → ℤ × ℤ) : Prop :=
      ∀ i < 31, ((F i).1 : ℝ) / 60000 ≤ Y i ∧ Y i ≤ ((F i).2 : ℝ) / 60000
    let before (j i : ℕ) : ℤ × ℤ :=
      (List.range j).foldl (fun box k => shift (-t k) (v k) i box) (0, 17500)
    let trial (j i : ℕ) : ℤ × ℤ := shift (t j) (v j) i (before j i)
    change (∀ j < 18, ∀ S : ℝ, (11 : ℝ) / 400 < S → (∀ k < 24, S ≤ A k) →
      Holds (trial j) → S ≤ (11 : ℝ) / 400) → False
    intro hTrials
    have minimum (n : ℕ) : ∃ k < n + 1, ∀ j < n + 1, A k ≤ A j := by
      induction n with
      | zero =>
        refine ⟨0, by omega, ?_⟩
        intro j hj
        have hj0 : j = 0 := by omega
        subst j
        exact le_rfl
      | succ n ih =>
        obtain ⟨k, hk, hMin⟩ := ih
        rcases le_total (A k) (A (n + 1)) with hLast | hLast
        · refine ⟨k, by omega, ?_⟩
          intro j hj
          by_cases hj' : j < n + 1
          · exact hMin j hj'
          · have hjEq : j = n + 1 := by omega
            rwa [hjEq]
        · refine ⟨n + 1, by omega, ?_⟩
          intro j hj
          by_cases hj' : j < n + 1
          · exact hLast.trans (hMin j hj')
          · have hjEq : j = n + 1 := by omega
            rw [hjEq]
    obtain ⟨k, hk, hLower⟩ := minimum 23
    let S : ℝ := A k
    have hAbove : (11 : ℝ) / 400 < S := hCut k hk
    have hBounds : ∀ j < 24, S ≤ A j := hLower
    have hInitial : Holds (fun _ => (0, 17500)) := by
      intro i hi
      change (0 : ℝ) / 60000 ≤ Y i ∧ Y i ≤ (17500 : ℝ) / 60000
      refine ⟨?_, ?_⟩
      · simpa only [zero_div] using (hBox i hi).1
      · have hRat : (17500 : ℝ) / 60000 = 7 / 24 := by norm_num
        simpa only [hRat] using (hBox i hi).2
    have hFinalTrial : trial 17 = before 17 := by
      funext i
      change shift (t 17) (v 17) i (before 17 i) = before 17 i
      have ht : t 17 = 0 := by rfl
      rw [ht]
      have shiftZero (w : ℤ) (box : ℤ × ℤ) : shift 0 w i box = box := by
        rcases box with ⟨lo, hi⟩
        simp [shift]
      exact shiftZero (v 17) (before 17 i)
    have propagate : Holds (fun _ => (0, 17500)) →
        (∀ j < 17, Holds (trial j) → S ≤ (11 : ℝ) / 400) →
        (Holds (before 17) → S ≤ (11 : ℝ) / 400) → S ≤ (11 : ℝ) / 400 :=
      long_signed_threshold_chain_propagation 31 17 60000 (by norm_num) S (11 / 400)
        Y hMono (fun _ => 0) (fun _ => 17500) t v
    apply (not_le_of_gt hAbove)
    refine propagate hInitial ?_ ?_
    · intro j hj hTrial
      exact hTrials j (by omega) S hAbove hBounds hTrial
    · intro hFinal
      apply hTrials 17 (by omega) S hAbove hBounds
      rwa [hFinalTrial]
theorem long_analytic_table_a_twenty_block_aligned_grid :
        (fun (P p k j : ℕ → ℕ) (cuts : List (ℕ × ℕ)) =>
          P 0 = 1 ∧ P 20 = 512 ∧ StrictMonoOn P (Set.Icc 0 20) ∧
            (∀ q < 20, 1 ≤ p q ∧ p q ≤ 15 ∧ (p q = 8 → 2 ^ k q ≤ 2) ∧
              P q = p q * 2 ^ k q ∧ P (q + 1) = (p q + 1) * 2 ^ k q ∧
              p q * P (q + 1) * j q = 23063040) ∧
            (∀ s t : ℕ, (s, t) ∈ cuts → s < 20 ∧ t ≤ 20 ∧ P t = 2 * P s))
        (fun q => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[q]?).getD 0)
        (fun q => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 6, 7, 8, 9, 5, 3, 1, 1, 1, 1] : List ℕ)[q]?).getD 0)
        (fun q => (([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 3, 5, 6, 7, 8] : List ℕ)[q]?).getD 0)
        (fun q => (([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 384384, 274560, 205920, 160160, 128128, 192192, 240240, 360360, 180180, 90090, 45045] : List ℕ)[q]?).getD 0)
        [(0, 1), (1, 3), (2, 5), (3, 7), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13), (9, 14), (10, 15), (12, 16), (16, 17), (17, 18), (18, 19), (19, 20)] := by
      let P (q : ℕ) := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[q]?).getD 0
      let p (q : ℕ) := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 6, 7, 8, 9, 5, 3, 1, 1, 1, 1] : List ℕ)[q]?).getD 0
      let k (q : ℕ) := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 3, 5, 6, 7, 8] : List ℕ)[q]?).getD 0
      let j (q : ℕ) := (([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 384384, 274560, 205920, 160160, 128128, 192192, 240240, 360360, 180180, 90090, 45045] : List ℕ)[q]?).getD 0
      let cuts : List (ℕ × ℕ) :=
        [(0, 1), (1, 3), (2, 5), (3, 7), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13), (9, 14), (10, 15), (12, 16), (16, 17), (17, 18), (18, 19), (19, 20)]
      change P 0 = 1 ∧ P 20 = 512 ∧ StrictMonoOn P (Set.Icc 0 20) ∧
        (∀ q < 20, 1 ≤ p q ∧ p q ≤ 15 ∧ (p q = 8 → 2 ^ k q ≤ 2) ∧
          P q = p q * 2 ^ k q ∧ P (q + 1) = (p q + 1) * 2 ^ k q ∧
          p q * P (q + 1) * j q = 23063040) ∧
        (∀ s t : ℕ, (s, t) ∈ cuts → s < 20 ∧ t ≤ 20 ∧ P t = 2 * P s)
      let Row := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
      let left (q : ℕ) : Row :=
        (1 - p q, p q - 15, if p q = 8 then 2 ^ k q - 2 else 0,
          P q, P (q + 1), p q * P (q + 1) * j q)
      let right (q : ℕ) : Row :=
        (0, 0, 0, p q * 2 ^ k q, (p q + 1) * 2 ^ k q, 23063040)
      have hRows1 : ([0, 1, 2, 3, 4] : List ℕ).map left = [0, 1, 2, 3, 4].map right := by
        norm_num [left, right, P, p, k, j, pow_two]
      have hRows2 : ([5, 6, 7, 8, 9] : List ℕ).map left = [5, 6, 7, 8, 9].map right := by
        norm_num [left, right, P, p, k, j, pow_two]
      have hRows3 : ([10, 11, 12, 13, 14] : List ℕ).map left = [10, 11, 12, 13, 14].map right := by
        norm_num [left, right, P, p, k, j, pow_two]
      have hRows4 : ([15, 16, 17, 18, 19] : List ℕ).map left = [15, 16, 17, 18, 19].map right := by
        norm_num [left, right, P, p, k, j, pow_two]
      have hRows : (List.range 20).map left = (List.range 20).map right := by
        have hRange : List.range 20 = [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] := by rfl
        simp only [hRange, List.map_append, hRows1, hRows2, hRows3, hRows4]
      have hGrid (q : ℕ) (hq : q < 20) :
          1 ≤ p q ∧ p q ≤ 15 ∧ (p q = 8 → 2 ^ k q ≤ 2) ∧
            P q = p q * 2 ^ k q ∧ P (q + 1) = (p q + 1) * 2 ^ k q ∧
            p q * P (q + 1) * j q = 23063040 := by
        have hRow : left q = right q := by
          simpa [List.getElem?_map, List.getElem?_range, hq] using
            congrArg (fun values : List Row => (values[q]?).getD (0, 0, 0, 0, 0, 0)) hRows
        refine ⟨Nat.sub_eq_zero_iff_le.mp (congrArg (fun row : Row => row.1) hRow),
          Nat.sub_eq_zero_iff_le.mp (congrArg (fun row : Row => row.2.1) hRow), ?_,
          congrArg (fun row : Row => row.2.2.2.1) hRow,
          congrArg (fun row : Row => row.2.2.2.2.1) hRow,
          congrArg (fun row : Row => row.2.2.2.2.2) hRow⟩
        intro hp
        have hPow : (if p q = 8 then 2 ^ k q - 2 else 0) = 0 :=
          congrArg (fun row : Row => row.2.2.1) hRow
        exact Nat.sub_eq_zero_iff_le.mp (by simpa [hp] using hPow)
      have hStep (q : ℕ) (hq : q < 20) : P q < P (q + 1) := by
        obtain ⟨_, _, _, hLeft, hRight, _⟩ := hGrid q hq
        rw [hLeft, hRight]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.pow_pos (Nat.succ_pos 1))
      have hMono (b : ℕ) (hb : b ≤ 20) : ∀ a < b, P a < P b := by
        induction b with
        | zero =>
          intro a ha
          exact (Nat.not_lt_zero a ha).elim
        | succ b ih =>
          intro a ha
          have hb' : b < 20 := Nat.lt_of_succ_le hb
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hab | hab
          · exact (ih hb'.le a hab).trans (hStep b hb')
          · simpa only [hab] using hStep b hb'
      let discrepancy (cut : ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
        (cut.1 + 1 - 20, cut.2 - 20, P cut.2 - 2 * P cut.1, 2 * P cut.1 - P cut.2)
      have hCuts : cuts.map discrepancy = List.replicate 16 (0, 0, 0, 0) := by rfl
      refine ⟨rfl, rfl, ?_, hGrid, ?_⟩
      · intro a _ b hb hab
        exact hMono b (Set.mem_Icc.mp hb).2 a hab
      · intro s t hcut
        have hMember : discrepancy (s, t) ∈ cuts.map discrepancy :=
          List.mem_map.mpr ⟨(s, t), hcut, rfl⟩
        rw [hCuts] at hMember
        have hZero : discrepancy (s, t) = (0, 0, 0, 0) := by simpa using hMember
        refine ⟨Nat.lt_of_succ_le (Nat.sub_eq_zero_iff_le.mp
          (congrArg (fun r : ℕ × ℕ × ℕ × ℕ => r.1) hZero)),
          Nat.sub_eq_zero_iff_le.mp (congrArg (fun r : ℕ × ℕ × ℕ × ℕ => r.2.1) hZero),
          le_antisymm (Nat.sub_eq_zero_iff_le.mp (congrArg (fun r : ℕ × ℕ × ℕ × ℕ => r.2.2.1) hZero))
            (Nat.sub_eq_zero_iff_le.mp (congrArg (fun r : ℕ × ℕ × ℕ × ℕ => r.2.2.2) hZero))⟩
theorem long_shared_mixed_aligned_score_integer_row (alpha n : ℕ) (P p D g K : ℕ → ℕ)
      (hFirst : P 0 = 1) (hLast : P n = 512) (hMono : StrictMonoOn P (Set.Icc 0 n))
      (hBlocks : ∀ q < n, 1 ≤ p q ∧ 1 ≤ D q ∧ P q = p q * D q ∧ P (q + 1) = (p q + 1) * D q)
      (hG : ∀ i ≤ n, g i = LongAudit.F (P i) (P i))
      (c h S : ℝ) (Y U : ℕ → ℝ) (pairs : List (ℕ × ℕ)) (hPositive : 0 < (pairs.map Prod.snd).sum) :
      (fun (N : ℕ → ℕ) (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) (mix : (ℕ → ℤ) → ℤ) =>
        (∀ entry ∈ pairs, K entry.1 < n ∧ S ≤ ((alpha : ℝ) / 3 + 7) * h / 512 + ∑ q ∈ Finset.range n,
          ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
            (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q)) →
        (fun (W : ℕ → ℤ) (C1 C2 C3 : ℕ → ℕ → ℤ) =>
          0 < mix W ∧ (∀ q < n, mix (fun t => C3 t q) ≤ 0) ∧
          0 ≤ (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x)
            ([mix W] ++ (List.range n).map (fun q => mix (fun t => C1 t q)) ++
              (List.range n).map (fun q => mix (fun t => C2 t q)) ++
              (List.range n).map (fun q => mix (fun t => C3 t q)))
            ([((alpha : ℝ) / 3 + 7) * h / 512 - S] ++ (List.range n).map (fun q => Y q / (3 * (N q : ℝ) ^ 2)) ++
          (List.range n).map (fun q => c * Y q / (N q : ℝ) ^ 2) ++
          (List.range n).map (fun q => U q / (N q : ℝ)))).sum)
          (fun t => (P (K t) : ℤ))
          (fun t q => (alpha : ℤ) * (P (K t) : ℤ) * (N q : ℤ) + 6 * (P (K t) : ℤ) *
          (((p q : ℤ) + 1) ^ 2 * (g q : ℤ) - (p q : ℤ) ^ 2 * (g (q + 1) : ℤ) -
            (N q : ℤ) * (if K t ≤ q then (1 : ℤ) else 0)))
          (fun t q => 2 * ((p q : ℤ) ^ 2 * (g (q + 1) : ℤ) * ((min (P (K t)) (2 * P (K t) - P (q + 1)) : ℕ) : ℤ) -
          ((p q : ℤ) + 1) ^ 2 * (g q : ℤ) * ((min (P (K t)) (2 * P (K t) - P q) : ℕ) : ℤ)))
          (fun t q => -(P (K t) : ℤ) * (if K t ≤ q then (1 : ℤ) else 0)))
        (fun q => p q * P (q + 1))
        (fun l j => ((alpha : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
          (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
        (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ))
        (fun f => (pairs.map (fun entry => (entry.2 : ℤ) * f entry.1)).sum) := by
    let N (q : ℕ) : ℕ := p q * P (q + 1)
    let A (l j : ℕ) : ℝ := ((alpha : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    let base : ℝ := ((alpha : ℝ) / 3 + 7) * h / 512 - S
    let W (t : ℕ) : ℤ := P (K t)
    let C1 (t q : ℕ) : ℤ := (alpha : ℤ) * (P (K t) : ℤ) * (N q : ℤ) + 6 * (P (K t) : ℤ) *
        (((p q : ℤ) + 1) ^ 2 * (g q : ℤ) - (p q : ℤ) ^ 2 * (g (q + 1) : ℤ) -
          (N q : ℤ) * (if K t ≤ q then (1 : ℤ) else 0))
    let C2 (t q : ℕ) : ℤ := 2 * ((p q : ℤ) ^ 2 * (g (q + 1) : ℤ) * ((min (P (K t)) (2 * P (K t) - P (q + 1)) : ℕ) : ℤ) -
        ((p q : ℤ) + 1) ^ 2 * (g q : ℤ) * ((min (P (K t)) (2 * P (K t) - P q) : ℕ) : ℤ))
    let C3 (t q : ℕ) : ℤ := -(P (K t) : ℤ) * (if K t ≤ q then (1 : ℤ) else 0)
    let X : List ℝ := [base] ++ (List.range n).map (fun q => Y q / (3 * (N q : ℝ) ^ 2)) ++
        (List.range n).map (fun q => c * Y q / (N q : ℝ) ^ 2) ++
        (List.range n).map (fun q => U q / (N q : ℝ))
    let mix (f : ℕ → ℤ) : ℤ := (pairs.map (fun entry => (entry.2 : ℤ) * f entry.1)).sum
    let row (w : ℤ) (v t q : ℕ → ℤ) : List ℤ :=
      [w] ++ (List.range n).map v ++ (List.range n).map t ++ (List.range n).map q
    let dot (r : List ℤ) : ℝ := (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x) r X).sum
    change (∀ entry ∈ pairs, K entry.1 < n ∧ S ≤ ((alpha : ℝ) / 3 + 7) * h / 512 + ∑ q ∈ Finset.range n,
      ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
        (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q)) →
      0 < mix W ∧ (∀ q < n, mix (fun t => C3 t q) ≤ 0) ∧
        0 ≤ dot (row (mix W) (fun q => mix (fun t => C1 t q)) (fun q => mix (fun t => C2 t q))
          (fun q => mix (fun t => C3 t q)))
    intro hCuts
    refine long_analytic_normalized_integer_cut_list_combination n base
      (fun q => Y q / (3 * (N q : ℝ) ^ 2)) (fun q => c * Y q / (N q : ℝ) ^ 2)
      (fun q => U q / (N q : ℝ)) W C1 C2 C3 pairs hPositive ?_
    intro entry hEntry
    obtain ⟨hk, hScore⟩ := hCuts entry hEntry
    let t := entry.1
    have hEll : 0 < P (K t) := by
      obtain ⟨hp, hd, he, _⟩ := hBlocks (K t) hk
      rw [he]
      exact Nat.mul_pos (by omega) (by omega)
    change 0 < W t ∧ (∀ q < n, C3 t q ≤ 0) ∧ 0 ≤ dot (row (W t) (C1 t) (C2 t) (C3 t))
    have hW : 0 < W t := by
      change 0 < (P (K t) : ℤ)
      exact_mod_cast hEll
    refine ⟨hW, ?_, ?_⟩
    · intro q _
      dsimp only [C3]
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact neg_nonpos.mpr (by positivity)
      · split <;> norm_num
    · let f (j : ℕ) : ℕ := LongAudit.F j j
      let raw1 (q : ℕ) : ℤ := (alpha : ℤ) * (P (K t) : ℤ) * (N q : ℤ) + 6 * (P (K t) : ℤ) *
        (((p q : ℤ) + 1) ^ 2 * (f (P q) : ℤ) - (p q : ℤ) ^ 2 * (f (P (q + 1)) : ℤ) -
          (N q : ℤ) * (if K t ≤ q then (1 : ℤ) else 0))
      let raw2 (q : ℕ) : ℤ := 2 * ((p q : ℤ) ^ 2 * (f (P (q + 1)) : ℤ) * ((min (P (K t)) (2 * P (K t) - P (q + 1)) : ℕ) : ℤ) -
        ((p q : ℤ) + 1) ^ 2 * (f (P q) : ℤ) * ((min (P (K t)) (2 * P (K t) - P q) : ℕ) : ℤ))
      have map1 : (List.range n).map raw1 = (List.range n).map (C1 t) := by
        apply List.map_congr_left
        intro q hq
        have hqn : q < n := List.mem_range.mp hq
        dsimp only [C1, raw1, f]
        rw [hG q (by omega), hG (q + 1) (by omega)]
      have map2 : (List.range n).map raw2 = (List.range n).map (C2 t) := by
        apply List.map_congr_left
        intro q hq
        have hqn : q < n := List.mem_range.mp hq
        dsimp only [C2, raw2, f]
        rw [hG q (by omega), hG (q + 1) (by omega)]
      have hDot : dot (row (W t) raw1 raw2 (C3 t)) =
          (P (K t) : ℝ) * (base + ∑ q ∈ Finset.range n,
            ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
              (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) :=
        (long_aligned_cut_integer_row_evaluation alpha n (K t) hk P p D f hFirst hLast hMono hBlocks c h S Y U).2
      change 0 ≤ dot ([W t] ++ (List.range n).map (C1 t) ++ (List.range n).map (C2 t) ++ (List.range n).map (C3 t))
      rw [← map1, ← map2]
      change 0 ≤ dot (row (W t) raw1 raw2 (C3 t))
      rw [hDot]
      apply mul_nonneg (by positivity)
      change 0 ≤ ((alpha : ℝ) / 3 + 7) * h / 512 - S + ∑ q ∈ Finset.range n,
        ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
          (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)
      linarith only [hScore]
theorem long_analytical_table_b_first_trial_defect_line_transfer :
        (∀ d n : ℕ,
          (fun z : ℝ => 49 / 1000 ≤ z → z ≤ 1 / 3 →
            (-64300 / 100000 : ℝ) * z + 987648000000 / 6144000000000 ≤
              (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z)
            ((n : ℝ) / (2 : ℝ) ^ d)) ∧
        (∀ (d T : ℕ) (hT : 512 ≤ T) (P : ℕ → ℕ)
          (hFirst : P 0 = 1) (hLast : P 31 = 512) (hMono : StrictMonoOn P (Set.Icc 0 31))
          (hSingleton : P 6 = P 5 + 1)
          (x : ℕ → ℝ) (m : ℕ → ℕ) (h : ℝ)
          (hx : ∀ r < T, 0 ≤ x r) (hMass : (∑ r ∈ Finset.range T, x r) ≤ h) (hh : h ≤ 1 / 3)
          (hm : ∀ r < T, m r ≤ 2 ^ d ∧ (m r : ℝ) / (2 : ℝ) ^ d = ∑ s ∈ Finset.range (r + 1), x s),
          (fun z H : ℕ → ℝ =>
            (fun (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) =>
              (fun Y U : ℕ → ℝ =>
                (∀ q < 31, 0 ≤ U q) ∧
                ((49 : ℝ) / 1000 ≤ Y 5 → ∀ q : ℕ, 5 ≤ q → q < 31 →
                  (-64300 / 100000 : ℝ) * Y q + 987648000000 / 6144000000000 ≤ U q))
                (fun q => ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * z j)
                (fun q => ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * u j))
              (fun q j => (1 / ((j : ℝ) * ((j : ℝ) + 1))) / H q)
              (fun j => (LongAudit.B d (m (j - 1)) : ℝ) / (2 : ℝ) ^ d - 2 * z j))
            (fun j => ∑ r ∈ Finset.range j, x r)
            (fun q => 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ))) := by
    have hLine (d n : ℕ) (hlo : (49 : ℝ) / 1000 ≤ (n : ℝ) / (2 : ℝ) ^ d)
        (hhi : (n : ℝ) / (2 : ℝ) ^ d ≤ 1 / 3) :
        (-64300 / 100000 : ℝ) * ((n : ℝ) / (2 : ℝ) ^ d) + 987648000000 / 6144000000000 ≤
          (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * ((n : ℝ) / (2 : ℝ) ^ d) := by
      let X (t : ℕ) : ℤ := (([3010560, 3840000, 15360000, 20480000] : List ℤ)[t]?).getD 0
      let k (t : ℕ) : ℕ := (([4, 0, 0] : List ℕ)[t]?).getD 0
      let i (t : ℕ) : ℕ := (([1, 2, 0] : List ℕ)[t]?).getD 0
      have hPower : 0 < (2 : ℝ) ^ d := by positivity
      have hScaled := (div_le_iff₀ hPower).mp hhi
      have hThirdR : (3 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ d := by linarith
      have hThird : 3 * n ≤ 2 ^ d := by exact_mod_cast hThirdR
      have hLeft : (X 0 : ℝ) / ((61440000 : ℤ) : ℝ) = 49 / 1000 := by norm_num [X]
      have hRight : (X 3 : ℝ) / ((61440000 : ℤ) : ℝ) = 1 / 3 := by norm_num [X]
      let w (t : ℕ) (u : ℤ) : ℤ :=
        if k t = 0 then u else |(2 : ℤ) ^ k t * u - 61440000|
      let Ltest (t : ℕ) (u : ℤ) : ℤ :=
        if k t = 0 then -64300 * u + 987648000000 else
          (2 : ℤ) ^ k t * (-64300 * u + 987648000000) -
            100000 * (((k t : ℤ) - 2) * (2 : ℤ) ^ k t * u +
              2 * max 0 (61440000 - (2 : ℤ) ^ k t * u))
      let E (t : ℕ) (u : ℤ) : ℤ :=
        let I := (2 : ℤ) ^ i t
        max 0 (I * w t u - 61440000) +
          max 0 (I * Ltest t u - 100000 * min
            (I * (i t : ℤ) * w t u) (61440000 + I * ((i t : ℤ) - 3) * w t u))
      let side (t : ℕ) : ℤ :=
        let DL := (2 : ℤ) ^ k t * X t
        let DR := (2 : ℤ) ^ k t * X (t + 1)
        if k t = 0 then 0 else
          min (max 0 (2 * 61440000 - 3 * DL) + max 0 (DR - 61440000))
            (max 0 (61440000 - DL) + max 0 (3 * DR - 4 * 61440000))
      have hPiece0 : E 0 (X 0) + E 0 (X 1) + side 0 = 0 := by
        norm_num [E, w, Ltest, side, X, k, i, abs, max_def, min_def]
      have hPiece1 : E 1 (X 1) + E 1 (X 2) + side 1 = 0 := by
        norm_num [E, w, Ltest, side, X, k, i, abs, max_def, min_def]
      have hPiece2 : E 2 (X 2) + E 2 (X 3) + side 2 = 0 := by
        norm_num [E, w, Ltest, side, X, k, i, abs, max_def, min_def]
      have hZero : ((List.range 3).map (fun t => E t (X t) + E t (X (t + 1)) + side t)).sum = 0 := by
        change (E 0 (X 0) + E 0 (X 1) + side 0) +
          ((E 1 (X 1) + E 1 (X 2) + side 1) + ((E 2 (X 2) + E 2 (X 3) + side 2) + 0)) = 0
        simp only [hPiece0, hPiece1, hPiece2, add_zero]
      have hCover := long_dyadic_defect_of_signed_profile_interval_cover
        3 (by norm_num) X k i (-64300) 987648000000 hZero d n hThird
        (hLeft.symm ▸ hlo) (hRight.symm ▸ hhi)
      simpa only [Int.cast_ofNat, Int.cast_neg] using hCover
    refine ⟨hLine, ?_⟩
    intro d T hT P hFirst hLast hMono hSingleton x m h hx hMass hh hm
    let z (j : ℕ) : ℝ := ∑ r ∈ Finset.range j, x r
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    let w (q j : ℕ) : ℝ := (1 / ((j : ℝ) * ((j : ℝ) + 1))) / H q
    let u (j : ℕ) : ℝ := (LongAudit.B d (m (j - 1)) : ℝ) / (2 : ℝ) ^ d - 2 * z j
    let Y (q : ℕ) : ℝ := ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * z j
    let U (q : ℕ) : ℝ := ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * u j
    change (∀ q < 31, 0 ≤ U q) ∧
      ((49 : ℝ) / 1000 ≤ Y 5 → ∀ q : ℕ, 5 ≤ q → q < 31 →
        (-64300 / 100000 : ℝ) * Y q + 987648000000 / 6144000000000 ≤ U q)
    have hLift := long_integer_knot_averaged_defect_interval_lift
      LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl)
      d T 31 hT P hFirst hLast hMono x m h hx hMass hh hm
    change (∀ j : ℕ, 1 ≤ j → j ≤ T → 0 ≤ u j) ∧
      (∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) ∧
      (∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1)) ∧
      (∀ q < 31, P (q + 1) = P q + 1 → Y q = z (P q) ∧ U q = u (P q)) ∧
      ∀ q < 31, ∀ lo hi a b : ℝ,
        ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
          ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
            (if q + 1 = 31 then h ≤ hi else Y (q + 1) ≤ hi))) →
        (∀ n : ℕ, n ≤ 2 ^ d → (n : ℝ) / (2 : ℝ) ^ d ≤ h →
          lo ≤ (n : ℝ) / (2 : ℝ) ^ d → (n : ℝ) / (2 : ℝ) ^ d ≤ hi →
          a * ((n : ℝ) / (2 : ℝ) ^ d) + b ≤
            (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * ((n : ℝ) / (2 : ℝ) ^ d)) →
        a * Y q + b ≤ U q at hLift
    rcases hLift with ⟨_, hBounds, hAdjacent, _, hTransfer⟩
    refine ⟨fun q hq => (hBounds q hq).2.2, ?_⟩
    intro hTrial q hqLower hqUpper
    have hFromFive : ∀ j : ℕ, 5 ≤ j → j < 31 → Y 5 ≤ Y j := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
          intro hLower hUpper
          by_cases he : j + 1 = 5
          · rw [he]
          · exact (ih (by omega) (by omega)).trans (hAdjacent j hUpper)
    apply hTransfer q hqUpper (49 / 1000) (1 / 3) (-64300 / 100000) (987648000000 / 6144000000000)
    · by_cases he : q = 5
      · subst q
        exact Or.inl ⟨hSingleton, hTrial, (hBounds 5 (by omega)).2.1.trans hh⟩
      · refine Or.inr ⟨?_, ?_⟩
        · rw [ite_eq_right (show q ≠ 0 by omega)]
          exact hTrial.trans (hFromFive (q - 1) (by omega) (by omega))
        · by_cases hFinal : q + 1 = 31
          · simpa only [ite_eq_left hFinal] using hh
          · simpa only [ite_eq_right hFinal] using (hBounds (q + 1) (by omega)).2.1.trans hh
    · intro n _ _ hlo hhi
      exact hLine d n hlo hhi
theorem long_grouped_integer_row_residual_implies_scaled_endpoint (n g : ℕ) (d l r : ℕ → ℤ) (Cfix fixed : ℤ) (Y : ℕ → ℝ) (P : ℕ → ℕ) (row : List ℤ)
      (hY : ∀ i : ℕ, i + 1 < n → Y i ≤ Y (i + 1))
      (hBox : ∀ i < n, (l i : ℝ) / 60000 ≤ Y i ∧ Y i ≤ (r i : ℝ) / 60000)
      (hCoefficients : (List.range n).map d = row) (hFixed : Cfix = fixed)
      (hFirst : P 0 = 0) (hLast : P g = n) :
      (fun (D : ℕ → ℤ) (sumPrefix : ℕ → (ℕ → ℤ) → ℤ) =>
        (fun pre : ℕ → ℤ =>
          (fun block : ℕ → ℤ =>
            sumPrefix g (fun q => max 0 ((P q : ℤ) + 1 - (P (q + 1) : ℤ)) +
              sumPrefix (P (q + 1) - P q - 1) (fun u =>
                max 0 (max 0 (block q) - (pre (P q + 1 + u) - pre (P q))))) +
            max 0 (fixed + sumPrefix g (fun q =>
              max 0 (block q) * r (P q) + min 0 (block q) * l (P (q + 1) - 1))) = 0 →
            (Cfix : ℝ) / 3538649694055956480000000000000 +
              (∑ i ∈ Finset.range n, ((d i : ℝ) / 58977494900932608000000000) * Y i) ≤ 0)
            (fun q => pre (P (q + 1)) - pre (P q)))
          (fun q => sumPrefix q D))
        (fun i => (row[i]?).getD 0)
        (fun q f => ((List.range q).map f).sum) := by
    intro hZero
    let D (i : ℕ) : ℤ := (row[i]?).getD 0
    have hSum : (∑ i ∈ Finset.range n, ((d i : ℝ) / 58977494900932608000000000) * Y i) =
        ∑ i ∈ Finset.range n, ((D i : ℝ) / 58977494900932608000000000) * Y i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      have hAt : d i = D i := by
        simpa [D, List.getElem?_map, List.getElem?_range, hin] using
          congrArg (fun values : List ℤ => (values[i]?).getD 0) hCoefficients
      rw [hAt]
    have hBoxCast : ∀ i < n, (l i : ℝ) / ((60000 : ℕ) : ℝ) ≤ Y i ∧
        Y i ≤ (r i : ℝ) / ((60000 : ℕ) : ℝ) := by
      simpa only [Nat.cast_ofNat] using hBox
    have hBound := long_executable_grouped_integer_support_with_shift
      n g 58977494900932608000000000 60000 (by norm_num) (by norm_num)
      D l r fixed Y P hFirst hLast hY hBoxCast hZero
    change (fixed : ℝ) / (((58977494900932608000000000 : ℕ) : ℝ) * ((60000 : ℕ) : ℝ)) +
      (∑ i ∈ Finset.range n, ((D i : ℝ) / ((58977494900932608000000000 : ℕ) : ℝ)) * Y i) ≤ 0 at hBound
    have hScale : (58977494900932608000000000 : ℝ) * 60000 = 3538649694055956480000000000000 := by
      norm_num
    rw [hFixed, hSum]
    simpa only [Nat.cast_ofNat, hScale] using hBound
theorem long_table_b_g_shared_knot_popcount_prefixes :
        (fun P g : ℕ → ℕ => ∀ i : ℕ, i ≤ 31 → g i = LongAudit.F (P i) (P i))
          (fun i => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24,
            26, 28, 30, 32, 40, 48, 56, 64, 96, 128, 256, 512] : List ℕ)[i]?.getD 0)
          (fun i => ([0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32, 35, 40, 45, 52,
            57, 64, 71, 80, 100, 128, 156, 192, 304, 448, 1024, 2304] : List ℕ)[i]?.getD 0) := by
    let P (i : ℕ) : ℕ := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24,
      26, 28, 30, 32, 40, 48, 56, 64, 96, 128, 256, 512] : List ℕ)[i]?.getD 0
    let g (i : ℕ) : ℕ := ([0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32, 35, 40, 45, 52,
      57, 64, 71, 80, 100, 128, 156, 192, 304, 448, 1024, 2304] : List ℕ)[i]?.getD 0
    let p (i : ℕ) : ℕ := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12,
      13, 14, 15, 4, 5, 6, 7, 2, 3, 1, 1, 2] : List ℕ)[i]?.getD 0
    let E (i : ℕ) : ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1,
      1, 1, 1, 3, 3, 3, 3, 5, 5, 7, 8, 8] : List ℕ)[i]?.getD 0
    let fourBits (i : ℕ) : ℕ :=
      ([0, 0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32] : List ℕ)[i]?.getD 0
    change ∀ i : ℕ, i ≤ 31 → g i = LongAudit.F (P i) (P i)
    let listed (i : ℕ) : ℕ × ℕ × ℕ := (p i - 16, P i, 2 * g i)
    let factored (i : ℕ) : ℕ × ℕ × ℕ :=
      (0, p i * 2 ^ E i, 2 ^ E i * (2 * fourBits (p i) + E i * p i))
    let indices0 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]
    let indices8 : List ℕ := [8, 9, 10, 11, 12, 13, 14, 15]
    let indices16 : List ℕ := [16, 17, 18, 19, 20, 21, 22, 23]
    let indices24 : List ℕ := [24, 25, 26, 27, 28, 29, 30, 31]
    have hRange : List.range 32 = indices0 ++ indices8 ++ indices16 ++ indices24 := by rfl
    have hChunk0 : indices0.map listed = indices0.map factored := by
      norm_num [indices0, listed, factored, p, P, g, E, fourBits, List.cons.injEq, Prod.mk.injEq]
    have hChunk8 : indices8.map listed = indices8.map factored := by
      norm_num [indices8, listed, factored, p, P, g, E, fourBits, List.cons.injEq, Prod.mk.injEq]
    have hChunk16 : indices16.map listed = indices16.map factored := by
      norm_num [indices16, listed, factored, p, P, g, E, fourBits, List.cons.injEq, Prod.mk.injEq]
    have hChunk24 : indices24.map listed = indices24.map factored := by
      norm_num [indices24, listed, factored, p, P, g, E, fourBits, List.cons.injEq, Prod.mk.injEq]
    have hTable : (List.range 32).map listed = (List.range 32).map factored := by
      simp only [hRange, List.map_append, hChunk0, hChunk8, hChunk16, hChunk24]
    intro i hi
    have hiRange : i < 32 := Nat.lt_succ_of_le hi
    have hRow : listed i = factored i := by
      simpa [List.getElem?_map, List.getElem?_range, hiRange] using
        congrArg (fun rows : List (ℕ × ℕ × ℕ) => (rows[i]?).getD (0, 0, 0)) hTable
    have hBound := congrArg Prod.fst hRow
    change p i - 16 = 0 at hBound
    have hp : p i ≤ 16 := by omega
    have hKnot := congrArg (fun row : ℕ × ℕ × ℕ => row.2.1) hRow
    change P i = p i * 2 ^ E i at hKnot
    have hListed := congrArg (fun row : ℕ × ℕ × ℕ => row.2.2) hRow
    change 2 * g i = 2 ^ E i * (2 * fourBits (p i) + E i * p i) at hListed
    have hPrefix := long_analytic_dyadic_knot_doubled_four_bit_prefix (p i) (E i) hp
    change 2 * LongAudit.F (p i * 2 ^ E i) (p i * 2 ^ E i) =
      2 ^ E i * (2 * fourBits (p i) + E i * p i) at hPrefix
    rw [← hKnot] at hPrefix
    omega
theorem long_analytic_table_a_twenty_one_knot_bit_sums :
        (fun P g : ℕ → ℕ => ∀ i ≤ 20, g i = LongAudit.F (P i) (P i))
          (fun i => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[i]?).getD 0)
          (fun i => (([0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 20, 25, 32, 35, 40, 52, 80, 192, 448, 1024, 2304] : List ℕ)[i]?).getD 0) := by
      let P (i : ℕ) := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[i]?).getD 0
      let g (i : ℕ) := (([0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 20, 25, 32, 35, 40, 52, 80, 192, 448, 1024, 2304] : List ℕ)[i]?).getD 0
      let p (i : ℕ) := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 6, 7, 8, 9, 5, 3, 1, 1, 1, 1, 2] : List ℕ)[i]?).getD 0
      let k (i : ℕ) := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 3, 5, 6, 7, 8, 8] : List ℕ)[i]?).getD 0
      let fourBits (i : ℕ) := (([0, 0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32] : List ℕ)[i]?).getD 0
      change ∀ i ≤ 20, g i = LongAudit.F (P i) (P i)
      let left (i : ℕ) : ℕ × ℕ × ℕ := (p i - 16, P i, 2 * g i)
      let right (i : ℕ) : ℕ × ℕ × ℕ :=
        (0, p i * 2 ^ k i, 2 ^ k i * (2 * fourBits (p i) + k i * p i))
      have hRows1 : ([0, 1, 2, 3, 4] : List ℕ).map left = [0, 1, 2, 3, 4].map right := by
        norm_num [left, right, P, g, p, k, fourBits, pow_two, List.cons.injEq, Prod.mk.injEq]
      have hRows2 : ([5, 6, 7, 8, 9] : List ℕ).map left = [5, 6, 7, 8, 9].map right := by
        norm_num [left, right, P, g, p, k, fourBits, pow_two, List.cons.injEq, Prod.mk.injEq]
      have hRows3 : ([10, 11, 12, 13, 14] : List ℕ).map left = [10, 11, 12, 13, 14].map right := by
        norm_num [left, right, P, g, p, k, fourBits, pow_two, List.cons.injEq, Prod.mk.injEq]
      have hRows4 : ([15, 16, 17, 18, 19, 20] : List ℕ).map left = [15, 16, 17, 18, 19, 20].map right := by
        norm_num [left, right, P, g, p, k, fourBits, pow_two, List.cons.injEq, Prod.mk.injEq]
      have hRows : (List.range 21).map left = (List.range 21).map right := by
        have hRange : List.range 21 = [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19, 20] := by rfl
        simp only [hRange, List.map_append, hRows1, hRows2, hRows3, hRows4]
      intro i hi
      have hi21 : i < 21 := Nat.lt_succ_of_le hi
      have hRow : left i = right i := by
        simpa [List.getElem?_map, List.getElem?_range, hi21] using
          congrArg (fun rows : List (ℕ × ℕ × ℕ) => (rows[i]?).getD (0, 0, 0)) hRows
      have hp : p i ≤ 16 :=
        Nat.sub_eq_zero_iff_le.mp (congrArg (fun row : ℕ × ℕ × ℕ => row.1) hRow)
      have hKnot : P i = p i * 2 ^ k i :=
        congrArg (fun row : ℕ × ℕ × ℕ => row.2.1) hRow
      have hEntry : 2 * g i = 2 ^ k i * (2 * fourBits (p i) + k i * p i) :=
        congrArg (fun row : ℕ × ℕ × ℕ => row.2.2) hRow
      have hBits : 2 * LongAudit.F (P i) (P i) =
          2 ^ k i * (2 * fourBits (p i) + k i * p i) := by
        rw [hKnot]
        exact long_analytic_dyadic_knot_doubled_four_bit_prefix (p i) (k i) hp
      have hDouble := hEntry.trans hBits.symm
      omega
theorem long_analytical_table_g_first_trial_signed_endpoint_bound (Y : ℕ → ℝ) (hY : ∀ i : ℕ, i + 1 < 31 → Y i ≤ Y (i + 1))
      (hBox : ∀ i < 31, ((if i < 1 then (0 : ℤ) else 2994 : ℤ) : ℝ) / 60000 ≤ Y i ∧
        Y i ≤ (17500 : ℝ) / 60000) :
      (fun (V T Q m b : ℕ → ℤ) (J : ℕ → ℕ) =>
        (fun (Cfix : ℤ) (d : ℕ → ℤ) =>
          (Cfix : ℝ) / 3538649694055956480000000000000 +
            (∑ i ∈ Finset.range 31, ((d i : ℝ) / 58977494900932608000000000) * Y i) ≤ 0)
          (2000000 * (23998004110080000000000000 * (4 + 21) * 28 - 1769324847027978240000000000 * 55) +
            3686093431308288000000 * 0 * 28 +
            24972948000 * ((List.range 31).map (fun i => Q i * (J i : ℤ) * b i)).sum)
          (fun i => 10000000 * (3696 * V i + 9999 * T i) * (J i : ℤ) ^ 2 +
              25572298752000 * (J i : ℤ) * Q i * m i -
              (if i = 31 - 1 then 5897749490093260800 * 0 else 0)))
        (fun i => (([-6215384, 7725984, -56548032, 160000000, -60000000, 60000000, -368000000, 1392000000, 660000000, 940000000,
           -192000000, 1920000000, 316000000, 804000000, -1344000000, 3648000000, 2400000000, 3200000000,
           1200000000, 5712000000, 2816000000, 4128000000, 192000000, 4160000000, 3840000000, 6528000000,
           5120000000, 5376000000, 8448000000, 8192000000, 19456000000] : List ℤ)[i]?).getD 0)
        (fun i => (([2297436, -7103628, -14841216, -43835520, -52054680, -99177864, -157807872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
           0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[i]?).getD 0)
        (fun i => (([-851282, -1452056, -1452056, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
           -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
           -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000] : List ℤ)[i]?).getD 0)
        (fun i => (([0, -65492, -65492, -65492, -65492, -65492, -65492, 100000, 100000, 100000, 100000, 100000, 100000, 100000,
           100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000,
           100000, 100000, 100000, 100000, 100000] : List ℤ)[i]?).getD 0)
        (fun i => (([0, 1005957120000, 1005957120000, 1005957120000, 1005957120000, 1005957120000, 1005957120000, -1536000000000,
           -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
           -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
           -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
           -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000] : List ℤ)[i]?).getD 0)
        (fun i => (([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 209664, 174720, 147840, 126720,
           109824, 96096, 160160, 128128, 104832, 87360, 73920, 63360, 54912, 48048, 144144, 96096, 68640,
           51480, 120120, 60060, 90090, 45045] : List ℕ)[i]?).getD 0) := by
    let V (i : ℕ) : ℤ := (([-6215384, 7725984, -56548032, 160000000, -60000000, 60000000, -368000000, 1392000000, 660000000, 940000000,
       -192000000, 1920000000, 316000000, 804000000, -1344000000, 3648000000, 2400000000, 3200000000,
       1200000000, 5712000000, 2816000000, 4128000000, 192000000, 4160000000, 3840000000, 6528000000,
       5120000000, 5376000000, 8448000000, 8192000000, 19456000000] : List ℤ)[i]?).getD 0
    let T (i : ℕ) : ℤ := (([2297436, -7103628, -14841216, -43835520, -52054680, -99177864, -157807872, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[i]?).getD 0
    let Q (i : ℕ) : ℤ := (([-851282, -1452056, -1452056, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
       -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
       -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000] : List ℤ)[i]?).getD 0
    let m (i : ℕ) : ℤ := (([0, -65492, -65492, -65492, -65492, -65492, -65492, 100000, 100000, 100000, 100000, 100000, 100000, 100000,
       100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000,
       100000, 100000, 100000, 100000] : List ℤ)[i]?).getD 0
    let b (i : ℕ) : ℤ := (([0, 1005957120000, 1005957120000, 1005957120000, 1005957120000, 1005957120000, 1005957120000, -1536000000000,
       -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
       -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
       -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
       -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000] : List ℤ)[i]?).getD 0
    let J (i : ℕ) : ℕ := (([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 209664, 174720, 147840, 126720,
       109824, 96096, 160160, 128128, 104832, 87360, 73920, 63360, 54912, 48048, 144144, 96096, 68640, 51480,
       120120, 60060, 90090, 45045] : List ℕ)[i]?).getD 0
    let Cfix : ℤ := 2000000 * (23998004110080000000000000 * (4 + 21) * 28 - 1769324847027978240000000000 * 55) +
          3686093431308288000000 * 0 * 28 +
          24972948000 * ((List.range 31).map (fun i => Q i * (J i : ℤ) * b i)).sum
    let d (i : ℕ) : ℤ := 10000000 * (3696 * V i + 9999 * T i) * (J i : ℤ) ^ 2 +
            25572298752000 * (J i : ℤ) * Q i * m i -
            (if i = 31 - 1 then 5897749490093260800 * 0 else 0)
    change (Cfix : ℝ) / 3538649694055956480000000000000 +
      (∑ i ∈ Finset.range 31, ((d i : ℝ) / 58977494900932608000000000) * Y i) ≤ 0
    let Inputs := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
    let input (i : ℕ) : Inputs := (V i, T i, Q i, m i, b i, J i)
    let inputs : List Inputs := [(-6215384, 2297436, -851282, 0, 0, 11531520), (7725984, -7103628, -1452056, -65492, 1005957120000, 3843840),
        (-56548032, -14841216, -1452056, -65492, 1005957120000, 1921920), (160000000, -43835520, -2000000,
        -65492, 1005957120000, 1153152), (-60000000, -52054680, -2000000, -65492, 1005957120000, 768768),
        (60000000, -99177864, -2000000, -65492, 1005957120000, 549120), (-368000000, -157807872, -2000000,
        -65492, 1005957120000, 411840), (1392000000, 0, -2000000, 100000, -1536000000000, 320320), (660000000,
        0, -2000000, 100000, -1536000000000, 256256), (940000000, 0, -2000000, 100000, -1536000000000,
        209664), (-192000000, 0, -2000000, 100000, -1536000000000, 174720), (1920000000, 0, -2000000, 100000,
        -1536000000000, 147840), (316000000, 0, -2000000, 100000, -1536000000000, 126720), (804000000, 0,
        -2000000, 100000, -1536000000000, 109824), (-1344000000, 0, -2000000, 100000, -1536000000000, 96096),
        (3648000000, 0, -2000000, 100000, -1536000000000, 160160), (2400000000, 0, -2000000, 100000,
        -1536000000000, 128128), (3200000000, 0, -2000000, 100000, -1536000000000, 104832), (1200000000, 0,
        -2000000, 100000, -1536000000000, 87360), (5712000000, 0, -2000000, 100000, -1536000000000, 73920),
        (2816000000, 0, -2000000, 100000, -1536000000000, 63360), (4128000000, 0, -2000000, 100000,
        -1536000000000, 54912), (192000000, 0, -2000000, 100000, -1536000000000, 48048), (4160000000, 0,
        -2000000, 100000, -1536000000000, 144144), (3840000000, 0, -2000000, 100000, -1536000000000, 96096),
        (6528000000, 0, -2000000, 100000, -1536000000000, 68640), (5120000000, 0, -2000000, 100000,
        -1536000000000, 51480), (5376000000, 0, -2000000, 100000, -1536000000000, 120120), (8448000000, 0,
        -2000000, 100000, -1536000000000, 60060), (8192000000, 0, -2000000, 100000, -1536000000000, 90090),
        (19456000000, 0, -2000000, 100000, -1536000000000, 45045)]
    let slopePart (x : Inputs) : ℤ :=
      let (v, t, q, m, _b, j) := x
      10000000 * (3696 * v + 9999 * t) * j ^ 2 + 25572298752000 * j * q * m
    let fixedPart (x : Inputs) : ℤ :=
      let (_v, _t, q, _m, b, j) := x
      q * j * b
    let row : List ℤ := [4388206465843200000000000, 3072171855917455093121679360000, -8527643792596441671999160320000,
        5897732920225645776076800000000, -1811720936256352734412800000000, -482248040513820033024000000000,
        -3603805368124510568448000000000, 3640586104995840000000000000000, 291246888399667200000000000000,
        454922825682124800000000000000, -1110228324581376000000000000000, 794897202806784000000000000000,
        -460557662552064000000000000000, -203278440474869760000000000000, -950192973403914240000000000000,
        2639424926121984000000000000000, 800928943099084800000000000000, 763620457394995200000000000000,
        -108314958495744000000000000000, 775509466152960000000000000000, 93773338509312000000000000000,
        179205993576529920000000000000, -229356924614737920000000000000, 2457395620872192000000000000000,
        819131873624064000000000000000, 785697919598592000000000000000, 238216922431488000000000000000,
        2252612652466176000000000000000, 819131873624064000000000000000, 1996633941958656000000000000000,
        1228697810436096000000000000000]
    have hInputs : (List.range 31).map input = inputs := by rfl
    have hSlopes : inputs.map slopePart = row := by rfl
    have hCoefficients : (List.range 31).map d = row := by
      calc
        _ = (List.range 31).map (slopePart ∘ input) := by
          apply List.map_congr_left
          intro i _
          simp only [Function.comp_apply, d, slopePart, input, mul_zero, ite_self, sub_zero]
        _ = inputs.map slopePart := by rw [← List.map_map, hInputs]
        _ = row := hSlopes
    have hFixedMap : (List.range 31).map (fun i => Q i * (J i : ℤ) * b i) = inputs.map fixedPart := by
      change (List.range 31).map (fixedPart ∘ input) = _
      rw [← List.map_map, hInputs]
    have hFixed : Cfix = -298488594627891770834917785600000000 := by
      dsimp only [Cfix]
      rw [hFixedMap]
      rfl
    let l (i : ℕ) : ℤ := if i < 1 then 0 else 2994
    let r (_ : ℕ) : ℤ := 17500
    let P (i : ℕ) : ℕ := (([0, 3, 7, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ)[i]?).getD 0
    let D (i : ℕ) : ℤ := (row[i]?).getD 0
    let sumPrefix (p : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range p).map f).sum
    let block (q : ℕ) : ℤ := sumPrefix (P (q + 1)) D - sumPrefix (P q) D
    let support (q : ℕ) : ℤ := max 0 (block q) * r (P q) + min 0 (block q) * l (P (q + 1) - 1)
    let discrepancy (q : ℕ) : ℤ := max 0 ((P q : ℤ) + 1 - (P (q + 1) : ℤ)) +
      sumPrefix (P (q + 1) - P q - 1) (fun u =>
        max 0 (max 0 (block q) - (sumPrefix (P q + 1 + u) D - sumPrefix (P q) D)))
    have hZero : sumPrefix 16 discrepancy + max 0 (-298488594627891770834917785600000000 + sumPrefix 16 support) = 0 := by
      change ((List.range 16).map discrepancy).sum + max 0 (-298488594627891770834917785600000000 + ((List.range 16).map support).sum) = 0
      have hDiscrepancy : (List.range 16).map discrepancy = List.replicate 16 0 := by rfl
      have hSupport : (List.range 16).map support = [-16333669840126727082618377994240000, -124025459098454065152000000000, 43004423365263360000000000000000000,
        46189936207134720000000000000000000, 14016256504233984000000000000000000,
        11467846230736896000000000000000000, 13571415657676800000000000000000000,
        763392130744320000000000000000000, 43004423365263360000000000000000000,
        14334807788421120000000000000000000, 13749713592975360000000000000000000,
        4168796142551040000000000000000000, 39420721418158080000000000000000000,
        14334807788421120000000000000000000, 34941093984276480000000000000000000,
        21502211682631680000000000000000000] := by rfl
      rw [hDiscrepancy, hSupport]
      rfl
    have hSum : (∑ i ∈ Finset.range 31, ((d i : ℝ) / 58977494900932608000000000) * Y i) =
        ∑ i ∈ Finset.range 31, ((D i : ℝ) / 58977494900932608000000000) * Y i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i < 31 := Finset.mem_range.mp hi
      have hAt : d i = D i := by
        simpa [D, List.getElem?_map, List.getElem?_range, hin] using
          congrArg (fun values : List ℤ => (values[i]?).getD 0) hCoefficients
      rw [hAt]
    have hBoxCast : ∀ i < 31, (l i : ℝ) / ((60000 : ℕ) : ℝ) ≤ Y i ∧
        Y i ≤ (r i : ℝ) / ((60000 : ℕ) : ℝ) := by
      simpa only [Nat.cast_ofNat, Int.cast_ofNat, l, r] using hBox
    have hBound := long_executable_grouped_integer_support_with_shift
      31 16 58977494900932608000000000 60000 (by norm_num) (by norm_num)
      D l r (-298488594627891770834917785600000000) Y P (by rfl) (by rfl) hY hBoxCast hZero
    have hScale : (58977494900932608000000000 : ℝ) * 60000 = 3538649694055956480000000000000 := by
      norm_num
    rw [hFixed, hSum]
    simpa only [Nat.cast_ofNat, hScale] using hBound
theorem long_shared_cap_of_ordered_aggregate_cut_bounds (alpha n : ℕ) (P : ℕ → ℕ) (hFirst : P 0 = 1) (hLast : P n = 512)
        (hMono : StrictMonoOn P (Set.Icc 0 n))
        (hAligned : ∀ q < n, ∃ i k : ℕ, 1 ≤ i ∧ i ≤ 15 ∧ (i = 8 → 2 ^ k ≤ 2) ∧
          P q = i * 2 ^ k ∧ P (q + 1) = (i + 1) * 2 ^ k)
        (h c M : ℝ) (hh : h ≤ 1 / 3) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
        (hBound :
          (fun (a : ℝ) (H : ℕ → ℝ) =>
            (fun coeff : ℕ → ℕ → ℝ =>
              ∀ (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ),
                (∀ q < n, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) →
                (∀ q : ℕ, q + 1 < n → Y q ≤ Y (q + 1)) →
                (∀ q < n, ∀ lo hi s b : ℝ,
                  ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
                    ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
                      (if q + 1 = n then h ≤ hi else Y (q + 1) ≤ hi))) →
                  (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
                    lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
                    s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
                      (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
                  s * Y q + b ≤ U q) →
                (∀ p < n, (∃ r ≤ n, P r = 2 * P p) →
                  S ≤ (a + 7) * h / 512 + ∑ q ∈ Finset.range n,
                    ((coeff (P p) (P q) - coeff (P p) (P (q + 1))) * Y q -
                      (if p ≤ q then (1 : ℝ) else 0) * H q * U q)) →
                S ≤ M)
              (fun l j => (a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
                (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)))
            ((alpha : ℝ) / 3)
            (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ))) : LongAudit.Cap ((alpha : ℝ) / 3) h c M := by
      let a : ℝ := (alpha : ℝ) / 3
      let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
      let coeff (l j : ℕ) : ℝ :=
        (a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
      have ha : 0 ≤ a := by
        dsimp only [a]
        positivity
      have hF : ∀ d j : ℕ, LongAudit.F d j =
          ∑ b ∈ Finset.range j, ∑ k ∈ Finset.range d, (b / 2 ^ k) % 2 := fun _ _ => rfl
      have hB : ∀ d j : ℕ, LongAudit.B d j = d * j - 2 * LongAudit.F d j := fun _ _ => rfl
      have knot_le (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : P i ≤ P j := by
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact (hMono ⟨Nat.zero_le i, hlt.le.trans hj⟩ ⟨Nat.zero_le j, hj⟩ hlt).le
        · exact le_rfl
      change LongAudit.Cap a h c M
      intro d T S x m hT hx hMass hm hScore
      let N := (2 : ℝ) ^ d
      let z (j : ℕ) := ∑ r ∈ Finset.range j, x r
      let LiftData (u Y U : ℕ → ℝ) : Prop :=
        (∀ j : ℕ, 1 ≤ j → j ≤ T → 0 ≤ u j) ∧
        (∀ q < n, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) ∧
        (∀ q : ℕ, q + 1 < n → Y q ≤ Y (q + 1)) ∧
        (∀ q < n, P (q + 1) = P q + 1 → Y q = z (P q) ∧ U q = u (P q)) ∧
        ∀ q < n, ∀ lo hi s b : ℝ,
          ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
            ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
              (if q + 1 = n then h ≤ hi else Y (q + 1) ≤ hi))) →
          (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
            lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
            s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
              (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
          s * Y q + b ≤ U q
      let u (j : ℕ) := (LongAudit.B d (m (j - 1)) : ℝ) / N - 2 * z j
      let w (q j : ℕ) : ℝ := (1 / ((j : ℝ) * ((j : ℝ) + 1))) / H q
      let Y (q : ℕ) := ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * z j
      let U (q : ℕ) := ∑ j ∈ Finset.Ico (P q) (P (q + 1)), w q j * u j
      let pcut (l j : ℕ) : ℝ := if l ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0
      let score (l : ℕ) := ∑ r ∈ Finset.range T,
        (coeff l (r + 1) * x r - pcut l (r + 1) * u (r + 1))
      have data : LiftData u Y U := by
        dsimp only [LiftData, u, Y, U, w, H, N, z]
        exact long_integer_knot_averaged_defect_interval_lift LongAudit.F LongAudit.B hF hB
          d T n hT P hFirst hLast hMono x m h hx hMass hh hm
      have hu : ∀ j : ℕ, 1 ≤ j → j ≤ T → 0 ≤ u j := data.1
      have score_bound (l : ℕ) (hl1 : 1 ≤ l) (hl2 : l ≤ 512) : S ≤ score l := by
        have hs := hScore l hl1 hl2
        change S ≤ ∑ r ∈ Finset.range T, (coeff l (r + 1) * x r - pcut l (r + 1) *
          ((LongAudit.B d (m r) : ℝ) / N - 2 * ((m r : ℝ) / N))) at hs
        refine hs.trans_eq (Finset.sum_congr rfl ?_)
        intro r hr
        have hrz : (m r : ℝ) / N = z (r + 1) := (hm r (Finset.mem_range.mp hr)).2
        have hDef : (LongAudit.B d (m r) : ℝ) / N - 2 * ((m r : ℝ) / N) = u (r + 1) := by
          change (LongAudit.B d (m r) : ℝ) / N - 2 * ((m r : ℝ) / N) =
            (LongAudit.B d (m r) : ℝ) / N - 2 * z (r + 1)
          rw [hrz]
        rw [hDef]
      refine hBound d S Y U data.2.1 data.2.2.1 data.2.2.2.2 ?_
      intro p hp hDouble
      have hPos : 1 ≤ P p := by simpa only [hFirst] using knot_le 0 p (Nat.zero_le p) hp.le
      have hp512 : P p ≤ 512 := by simpa only [hLast] using knot_le p n hp.le le_rfl
      have hRaw := score_bound (P p) hPos hp512
      have hAggregate := long_actual_aligned_knot_analytical_cut_aggregate LongAudit.F hF
        T p n hT hp P hFirst hLast hMono hDouble hAligned a c h ha hc0 hc1 x u hx hu hMass
      exact hRaw.trans hAggregate
theorem long_analytical_table_g_first_trial_averaged_defect_lines (d : ℕ) (P : ℕ → ℕ) (hSingleton : ∀ q < 7, P (q + 1) = P q + 1)
      (Y U : ℕ → ℝ) (hBox : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ 7 / 24 ∧ 0 ≤ U q)
      (hLower : ∀ q < 31, 1 ≤ q → (2994 : ℝ) / 60000 ≤ Y q)
      (hLift : ∀ q < 31, ∀ lo hi s b : ℝ,
        ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
          ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
            (if q + 1 = 31 then (7 : ℝ) / 24 ≤ hi else Y (q + 1) ≤ hi))) →
        (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ 7 / 24 →
          lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
          s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
            (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
        s * Y q + b ≤ U q) :
      (fun m b : ℕ → ℤ => ∀ q < 31,
        (m q : ℝ) / 100000 * Y q + (b q : ℝ) / 6144000000000 ≤ U q)
        (fun q => (([0, -65492, -65492, -65492, -65492, -65492, -65492, 100000, 100000, 100000, 100000, 100000, 100000,
          100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000,
          100000, 100000, 100000, 100000, 100000, 100000, 100000] : List ℤ)[q]?).getD 0)
        (fun q => (([0, 1005957120000, 1005957120000, 1005957120000, 1005957120000, 1005957120000, 1005957120000,
          -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
          -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
          -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
          -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
          -1536000000000, -1536000000000, -1536000000000, -1536000000000] : List ℤ)[q]?).getD 0) := by
    let m (q : ℕ) : ℤ := (([0, -65492, -65492, -65492, -65492, -65492, -65492, 100000, 100000, 100000, 100000, 100000, 100000,
        100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000,
        100000, 100000, 100000, 100000, 100000, 100000, 100000] : List ℤ)[q]?).getD 0
    let b (q : ℕ) : ℤ := (([0, 1005957120000, 1005957120000, 1005957120000, 1005957120000, 1005957120000, 1005957120000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000] : List ℤ)[q]?).getD 0
    change ∀ q < 31, (m q : ℝ) / 100000 * Y q + (b q : ℝ) / 6144000000000 ≤ U q
    have third (k : ℕ) (hk : (k : ℝ) / (2 : ℝ) ^ d ≤ 7 / 24) : 3 * k ≤ 2 ^ d := by
      have hPower : 0 < (2 : ℝ) ^ d := by positivity
      have hScaled := (div_le_iff₀ hPower).mp hk
      have hScaledThird : (3 : ℝ) * (k : ℝ) ≤ (2 : ℝ) ^ d := by linarith
      exact_mod_cast hScaledThird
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
    have negativeLine (j : ℕ) (hlo : (499 : ℝ) / 10000 ≤ (j : ℝ) / (2 : ℝ) ^ d)
        (hhi : (j : ℝ) / (2 : ℝ) ^ d ≤ 7 / 24) :
        (-65492 : ℝ) / 100000 * ((j : ℝ) / (2 : ℝ) ^ d) + (1005957120000 : ℝ) / 6144000000000 ≤
          (LongAudit.B d j : ℝ) / (2 : ℝ) ^ d - 2 * ((j : ℝ) / (2 : ℝ) ^ d) := by
      let X (t : ℕ) : ℤ := (([3065856, 3840000, 15360000, 17920000] : List ℤ)[t]?).getD 0
      let K (t : ℕ) : ℕ := (([4, 0, 0] : List ℕ)[t]?).getD 0
      let I (t : ℕ) : ℕ := (([1, 2, 0] : List ℕ)[t]?).getD 0
      have hLeft : (X 0 : ℝ) / ((61440000 : ℤ) : ℝ) = (499 : ℝ) / 10000 := by norm_num [X]
      have hRight : (X 3 : ℝ) / ((61440000 : ℤ) : ℝ) = 7 / 24 := by norm_num [X]
      have hPiece0 : pieceResidual X K I (-65492) (1005957120000) 0 = 0 := by
        norm_num [pieceResidual, X, K, I, abs, max_def, min_def]
      have hPiece1 : pieceResidual X K I (-65492) (1005957120000) 1 = 0 := by
        norm_num [pieceResidual, X, K, I, abs, max_def, min_def]
      have hPiece2 : pieceResidual X K I (-65492) (1005957120000) 2 = 0 := by
        norm_num [pieceResidual, X, K, I, abs, max_def, min_def]
      have hZero : ((List.range 3).map (pieceResidual X K I (-65492) (1005957120000))).sum = 0 := by
        change pieceResidual X K I (-65492) (1005957120000) 0 + (pieceResidual X K I (-65492) (1005957120000) 1 + (pieceResidual X K I (-65492) (1005957120000) 2 + (0))) = 0
        simp only [hPiece0, hPiece1, hPiece2, add_zero]
      have hProfile := long_dyadic_defect_of_signed_profile_interval_cover
        3 (by norm_num) X K I (-65492) (1005957120000) hZero d j (third j hhi)
        (hLeft.symm ▸ hlo) (hRight.symm ▸ hhi)
      simpa only [Int.cast_ofNat, Int.cast_neg] using hProfile
    have positiveLine (j : ℕ) (hlo : (0 : ℝ) ≤ (j : ℝ) / (2 : ℝ) ^ d)
        (hhi : (j : ℝ) / (2 : ℝ) ^ d ≤ 7 / 24) :
        (100000 : ℝ) / 100000 * ((j : ℝ) / (2 : ℝ) ^ d) + (-1536000000000 : ℝ) / 6144000000000 ≤
          (LongAudit.B d j : ℝ) / (2 : ℝ) ^ d - 2 * ((j : ℝ) / (2 : ℝ) ^ d) := by
      let X (t : ℕ) : ℤ := (([0, 15360000, 17920000] : List ℤ)[t]?).getD 0
      let K (t : ℕ) : ℕ := (([0, 2] : List ℕ)[t]?).getD 0
      let I (t : ℕ) : ℕ := (([0, 1] : List ℕ)[t]?).getD 0
      have hLeft : (X 0 : ℝ) / ((61440000 : ℤ) : ℝ) = (0 : ℝ) := by norm_num [X]
      have hRight : (X 2 : ℝ) / ((61440000 : ℤ) : ℝ) = 7 / 24 := by norm_num [X]
      have hPiece0 : pieceResidual X K I (100000) (-1536000000000) 0 = 0 := by
        norm_num [pieceResidual, X, K, I, abs, max_def, min_def]
      have hPiece1 : pieceResidual X K I (100000) (-1536000000000) 1 = 0 := by
        norm_num [pieceResidual, X, K, I, abs, max_def, min_def]
      have hZero : ((List.range 2).map (pieceResidual X K I (100000) (-1536000000000))).sum = 0 := by
        change pieceResidual X K I (100000) (-1536000000000) 0 + (pieceResidual X K I (100000) (-1536000000000) 1 + (0)) = 0
        simp only [hPiece0, hPiece1, add_zero]
      have hProfile := long_dyadic_defect_of_signed_profile_interval_cover
        2 (by norm_num) X K I (100000) (-1536000000000) hZero d j (third j hhi)
        (hLeft.symm ▸ hlo) (hRight.symm ▸ hhi)
      simpa only [Int.cast_ofNat, Int.cast_neg] using hProfile
    let values (q : ℕ) : ℤ × ℤ := (m q, b q)
    have getPair (N : ℕ) (p : ℤ × ℤ) (f : ℕ → ℤ × ℤ)
        (h : (List.range N).map f = List.replicate N p) (j : ℕ) (hj : j < N) : f j = p := by
      have hMem : f j ∈ (List.range N).map f := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
      rw [h] at hMem
      exact (List.mem_replicate.mp hMem).2
    have hMiddle : (List.range 6).map (fun q => values (q + 1)) = List.replicate 6 (-65492, 1005957120000) := by rfl
    have hTail : (List.range 24).map (fun q => values (q + 7)) = List.replicate 24 (100000, -1536000000000) := by rfl
    intro q hq
    by_cases h0 : q = 0
    · subst q
      rw [show m 0 = 0 by rfl, show b 0 = 0 by rfl]
      simpa only [Int.cast_zero, zero_div, zero_mul, add_zero] using (hBox 0 hq).2.2
    by_cases h7 : q < 7
    · have hIndex : q - 1 < 6 := by omega
      have hPair := getPair 6 (-65492, 1005957120000) (fun i => values (i + 1)) hMiddle (q - 1) hIndex
      change values (q - 1 + 1) = _ at hPair
      rw [Nat.sub_add_cancel (by omega : 1 ≤ q)] at hPair
      have hm : m q = -65492 := congrArg Prod.fst hPair
      have hb : b q = 1005957120000 := congrArg Prod.snd hPair
      have hlo : (499 : ℝ) / 10000 ≤ Y q := by linarith only [hLower q hq (by omega)]
      have hLine := hLift q hq (499 / 10000) (7 / 24) ((-65492 : ℝ) / 100000) (1005957120000 / 6144000000000)
        (Or.inl ⟨hSingleton q h7, hlo, (hBox q hq).2.1⟩) (fun j _ hUpper hLow _ => negativeLine j hLow hUpper)
      simpa only [hm, hb, Int.cast_neg, Int.cast_ofNat] using hLine
    · have hIndex : q - 7 < 24 := by omega
      have hPair := getPair 24 (100000, -1536000000000) (fun i => values (i + 7)) hTail (q - 7) hIndex
      change values (q - 7 + 7) = _ at hPair
      rw [Nat.sub_add_cancel (by omega : 7 ≤ q)] at hPair
      have hm : m q = 100000 := congrArg Prod.fst hPair
      have hb : b q = -1536000000000 := congrArg Prod.snd hPair
      have hlo : if q = 0 then (0 : ℝ) ≤ 0 else 0 ≤ Y (q - 1) := by
        rw [ite_eq_right h0]
        exact (hBox (q - 1) (by omega)).1
      have hhi : if q + 1 = 31 then (7 : ℝ) / 24 ≤ 7 / 24 else Y (q + 1) ≤ 7 / 24 := by
        split
        · exact le_rfl
        · exact (hBox (q + 1) (by omega)).2.1
      have hLine := hLift q hq 0 (7 / 24) (100000 / 100000) ((-1536000000000 : ℝ) / 6144000000000)
        (Or.inr ⟨hlo, hhi⟩) (fun j _ hUpper hLow _ => positiveLine j hLow hUpper)
      simpa only [hm, hb, Int.cast_neg, Int.cast_ofNat] using hLine
theorem long_analytic_table_a_first_trial_defect_line_transfer (d : ℕ) (P : ℕ → ℕ) (hSingleton : ∀ q < 4, P (q + 1) = P q + 1)
        (h : ℝ) (hh : h ≤ 9 / 32) (Y U : ℕ → ℝ)
        (hBox : ∀ q < 20, 7 / 1000 ≤ Y q ∧ Y q ≤ h ∧ (q < 4 → Y q ≤ 1 / 16))
        (hLift : ∀ q < 20, ∀ lo hi s b : ℝ,
          ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
            ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
              (if q + 1 = 20 then h ≤ hi else Y (q + 1) ≤ hi))) →
          (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
            lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
            s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
              (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
          s * Y q + b ≤ U q) :
        (fun m b : ℕ → ℤ => ∀ q < 20, ((m q : ℝ) / 100000) * Y q +
          (b q : ℝ) / 6144000000000 ≤ U q)
          (fun q => (([157179, 157179, 157179, 157179, -15541, -15541, -15541, -15541, -15541, -15541, -15541, -15541, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000] : List ℤ)[q]?).getD 0)
          (fun q => (([164432455680, 164432455680, 164432455680, 164432455680, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000] : List ℤ)[q]?).getD 0) := by
      let m (q : ℕ) : ℤ := (([157179, 157179, 157179, 157179, -15541, -15541, -15541, -15541, -15541, -15541, -15541, -15541, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000] : List ℤ)[q]?).getD 0
      let b (q : ℕ) : ℤ := (([164432455680, 164432455680, 164432455680, 164432455680, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000] : List ℤ)[q]?).getD 0
      change ∀ q < 20, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q
      let residual (X : ℕ → ℤ) (k i : ℕ → ℕ) (slope intercept : ℤ) (t : ℕ) : ℤ :=
        let Z : ℤ := 61440000
        let M : ℤ := 100000
        let D : ℤ := 2 ^ k t
        let I : ℤ := 2 ^ i t
        let w (u : ℤ) := if k t = 0 then u else |D * u - Z|
        let Ltest (u : ℤ) := if k t = 0 then slope * u + intercept else
          D * (slope * u + intercept) -
            M * (((k t : ℤ) - 2) * D * u + 2 * max 0 (Z - D * u))
        let E (u : ℤ) := max 0 (I * w u - Z) +
          max 0 (I * Ltest u - M * min
            (I * (i t : ℤ) * w u) (Z + I * ((i t : ℤ) - 3) * w u))
        let DL := D * X t
        let DR := D * X (t + 1)
        let side := if k t = 0 then 0 else
          min (max 0 (2 * Z - 3 * DL) + max 0 (DR - Z))
            (max 0 (Z - DL) + max 0 (3 * DR - 4 * Z))
        E (X t) + E (X (t + 1)) + side
      have intervalLine (s : ℕ) (hs : 0 < s) (X : ℕ → ℤ) (k i : ℕ → ℕ)
          (slope intercept : ℤ)
          (hZero : ((List.range s).map (residual X k i slope intercept)).sum = 0)
          (lo hi : ℝ) (hLeft : (X 0 : ℝ) / 61440000 = lo)
          (hRight : (X s : ℝ) / 61440000 = hi) (hThirdEnd : hi ≤ 1 / 3)
          (n : ℕ) (hlo : lo ≤ (n : ℝ) / (2 : ℝ) ^ d)
          (hhi : (n : ℝ) / (2 : ℝ) ^ d ≤ hi) :
          ((slope : ℝ) / 100000) * ((n : ℝ) / (2 : ℝ) ^ d) +
            (intercept : ℝ) / 6144000000000 ≤
            (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * ((n : ℝ) / (2 : ℝ) ^ d) := by
        have hPower : 0 < (2 : ℝ) ^ d := by positivity
        have hScaled := (div_le_iff₀ hPower).mp (hhi.trans hThirdEnd)
        have hThirdR : (3 : ℝ) * (n : ℝ) ≤ (2 : ℝ) ^ d := by linarith
        have hThird : 3 * n ≤ 2 ^ d := by exact_mod_cast hThirdR
        have hCover := long_dyadic_defect_of_signed_profile_interval_cover s hs X k i slope intercept
          hZero d n
        have hLo : (X 0 : ℝ) / ((61440000 : ℤ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ d := by
          simpa only [Int.cast_ofNat, hLeft] using hlo
        have hHi : (n : ℝ) / (2 : ℝ) ^ d ≤ (X s : ℝ) / ((61440000 : ℤ) : ℝ) := by
          simpa only [Int.cast_ofNat, hRight] using hhi
        simpa only [Int.cast_ofNat] using hCover hThird hLo hHi
      let XA (t : ℕ) := (([430080, 480000, 1920000, 3840000] : List ℤ)[t]?).getD 0
      let kA (t : ℕ) := (([7, 0, 0] : List ℕ)[t]?).getD 0
      let iA (t : ℕ) := (([2, 5, 4] : List ℕ)[t]?).getD 0
      have hPieceA0 : residual XA kA iA (157179) (164432455680) 0 = 0 := by
        norm_num [residual, XA, kA, iA, abs, min_def, max_def]
      have hPieceA1 : residual XA kA iA (157179) (164432455680) 1 = 0 := by
        norm_num [residual, XA, kA, iA, abs, min_def, max_def]
      have hPieceA2 : residual XA kA iA (157179) (164432455680) 2 = 0 := by
        norm_num [residual, XA, kA, iA, abs, min_def, max_def]
      have hZeroA : ((List.range 3).map (residual XA kA iA (157179) (164432455680))).sum = 0 := by
        change residual XA kA iA (157179) (164432455680) 0 + (residual XA kA iA (157179) (164432455680) 1 + (residual XA kA iA (157179) (164432455680) 2 + (0))) = 0
        simp only [hPieceA0, hPieceA1, hPieceA2, add_zero]
      have hLineA := intervalLine 3 (by norm_num) XA kA iA (157179) (164432455680) hZeroA
        (7 / 1000) (1 / 16) (by norm_num [XA]) (by norm_num [XA]) (by norm_num)
      let XB (t : ℕ) := (([430080, 480000, 1920000, 15360000, 17280000] : List ℤ)[t]?).getD 0
      let kB (t : ℕ) := (([7, 0, 0, 0] : List ℕ)[t]?).getD 0
      let iB (t : ℕ) := (([2, 5, 2, 0] : List ℕ)[t]?).getD 0
      have hPieceB0 : residual XB kB iB (-15541) (238709760000) 0 = 0 := by
        norm_num [residual, XB, kB, iB, abs, min_def, max_def]
      have hPieceB1 : residual XB kB iB (-15541) (238709760000) 1 = 0 := by
        norm_num [residual, XB, kB, iB, abs, min_def, max_def]
      have hPieceB2 : residual XB kB iB (-15541) (238709760000) 2 = 0 := by
        norm_num [residual, XB, kB, iB, abs, min_def, max_def]
      have hPieceB3 : residual XB kB iB (-15541) (238709760000) 3 = 0 := by
        norm_num [residual, XB, kB, iB, abs, min_def, max_def]
      have hZeroB : ((List.range 4).map (residual XB kB iB (-15541) (238709760000))).sum = 0 := by
        change residual XB kB iB (-15541) (238709760000) 0 + (residual XB kB iB (-15541) (238709760000) 1 + (residual XB kB iB (-15541) (238709760000) 2 + (residual XB kB iB (-15541) (238709760000) 3 + (0)))) = 0
        simp only [hPieceB0, hPieceB1, hPieceB2, hPieceB3, add_zero]
      have hLineB := intervalLine 4 (by norm_num) XB kB iB (-15541) (238709760000) hZeroB
        (7 / 1000) (9 / 32) (by norm_num [XB]) (by norm_num [XB]) (by norm_num)
      let XE (t : ℕ) := (([0, 15360000, 17280000] : List ℤ)[t]?).getD 0
      let kE (t : ℕ) := (([0, 2] : List ℕ)[t]?).getD 0
      let iE (t : ℕ) := (([0, 1] : List ℕ)[t]?).getD 0
      have hPieceE0 : residual XE kE iE (100000) (-1536000000000) 0 = 0 := by
        norm_num [residual, XE, kE, iE, abs, min_def, max_def]
      have hPieceE1 : residual XE kE iE (100000) (-1536000000000) 1 = 0 := by
        norm_num [residual, XE, kE, iE, abs, min_def, max_def]
      have hZeroE : ((List.range 2).map (residual XE kE iE (100000) (-1536000000000))).sum = 0 := by
        change residual XE kE iE (100000) (-1536000000000) 0 + (residual XE kE iE (100000) (-1536000000000) 1 + (0)) = 0
        simp only [hPieceE0, hPieceE1, add_zero]
      have hLineE := intervalLine 2 (by norm_num) XE kE iE (100000) (-1536000000000) hZeroE
        (0) (9 / 32) (by norm_num [XE]) (by norm_num [XE]) (by norm_num)
      let row (q : ℕ) : ℤ × ℤ :=
        if q < 4 then (157179, 164432455680) else
          if q < 12 then (-15541, 238709760000) else (100000, -1536000000000)
      have hRows : (List.range 20).map (fun q => (m q, b q)) = (List.range 20).map row := by rfl
      intro q hq
      have hRow : (m q, b q) = row q := by
        simpa [List.getElem?_map, List.getElem?_range, hq] using
          congrArg (fun rows : List (ℤ × ℤ) => (rows[q]?).getD (0, 0)) hRows
      have hm : m q = (row q).1 := congrArg Prod.fst hRow
      have hb : b q = (row q).2 := congrArg Prod.snd hRow
      rw [hm, hb]
      by_cases hFirst : q < 4
      · have hA := hLift q hq (7 / 1000) (1 / 16)
          (((157179 : ℤ) : ℝ) / 100000) (((164432455680 : ℤ) : ℝ) / 6144000000000)
          (Or.inl ⟨hSingleton q hFirst, (hBox q hq).1, (hBox q hq).2.2 hFirst⟩)
          (fun n _ _ hlo hhi => hLineA n hlo hhi)
        simpa only [row, ite_eq_left hFirst] using hA
      · have hPrev : (7 : ℝ) / 1000 ≤ Y (q - 1) := (hBox (q - 1) (by omega)).1
        have hUpper : if q + 1 = 20 then h ≤ 9 / 32 else Y (q + 1) ≤ 9 / 32 := by
          by_cases hFinal : q + 1 = 20
          · simpa only [ite_eq_left hFinal] using hh
          · simpa only [ite_eq_right hFinal] using (hBox (q + 1) (by omega)).2.1.trans hh
        have hNonzero : q ≠ 0 := by omega
        by_cases hMiddle : q < 12
        · have hLower : if q = 0 then (7 : ℝ) / 1000 ≤ 0 else 7 / 1000 ≤ Y (q - 1) := by
            simpa only [ite_eq_right hNonzero] using hPrev
          have hB := hLift q hq (7 / 1000) (9 / 32)
            (((-15541 : ℤ) : ℝ) / 100000) (((238709760000 : ℤ) : ℝ) / 6144000000000)
            (Or.inr ⟨hLower, hUpper⟩) (fun n _ _ hlo hhi => hLineB n hlo hhi)
          simpa only [row, ite_eq_right hFirst, ite_eq_left hMiddle] using hB
        · have hLower : if q = 0 then (0 : ℝ) ≤ 0 else 0 ≤ Y (q - 1) := by
            simpa only [ite_eq_right hNonzero] using (show (0 : ℝ) ≤ 7 / 1000 by norm_num).trans hPrev
          have hE := hLift q hq 0 (9 / 32)
            (((100000 : ℤ) : ℝ) / 100000) (((-1536000000000 : ℤ) : ℝ) / 6144000000000)
            (Or.inr ⟨hLower, hUpper⟩) (fun n _ _ hlo hhi => hLineE n hlo hhi)
          simpa only [row, ite_eq_right hFirst, ite_eq_right hMiddle] using hE
theorem long_analytical_table_b_first_trial_compressed_score (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hY5 : 49 / 1000 ≤ Y 5)
        (hLine : ∀ q : ℕ, 5 ≤ q → q < 31 →
          (-64300 / 100000 : ℝ) * Y q + 987648000000 / 6144000000000 ≤ U q) :
        (fun (P K : ℕ → ℕ) (c : ℝ) =>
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
    change (∀ t < 24, S ≤ ((1 : ℝ) / 3 + 7) * h / 512 + ∑ q ∈ Finset.range 31,
      ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
        (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) → S ≤ (1 : ℝ) / 100
    intro hCuts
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
    let pairs : List (ℕ × ℕ) := [(0, 84952707840), (1, 32172940800), (3, 15648272640), (4, 71502342912), (5, 23514691200), 
      (12, 9429235200), (14, 18465038592), (19, 1347386040)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 4, 5, 12, 14, 19] at hIndex
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hIndex
      have ht : entry.1 < 24 := by omega
      exact ⟨(hCut entry.1 ht).1, hCuts entry.1 ht⟩
    let mix (f : ℕ → ℤ) : ℤ := (pairs.map (fun entry => (entry.2 : ℤ) * f entry.1)).sum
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
    let Wmix : ℤ := mix (fun t => (P (K t) : ℤ))
    let Vmix (q : ℕ) : ℤ := mix (fun t => rowV (block q) (K t) (P (K t)))
    let Tmix (q : ℕ) : ℤ := mix (fun t => rowT (block q) (K t) (P (K t)))
    let Qmix (q : ℕ) : ℤ := mix (fun t => rowQ (block q) (K t) (P (K t)))
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 84952707840), (1, 2, 32172940800), (3, 4, 15648272640), (4, 5, 71502342912), (5, 6, 23514691200), 
      (12, 13, 9429235200), (14, 15, 18465038592), (23, 32, 1347386040)]
    have hCutData :
        pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ :=
      (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    have hMixRows (f : ℕ → ℕ → ℤ) :
        mix (fun t => f (K t) (P (K t))) = mixRows f := by
      let rowValue : ℕ × ℕ × ℤ → ℤ := fun e => e.2.2 * f e.1 e.2.1
      have hSum := congrArg (fun rows : List (ℕ × ℕ × ℤ) => (rows.map rowValue).sum) hCutData
      change ((pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ)))).map rowValue).sum =
        mixRows f at hSum
      rw [List.map_map] at hSum
      exact hSum
    have hWmix : Wmix = 1153163531520 := by
      change mix (fun t => (P (K t) : ℤ)) = _
      rw [hMixRows (fun _ ell => (ell : ℤ))]
      norm_num [mixRows, cuts]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    have hMapMix :
        (List.range 31).map (fun q => (Vmix q, Tmix q, Qmix q)) =
          ((List.range 31).map block).map rowTriple := by
      rw [List.map_map]
      apply List.map_congr_left
      intro q _
      simp only [Vmix, Tmix, Qmix, Function.comp_apply, rowTriple, hMixRows]
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-5632086620160, 2136421647360, -84952707840), (8463213158400, -2651188700160, -149298589440), 
      (-24587460817920, 5971851325440, -149298589440), (136015892812800, -42658321305600, -211891680000)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(-33302799129600, -40384882137600, -569403394560), (849642393600, -105951628823040, -710491541760), 
      (-257175774535680, -111172782809088, -710491541760), (744752794705920, -348434268069888, -710491541760)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(308232686361600, -330293521958400, -710491541760), (453606407654400, -192581265676800, -710491541760), 
      (-216760241617920, -139917559541760, -710491541760), (981697439923200, -187692923658240, -710491541760)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(-97887060311040, -156701963658240, -833071599360), (140394549335040, -222203800304640, -833071599360), 
      (-1543116087152640, -374553477365760, -1110047178240), 
      (1642456165109760, -528659842056192, -1110047178240)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(807653592345600, -538377751296000, -1110047178240), 
      (1140887305958400, -695449590528000, -1110047178240), 
      (-153111094456320, -787979237455872, -1110047178240), 
      (2294787793858560, -1116232261208064, -1110047178240)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(458565791523840, -882158703089664, -1110047178240), 
      (1035796689607680, -1105322852874240, -1110047178240), 
      (-1425676688916480, -15176956354560, -1110047178240), 
      (1845061650432000, -68986165248000, -1153163531520)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192), 
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(1383796237824000, -94855977216000, -1153163531520), 
      (2601536927109120, -149355047761920, -1153163531520), 
      (1402246854328320, -215236835573760, -1153163531520), (2435481378570240, 0, -1153163531520)]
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
    have hRowData : (List.range 31).map (fun q => (Vmix q, Tmix q, Qmix q)) = results :=
      hMapMix.trans (by rw [hBlockData, hResults])
    let Vs : List ℤ := [-5632086620160, 8463213158400, -24587460817920, 136015892812800, -33302799129600, 849642393600, 
      -257175774535680, 744752794705920, 308232686361600, 453606407654400, -216760241617920, 981697439923200, 
      -97887060311040, 140394549335040, -1543116087152640, 1642456165109760, 807653592345600, 1140887305958400, 
      -153111094456320, 2294787793858560, 458565791523840, 1035796689607680, -1425676688916480, 
      1845061650432000, 1383796237824000, 2601536927109120, 1402246854328320, 2435481378570240, 
      3542518368829440, 3837728232898560, 9446715650211840]
    let Ts : List ℤ := [2136421647360, -2651188700160, 5971851325440, -42658321305600, -40384882137600, -105951628823040, 
      -111172782809088, -348434268069888, -330293521958400, -192581265676800, -139917559541760, 
      -187692923658240, -156701963658240, -222203800304640, -374553477365760, -528659842056192, 
      -538377751296000, -695449590528000, -787979237455872, -1116232261208064, -882158703089664, 
      -1105322852874240, -15176956354560, -68986165248000, -94855977216000, -149355047761920, -215236835573760, 
      0, 0, 0, 0]
    let Qs : List ℤ := [-84952707840, -149298589440, -149298589440, -211891680000, -569403394560, -710491541760, -710491541760, 
      -710491541760, -710491541760, -710491541760, -710491541760, -710491541760, -833071599360, -833071599360, 
      -1110047178240, -1110047178240, -1110047178240, -1110047178240, -1110047178240, -1110047178240, 
      -1110047178240, -1110047178240, -1110047178240, -1153163531520, -1153163531520, -1153163531520, 
      -1153163531520, -1153163531520, -1153163531520, -1153163531520, -1153163531520]
    let Ms : List ℤ := [0, 0, 0, 0, 0, -64300, -64300, -64300, -64300, -64300, -64300, -64300, -64300, -64300, -64300, -64300, 
      -64300, -64300, -64300, -64300, -64300, -64300, -64300, 0, 0, 0, 0, 0, 0, 0, 0]
    let Bs : List ℤ := [0, 0, 0, 0, 0, 987648000000, 987648000000, 987648000000, 987648000000, 987648000000, 987648000000, 
      987648000000, 987648000000, 987648000000, 987648000000, 987648000000, 987648000000, 987648000000, 
      987648000000, 987648000000, 987648000000, 987648000000, 987648000000, 0, 0, 0, 0, 0, 0, 0, 0]
    let V (i : ℕ) : ℤ := Vs[i]?.getD 0
    let T (i : ℕ) : ℤ := Ts[i]?.getD 0
    let Q (i : ℕ) : ℤ := Qs[i]?.getD 0
    let m (i : ℕ) : ℤ := Ms[i]?.getD 0
    let b (i : ℕ) : ℤ := Bs[i]?.getD 0
    let W : ℤ := 1153163531520
    let kappa : ℤ := 969349264595712000
    have hV : (List.range 31).map Vmix = (List.range 31).map V := by
      have hProjection := congrArg (List.map (fun row : ℤ × ℤ × ℤ => row.1)) hRowData
      rw [List.map_map] at hProjection
      change (List.range 31).map Vmix = results.map (fun row => row.1) at hProjection
      exact hProjection.trans (by rfl)
    have hT : (List.range 31).map Tmix = (List.range 31).map T := by
      have hProjection := congrArg (List.map (fun row : ℤ × ℤ × ℤ => row.2.1)) hRowData
      rw [List.map_map] at hProjection
      change (List.range 31).map Tmix = results.map (fun row => row.2.1) at hProjection
      exact hProjection.trans (by rfl)
    have hQMap : (List.range 31).map Qmix = (List.range 31).map Q := by
      have hProjection := congrArg (List.map (fun row : ℤ × ℤ × ℤ => row.2.2)) hRowData
      rw [List.map_map] at hProjection
      change (List.range 31).map Qmix = results.map (fun row => row.2.2) at hProjection
      exact hProjection.trans (by rfl)
    have hLookup {α : Type} (f g : ℕ → α) (fallback : α)
        (he : (List.range 31).map f = (List.range 31).map g) (i : ℕ) (hi : i < 31) : f i = g i := by
      simpa only [List.getElem?_map, List.getElem?_range, hi, ite_eq_left, Option.map_some,
        Option.getD_some] using
        congrArg (fun values : List α => (values[i]?).getD fallback) he
    let lineCoeff (i : ℕ) : ℤ × ℤ :=
      if 5 ≤ i ∧ i < 23 then (-64300, 987648000000) else (0, 0)
    have hLineMap : (List.range 31).map (fun i => (m i, b i)) =
        (List.range 31).map lineCoeff := by rfl
    have hU (i : ℕ) (hi : i < 31) :
        ((m i : ℝ) / 100000) * Y i + (b i : ℝ) / 6144000000000 ≤ U i := by
      have hCoeffs := hLookup _ _ (0, 0) hLineMap i hi
      have hm := congrArg Prod.fst hCoeffs
      have hb := congrArg Prod.snd hCoeffs
      change m i = (lineCoeff i).1 at hm
      change b i = (lineCoeff i).2 at hb
      rw [hm, hb]
      by_cases hActive : 5 ≤ i ∧ i < 23
      · simpa [lineCoeff, hActive] using hLine i hActive.1 hi
      · simpa [lineCoeff, hActive] using (hBounds i hi).2.2
    let values : List ℝ := [((1 : ℝ) / 3 + 7) * h / 512 - S] ++
      (List.range 31).map (fun q => Y q / (3 * (N q : ℝ) ^ 2)) ++
      (List.range 31).map (fun q => c * Y q / (N q : ℝ) ^ 2) ++
      (List.range 31).map (fun q => U q / (N q : ℝ))
    have hMixed := long_shared_mixed_aligned_score_integer_row 1 31 P p D g K
      hFirst hLast hMono hBlocks hG c h S Y U pairs hPositive hEach
    change 0 < Wmix ∧ (∀ q < 31, Qmix q ≤ 0) ∧
      0 ≤ (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x)
        ([Wmix] ++ (List.range 31).map Vmix ++ (List.range 31).map Tmix ++ (List.range 31).map Qmix)
        values).sum at hMixed
    have hEval :
        0 ≤ (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x)
          ([W] ++ (List.range 31).map V ++ (List.range 31).map T ++ (List.range 31).map Q)
          values).sum := by
      simpa only [hWmix, hV, hT, hQMap, W] using hMixed.2.2
    have hQ (q : ℕ) (hq : q < 31) : Q q ≤ 0 := by
      rw [← hLookup Qmix Q 0 hQMap q hq]
      exact hMixed.2.1 q hq
    have hFromFive : ∀ i : ℕ, 5 ≤ i → i < 31 → Y 5 ≤ Y i := by
      intro i
      induction i with
      | zero => omega
      | succ i ih =>
          intro hLower hUpper
          by_cases he : i + 1 = 5
          · rw [he]
          · exact (ih (by omega) (by omega)).trans (hY i hUpper)
    have hBox (i : ℕ) (hi : i < 31) :
        ((if i < 5 then (0 : ℤ) else 2940) : ℝ) / 60000 ≤ Y i ∧ Y i ≤ 20000 / 60000 := by
      refine ⟨?_, ?_⟩
      · by_cases hlt : i < 5
        · simpa [hlt] using (hBounds i hi).1
        · simp only [ite_eq_right hlt]
          have hLower := hY5.trans (hFromFive i (by omega) hi)
          linarith only [hLower]
      · linarith only [(hBounds i hi).2.1, hHigh]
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
    obtain ⟨hEnd0, hEnd1⟩ := long_analytical_table_b_first_trial_signed_endpoint_bounds Y hY hBox
    have hScore := long_exact_signed_endpoints_imply_interpolated_score_bound
      31 (by norm_num) N j hNj W 1 20 kappa 24 7392 32 10976 V T Q m b
      (by norm_num [W]) hQ (by norm_num [kappa]) Y U S h c theta hTheta0 hTheta1 hh hc
      ((hBounds 30 (by omega)).2.1) hU hEval hEnd0 hEnd1
    linarith only [hScore]
theorem long_analytic_table_a_first_trial_mixed_cut_row (S h c : ℝ) (Y U : ℕ → ℝ) :
        (fun (P p : ℕ → ℕ) (V T Q : ℕ → ℤ) =>
          (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) (N : ℕ → ℕ) =>
            (∀ t < 20, (∃ r ≤ 20, P r = 2 * P t) → S ≤ ((4 : ℝ) / 3 + 7) * h / 512 +
              ∑ q ∈ Finset.range 20, ((A (P t) (P q) - A (P t) (P (q + 1))) * Y q -
                (if t ≤ q then (1 : ℝ) else 0) * H q * U q)) →
            (0 : ℤ) < 11531520000000 ∧ (∀ q < 20, Q q ≤ 0) ∧
            0 ≤ (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x)
              ([11531520000000] ++ (List.range 20).map V ++ (List.range 20).map T ++ (List.range 20).map Q)
              ([((4 : ℝ) / 3 + 7) * h / 512 - S] ++
                (List.range 20).map (fun q => Y q / (3 * (N q : ℝ) ^ 2)) ++
                (List.range 20).map (fun q => c * Y q / (N q : ℝ) ^ 2) ++
                (List.range 20).map (fun q => U q / (N q : ℝ)))).sum)
            (fun l j => ((4 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
              (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
            (fun q => 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ))
            (fun q => p q * P (q + 1)))
          (fun q => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[q]?).getD 0)
          (fun q => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 6, 7, 8, 9, 5, 3, 1, 1, 1, 1] : List ℕ)[q]?).getD 0)
          (fun q => (([-62462876636160, 89367850091520, -236399019816960, 1451044833638400, 215007266073600, 1131279612503040, -1074687663329280, 8025937920000000, 3805401600000000, 1383782400000000, 3597834240000000, -369008640000000, 21033492480000000, 13837824000000000, 6918912000000000, 5535129600000000, 7380172800000000, 19188449280000000, 47233105920000000, 112178626560000000] : List ℤ)[q]?).getD 0)
          (fun q => (([8808720560640, -8808720560640, 35234882242560, -176174411212800, -134200485619200, -324496257845760, -209586852034560, -2093688140544000, -2079910020988800, -966085491571200, -1651694550105600, -2493123849216000, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[q]?).getD 0)
          (fun q => (([-7127159719680, -7127159719680, -7127159719680, -7127159719680, -8415115188480, -8415115188480, -8415115188480, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000] : List ℤ)[q]?).getD 0) := by
      let P (q : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[q]?).getD 0
      let p (q : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 6, 7, 8, 9, 5, 3, 1, 1, 1, 1] : List ℕ)[q]?).getD 0
      let k (q : ℕ) : ℕ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 3, 5, 6, 7, 8] : List ℕ)[q]?).getD 0
      let j (q : ℕ) : ℕ := (([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 384384, 274560, 205920, 160160, 128128, 192192, 240240, 360360, 180180, 90090, 45045] : List ℕ)[q]?).getD 0
      let g (q : ℕ) : ℕ := (([0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 20, 25, 32, 35, 40, 52, 80, 192, 448, 1024, 2304] : List ℕ)[q]?).getD 0
      let cuts : List (ℕ × ℕ) := [(0, 1), (1, 3), (2, 5), (3, 7), (4, 9), (5, 10), (6, 11), (7, 12), (8, 13), (9, 14), (10, 15), (12, 16), (16, 17), (17, 18), (18, 19), (19, 20)]
      let pairs : List (ℕ × ℕ) := [(0, 7127159719680), (4, 257591093760), (7, 389550601440)]
      let V (q : ℕ) : ℤ := (([-62462876636160, 89367850091520, -236399019816960, 1451044833638400, 215007266073600, 1131279612503040, -1074687663329280, 8025937920000000, 3805401600000000, 1383782400000000, 3597834240000000, -369008640000000, 21033492480000000, 13837824000000000, 6918912000000000, 5535129600000000, 7380172800000000, 19188449280000000, 47233105920000000, 112178626560000000] : List ℤ)[q]?).getD 0
      let T (q : ℕ) : ℤ := (([8808720560640, -8808720560640, 35234882242560, -176174411212800, -134200485619200, -324496257845760, -209586852034560, -2093688140544000, -2079910020988800, -966085491571200, -1651694550105600, -2493123849216000, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[q]?).getD 0
      let Q (q : ℕ) : ℤ := (([-7127159719680, -7127159719680, -7127159719680, -7127159719680, -8415115188480, -8415115188480, -8415115188480, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000] : List ℤ)[q]?).getD 0
      let N (q : ℕ) : ℕ := p q * P (q + 1)
      let A (l j : ℕ) : ℝ := ((4 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
      let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
      let X : List ℝ := [((4 : ℝ) / 3 + 7) * h / 512 - S] ++
        (List.range 20).map (fun q => Y q / (3 * (N q : ℝ) ^ 2)) ++
        (List.range 20).map (fun q => c * Y q / (N q : ℝ) ^ 2) ++
        (List.range 20).map (fun q => U q / (N q : ℝ))
      let dot (row : List ℤ) : ℝ :=
        (List.zipWith (fun (v : ℤ) (x : ℝ) => (v : ℝ) * x) row X).sum
      let cutScore (t : ℕ) : ℝ := ((4 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 20, ((A (P t) (P q) - A (P t) (P (q + 1))) * Y q -
          (if t ≤ q then (1 : ℝ) else 0) * H q * U q)
      change (∀ t < 20, (∃ r ≤ 20, P r = 2 * P t) → S ≤ cutScore t) →
        (0 : ℤ) < 11531520000000 ∧ (∀ q < 20, Q q ≤ 0) ∧
          0 ≤ dot ([11531520000000] ++ (List.range 20).map V ++ (List.range 20).map T ++ (List.range 20).map Q)
      intro hRaw
      have hGrid : P 0 = 1 ∧ P 20 = 512 ∧ StrictMonoOn P (Set.Icc 0 20) ∧
          (∀ q < 20, 1 ≤ p q ∧ p q ≤ 15 ∧ (p q = 8 → 2 ^ k q ≤ 2) ∧
            P q = p q * 2 ^ k q ∧ P (q + 1) = (p q + 1) * 2 ^ k q ∧
            p q * P (q + 1) * j q = 23063040) ∧
          (∀ s t : ℕ, (s, t) ∈ cuts → s < 20 ∧ t ≤ 20 ∧ P t = 2 * P s) :=
        long_analytic_table_a_twenty_block_aligned_grid
      obtain ⟨hFirst, hLast, hMono, hAligned, hDouble⟩ := hGrid
      let D (q : ℕ) : ℕ := 2 ^ k q
      have hBlocks : ∀ q < 20, 1 ≤ p q ∧ 1 ≤ D q ∧ P q = p q * D q ∧
          P (q + 1) = (p q + 1) * D q := by
        intro q hq
        obtain ⟨hp, _, _, hStart, hEnd, _⟩ := hAligned q hq
        exact ⟨hp, Nat.pow_pos (Nat.succ_pos 1), hStart, hEnd⟩
      have hG : ∀ q ≤ 20, g q = LongAudit.F (P q) (P q) :=
        long_analytic_table_a_twenty_one_knot_bit_sums
      have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
      have hSelected (t r : ℕ) (hm : (t, r) ∈ cuts) : t < 20 ∧ S ≤ cutScore t := by
        obtain ⟨ht, hr, hEq⟩ := hDouble t r hm
        exact ⟨ht, hRaw t ht ⟨r, hr, hEq⟩⟩
      have hCuts : ∀ entry ∈ pairs, entry.1 < 20 ∧ S ≤ cutScore entry.1 := by
        intro entry hEntry
        have he : entry = (0, 7127159719680) ∨ entry = (4, 257591093760) ∨
            entry = (7, 389550601440) := by simpa [pairs] using hEntry
        rcases he with rfl | rfl | rfl
        · exact hSelected 0 1 (by simp [cuts])
        · exact hSelected 4 9 (by simp [cuts])
        · exact hSelected 7 12 (by simp [cuts])
      let mix (f : ℕ → ℤ) : ℤ := (pairs.map (fun entry => (entry.2 : ℤ) * f entry.1)).sum
      let W (t : ℕ) : ℤ := P t
      let C1 (t q : ℕ) : ℤ := 4 * (P t : ℤ) * (N q : ℤ) + 6 * (P t : ℤ) *
        (((p q : ℤ) + 1) ^ 2 * (g q : ℤ) - (p q : ℤ) ^ 2 * (g (q + 1) : ℤ) -
          (N q : ℤ) * (if t ≤ q then (1 : ℤ) else 0))
      let C2 (t q : ℕ) : ℤ := 2 * ((p q : ℤ) ^ 2 * (g (q + 1) : ℤ) *
        ((min (P t) (2 * P t - P (q + 1)) : ℕ) : ℤ) -
        ((p q : ℤ) + 1) ^ 2 * (g q : ℤ) * ((min (P t) (2 * P t - P q) : ℕ) : ℤ))
      let C3 (t q : ℕ) : ℤ := -(P t : ℤ) * (if t ≤ q then (1 : ℤ) else 0)
      let mixedV (q : ℕ) := mix (fun t => C1 t q)
      let mixedT (q : ℕ) := mix (fun t => C2 t q)
      let mixedQ (q : ℕ) := mix (fun t => C3 t q)
      have hMixed : 0 < mix W ∧ (∀ q < 20, mixedQ q ≤ 0) ∧
          0 ≤ dot ([mix W] ++ (List.range 20).map mixedV ++
            (List.range 20).map mixedT ++ (List.range 20).map mixedQ) :=
        long_shared_mixed_aligned_score_integer_row 4 20 P p D g id
          hFirst hLast hMono hBlocks hG c h S Y U pairs hPositive hCuts
      have hW : mix W = 11531520000000 := by norm_num [mix, pairs, W, P]
      let mixedRow (q : ℕ) : ℤ × ℤ × ℤ := (mixedV q, mixedT q, mixedQ q)
      let denseRow (q : ℕ) : ℤ × ℤ × ℤ := (V q, T q, Q q)
      have hRows1 : ([0, 1, 2, 3, 4] : List ℕ).map mixedRow = [0, 1, 2, 3, 4].map denseRow := by
        norm_num [mixedRow, denseRow, mixedV, mixedT, mixedQ, mix, pairs, C1, C2, C3,
          N, P, p, g, V, T, Q, min_def, pow_two, List.cons.injEq, Prod.mk.injEq]
      have hRows2 : ([5, 6, 7, 8, 9] : List ℕ).map mixedRow = [5, 6, 7, 8, 9].map denseRow := by
        norm_num [mixedRow, denseRow, mixedV, mixedT, mixedQ, mix, pairs, C1, C2, C3,
          N, P, p, g, V, T, Q, min_def, pow_two, List.cons.injEq, Prod.mk.injEq]
      have hRows3 : ([10, 11, 12, 13, 14] : List ℕ).map mixedRow = [10, 11, 12, 13, 14].map denseRow := by
        norm_num [mixedRow, denseRow, mixedV, mixedT, mixedQ, mix, pairs, C1, C2, C3,
          N, P, p, g, V, T, Q, min_def, pow_two, List.cons.injEq, Prod.mk.injEq]
      have hRows4 : ([15, 16, 17, 18, 19] : List ℕ).map mixedRow = [15, 16, 17, 18, 19].map denseRow := by
        norm_num [mixedRow, denseRow, mixedV, mixedT, mixedQ, mix, pairs, C1, C2, C3,
          N, P, p, g, V, T, Q, min_def, pow_two, List.cons.injEq, Prod.mk.injEq]
      have hRows : (List.range 20).map mixedRow = (List.range 20).map denseRow := by
        have hRange : List.range 20 = [0, 1, 2, 3, 4] ++ [5, 6, 7, 8, 9] ++ [10, 11, 12, 13, 14] ++ [15, 16, 17, 18, 19] := by rfl
        simp only [hRange, List.map_append, hRows1, hRows2, hRows3, hRows4]
      have hAt (q : ℕ) (hq : q < 20) : mixedRow q = denseRow q := by
        simpa [List.getElem?_map, List.getElem?_range, hq] using
          congrArg (fun rows : List (ℤ × ℤ × ℤ) => (rows[q]?).getD (0, 0, 0)) hRows
      have hV : (List.range 20).map mixedV = (List.range 20).map V := by
        apply List.map_congr_left
        intro q hq
        exact congrArg (fun row : ℤ × ℤ × ℤ => row.1) (hAt q (List.mem_range.mp hq))
      have hT : (List.range 20).map mixedT = (List.range 20).map T := by
        apply List.map_congr_left
        intro q hq
        exact congrArg (fun row : ℤ × ℤ × ℤ => row.2.1) (hAt q (List.mem_range.mp hq))
      have hQ : (List.range 20).map mixedQ = (List.range 20).map Q := by
        apply List.map_congr_left
        intro q hq
        exact congrArg (fun row : ℤ × ℤ × ℤ => row.2.2) (hAt q (List.mem_range.mp hq))
      obtain ⟨hWpos, hQsign, hEval⟩ := hMixed
      rw [hW, hV, hT, hQ] at hEval
      refine ⟨hW ▸ hWpos, ?_, hEval⟩
      intro q hq
      have hqEq : mixedQ q = Q q := congrArg (fun row : ℤ × ℤ × ℤ => row.2.2) (hAt q hq)
      exact hqEq ▸ hQsign q hq
theorem long_analytical_table_g_first_trial_mixed_row_evaluation (S : ℝ) (Y U : ℕ → ℝ) :
      (fun P p K : ℕ → ℕ =>
        (fun (N : ℕ → ℕ) (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
          (∀ t < 24, S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
          ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
            (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) →
          (fun (W : ℤ) (V T Q : ℕ → ℤ) =>
            0 < W ∧ (∀ q < 31, Q q ≤ 0) ∧
              0 ≤ (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x)
                ([W] ++ (List.range 31).map V ++ (List.range 31).map T ++ (List.range 31).map Q)
                ([((4 : ℝ) / 3 + 7) * (7 / 24) / 512 - S] ++ (List.range 31).map (fun q => Y q / (3 * (N q : ℝ) ^ 2)) ++
          (List.range 31).map (fun q => (101 / 112 : ℝ) * Y q / (N q : ℝ) ^ 2) ++
          (List.range 31).map (fun q => U q / (N q : ℝ)))).sum)
            2000000
            (fun i => (([-6215384, 7725984, -56548032, 160000000, -60000000, 60000000, -368000000, 1392000000, 660000000,
          940000000, -192000000, 1920000000, 316000000, 804000000, -1344000000, 3648000000, 2400000000,
          3200000000, 1200000000, 5712000000, 2816000000, 4128000000, 192000000, 4160000000, 3840000000,
          6528000000, 5120000000, 5376000000, 8448000000, 8192000000, 19456000000] : List ℤ)[i]?).getD 0)
            (fun i => (([2297436, -7103628, -14841216, -43835520, -52054680, -99177864, -157807872, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[i]?).getD 0)
            (fun i => (([-851282, -1452056, -1452056, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
          -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
          -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
          -2000000, -2000000, -2000000] : List ℤ)[i]?).getD 0))
          (fun q => p q * P (q + 1))
          (fun l j => ((4 : ℝ) / 3 + (1 - 101 / 112 * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
          (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
          (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
        (fun i => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64,
          96, 128, 256, 512] : List ℕ)[i]?).getD 0)
        (fun i => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 2, 3, 1,
          1] : List ℕ)[i]?).getD 0)
        (fun i => (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0) := by
    let P (i : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64,
        96, 128, 256, 512] : List ℕ)[i]?).getD 0
    let p (i : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 2, 3, 1,
        1] : List ℕ)[i]?).getD 0
    let D (i : ℕ) : ℕ := (([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 32, 32, 128, 256] : List ℕ)[i]?).getD 0
    let K (i : ℕ) : ℕ := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0
    let g (i : ℕ) : ℕ := (([0, 1, 2, 4, 5, 7, 9, 12, 13, 15, 17, 20, 22, 25, 28, 32, 35, 40, 45, 52, 57, 64, 71, 80, 100, 128,
        156, 192, 304, 448, 1024, 2304] : List ℕ)[i]?).getD 0
    let Vs : List ℤ := [-6215384, 7725984, -56548032, 160000000, -60000000, 60000000, -368000000, 1392000000, 660000000,
        940000000, -192000000, 1920000000, 316000000, 804000000, -1344000000, 3648000000, 2400000000,
        3200000000, 1200000000, 5712000000, 2816000000, 4128000000, 192000000, 4160000000, 3840000000,
        6528000000, 5120000000, 5376000000, 8448000000, 8192000000, 19456000000]
    let Ts : List ℤ := [2297436, -7103628, -14841216, -43835520, -52054680, -99177864, -157807872, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    let Qs : List ℤ := [-851282, -1452056, -1452056, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
        -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
        -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
        -2000000, -2000000, -2000000]
    let V (i : ℕ) : ℤ := (Vs[i]?).getD 0
    let T (i : ℕ) : ℤ := (Ts[i]?).getD 0
    let Q (i : ℕ) : ℤ := (Qs[i]?).getD 0
    let N (q : ℕ) : ℕ := p q * P (q + 1)
    let A (l j : ℕ) : ℝ := ((4 : ℝ) / 3 + (1 - 101 / 112 * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    let X : List ℝ := [((4 : ℝ) / 3 + 7) * (7 / 24) / 512 - S] ++ (List.range 31).map (fun q => Y q / (3 * (N q : ℝ) ^ 2)) ++
        (List.range 31).map (fun q => (101 / 112 : ℝ) * Y q / (N q : ℝ) ^ 2) ++
        (List.range 31).map (fun q => U q / (N q : ℝ))
    let dot (w : ℤ) (v t q : ℕ → ℤ) : ℝ :=
      (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x)
        ([w] ++ (List.range 31).map v ++ (List.range 31).map t ++ (List.range 31).map q) X).sum
    change (∀ t < 24, S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
        ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
          (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) → 0 < (2000000 : ℤ) ∧ (∀ q < 31, Q q ≤ 0) ∧ 0 ≤ dot 2000000 V T Q
    intro hCut
    have hFirst : P 0 = 1 := long_table_b_g_shared_aligned_knots_scales_and_doubles.1
    have hLast : P 31 = 512 := long_table_b_g_shared_aligned_knots_scales_and_doubles.2.1
    have hMono : StrictMonoOn P (Set.Icc 0 31) := long_table_b_g_shared_aligned_knots_scales_and_doubles.2.2.1
    have hBlocks : ∀ q < 31, 1 ≤ p q ∧ 1 ≤ D q ∧ P q = p q * D q ∧ P (q + 1) = (p q + 1) * D q := by
      intro q hq
      obtain ⟨hp, _, hd, _, _, hStart, hEnd, _⟩ :=
        long_table_b_g_shared_aligned_knots_scales_and_doubles.2.2.2.1 q hq
      exact ⟨hp, hd, hStart, hEnd⟩
    have hIndex (t : ℕ) (ht : t < 24) : K t < 31 :=
      (long_table_b_g_shared_aligned_knots_scales_and_doubles.2.2.2.2 t ht).1
    have hG : ∀ i ≤ 31, g i = LongAudit.F (P i) (P i) := long_table_b_g_shared_knot_popcount_prefixes
    let pairs : List (ℕ × ℕ) := [(0, 851282), (1, 300387), (3, 136986)]
    let mix (f : ℕ → ℤ) : ℤ := (pairs.map (fun a => (a.2 : ℤ) * f a.1)).sum
    let W (t : ℕ) : ℤ := P (K t)
    let Inputs := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
    let input (q : ℕ) : Inputs := (q, p q, P q, P (q + 1), g q, g (q + 1))
    let c1 (k ell : ℕ) (u : Inputs) : ℤ :=
      let (q, p, _l, r, a, b) := u
      let N := p * r
      (4 : ℤ) * (ell : ℤ) * (N : ℤ) + 6 * (ell : ℤ) *
        (((p : ℤ) + 1) ^ 2 * (a : ℤ) - (p : ℤ) ^ 2 * (b : ℤ) - (N : ℤ) * (if k ≤ q then (1 : ℤ) else 0))
    let c2 (_k ell : ℕ) (u : Inputs) : ℤ :=
      let (_q, p, l, r, a, b) := u
      2 * ((p : ℤ) ^ 2 * (b : ℤ) * ((min ell (2 * ell - r) : ℕ) : ℤ) -
        ((p : ℤ) + 1) ^ 2 * (a : ℤ) * ((min ell (2 * ell - l) : ℕ) : ℤ))
    let c3 (k ell : ℕ) (u : Inputs) : ℤ := -(ell : ℤ) * (if k ≤ u.1 then (1 : ℤ) else 0)
    let vmix (q : ℕ) : ℤ := mix (fun t => c1 (K t) (P (K t)) (input q))
    let tmix (q : ℕ) : ℤ := mix (fun t => c2 (K t) (P (K t)) (input q))
    let qmix (q : ℕ) : ℤ := mix (fun t => c3 (K t) (P (K t)) (input q))
    have hMixed : 0 < mix W ∧ (∀ q < 31, qmix q ≤ 0) ∧ 0 ≤ dot (mix W) vmix tmix qmix := by
      refine long_shared_mixed_aligned_score_integer_row 4 31 P p D g K hFirst hLast hMono hBlocks hG
        (101 / 112) (7 / 24) S Y U pairs (by norm_num [pairs]) ?_
      intro entry hEntry
      have ht : entry.1 < 24 := by
        simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hEntry
        rcases hEntry with h | h | h <;> rw [h] <;> norm_num
      exact ⟨hIndex _ ht, by simpa only [Nat.cast_ofNat] using hCut _ ht⟩
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 851282), (1, 2, 300387), (3, 4, 136986)]
    let combine (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun a => a.2.2 * f a.1 a.2.1)).sum
    have hCutData : pairs.map (fun a => (K a.1, P (K a.1), (a.2 : ℤ))) = cuts := by rfl
    have hMixData (f : ℕ → ℕ → ℤ) : mix (fun t => f (K t) (P (K t))) = combine f := by
      let F (a : ℕ × ℕ × ℤ) : ℤ := a.2.2 * f a.1 a.2.1
      have h := congrArg (fun xs : List (ℕ × ℕ × ℤ) => (xs.map F).sum) hCutData
      rw [List.map_map] at h
      exact h
    let inputs : List Inputs := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5), (4, 5, 5, 6, 5, 7),
        (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13), (8, 9, 9, 10, 13, 15), (9, 10,
        10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22), (12, 13, 13, 14, 22, 25),
        (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35), (16, 9, 18, 20, 35,
        40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57), (20, 13, 26,
        28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100), (24,
        5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192), (27, 2, 64, 96, 192,
        304), (28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let cols : List (ℤ × ℤ × ℤ) := [(-6215384, 2297436, -851282), (7725984, -7103628, -1452056), (-56548032, -14841216, -1452056),
        (160000000, -43835520, -2000000), (-60000000, -52054680, -2000000), (60000000, -99177864,
        -2000000), (-368000000, -157807872, -2000000), (1392000000, 0, -2000000), (660000000, 0,
        -2000000), (940000000, 0, -2000000), (-192000000, 0, -2000000), (1920000000, 0, -2000000),
        (316000000, 0, -2000000), (804000000, 0, -2000000), (-1344000000, 0, -2000000), (3648000000, 0,
        -2000000), (2400000000, 0, -2000000), (3200000000, 0, -2000000), (1200000000, 0, -2000000),
        (5712000000, 0, -2000000), (2816000000, 0, -2000000), (4128000000, 0, -2000000), (192000000, 0,
        -2000000), (4160000000, 0, -2000000), (3840000000, 0, -2000000), (6528000000, 0, -2000000),
        (5120000000, 0, -2000000), (5376000000, 0, -2000000), (8448000000, 0, -2000000), (8192000000, 0,
        -2000000), (19456000000, 0, -2000000)]
    let encoded (u : Inputs) : ℤ × ℤ × ℤ :=
      (combine (fun k ell => c1 k ell u), combine (fun k ell => c2 k ell u), combine (fun k ell => c3 k ell u))
    let mixed (q : ℕ) : ℤ × ℤ × ℤ := (vmix q, tmix q, qmix q)
    have hInputs : (List.range 31).map input = inputs := by rfl
    have hEncoded : inputs.map encoded = cols := by rfl
    have hColumns : (List.range 31).map mixed = cols := by
      calc
        _ = (List.range 31).map (encoded ∘ input) := by
          apply List.map_congr_left
          intro q _
          dsimp only [mixed, vmix, tmix, qmix, Function.comp_apply, encoded]
          rw [hMixData (fun k ell => c1 k ell (input q)), hMixData (fun k ell => c2 k ell (input q)),
            hMixData (fun k ell => c3 k ell (input q))]
        _ = inputs.map encoded := by rw [← List.map_map, hInputs]
        _ = cols := hEncoded
    have mapped (proj : ℤ × ℤ × ℤ → ℤ) :
        (List.range 31).map (fun q => proj (mixed q)) = cols.map proj := by
      change (List.range 31).map (proj ∘ mixed) = cols.map proj
      rw [← List.map_map, hColumns]
    have hVMap : (List.range 31).map vmix = (List.range 31).map V := by
      calc
        _ = cols.map (fun col => col.1) := mapped _
        _ = Vs := by rfl
        _ = _ := by rfl
    have hTMap : (List.range 31).map tmix = (List.range 31).map T := by
      calc
        _ = cols.map (fun col => col.2.1) := mapped _
        _ = Ts := by rfl
        _ = _ := by rfl
    have hQMap : (List.range 31).map qmix = (List.range 31).map Q := by
      calc
        _ = cols.map (fun col => col.2.2) := mapped _
        _ = Qs := by rfl
        _ = _ := by rfl
    have hW : mix W = 2000000 := by
      change mix (fun t => (P (K t) : ℤ)) = 2000000
      exact (hMixData (fun _ ell => (ell : ℤ))).trans (by norm_num [combine, cuts])
    refine ⟨hW ▸ hMixed.1, ?_, ?_⟩
    · intro q hq
      have hAt : qmix q = Q q := by
        simpa only [List.getElem?_map, List.getElem?_range, hq, ite_true, Option.map_some, Option.getD_some] using
          congrArg (fun xs : List ℤ => (xs[q]?).getD 0) hQMap
      exact hAt ▸ hMixed.2.1 q hq
    · have hNonneg := hMixed.2.2
      dsimp only [dot] at hNonneg ⊢
      rw [hW, hVMap, hTMap, hQMap] at hNonneg
      exact hNonneg
theorem long_analytical_table_b_tail_of_remaining_ordered_trials :
        (fun (P K : ℕ → ℕ) (t v : ℕ → ℤ) =>
          (fun (shift : ℤ → ℤ → ℕ → ℤ × ℤ → ℤ × ℤ) (A : ℝ → ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
            (fun trial : ℕ → ℕ → ℤ × ℤ =>
              (∀ (h : ℝ) (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ),
                1 / 4 ≤ h → h ≤ 1 / 3 →
                (∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q) →
                (∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1)) →
                (∀ q < 31, ∀ lo hi s b : ℝ,
                  ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
                    ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
                      (if q + 1 = 31 then h ≤ hi else Y (q + 1) ≤ hi))) →
                  (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
                    lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
                    s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
                      (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
                  s * Y q + b ≤ U q) →
                (∀ k < 24, S ≤ ((1 : ℝ) / 3 + 7) * h / 512 + ∑ q ∈ Finset.range 31,
                  ((A h (P (K k)) (P q) - A h (P (K k)) (P (q + 1))) * Y q -
                    (if K k ≤ q then (1 : ℝ) else 0) * H q * U q)) →
                ∀ j : ℕ, 1 ≤ j → j ≤ 30 →
                  (∀ i < 31, ((trial j i).1 : ℝ) / 60000 ≤ Y i ∧
                    Y i ≤ ((trial j i).2 : ℝ) / 60000) → S ≤ 1 / 100) →
              LongTargets.B_tail)
              (fun j i => shift (t j) (v j) i
                ((List.range j).foldl (fun box k => shift (-t k) (v k) i box) (0, 20000))))
            (fun s w i box =>
              (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
               if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2))
            (fun h l j => ((1 : ℝ) / 3 +
              (1 - (2 / 3 + (128 / 33) * (h - 1 / 4)) * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
              (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
            (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
          (fun i => ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56,
            64, 96, 128, 256, 512] : List ℕ)[i]?.getD 0)
          (fun i => ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?.getD 0)
          (fun i => ([6, 8, 10, 14, 17, -24, -18, 4, -28, -26, -24, -20, -16, 19, 8, 22, 9, 12, -12, -17, 6, -19, -23,
            -26, -20, 21, 17, 13, 9, -24, 0] : List ℤ)[i]?.getD 0)
          (fun i => ([2940, 3960, 4050, 5874, 8676, 2580, 1302, 1026, 8934, 6708, 5136, 2862, 1332, 8994, 3036, 10200,
            2838, 3102, 624, 2574, 1092, 3300, 3618, 8394, 3624, 6618, 4482, 2160, 1524, 8406, 0] : List ℤ)[i]?.getD 0) := by
    let P (i : ℕ) : ℕ := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64,
      96, 128, 256, 512] : List ℕ)[i]?.getD 0
    let p (i : ℕ) : ℕ := ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 8, 9, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 2, 3, 1, 1] : List ℕ)[i]?.getD 0
    let D (i : ℕ) : ℕ := ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 8, 8, 8, 8, 32, 32, 128, 256] : List ℕ)[i]?.getD 0
    let E (i : ℕ) : ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 5, 5, 7, 8] : List ℕ)[i]?.getD 0
    let K (i : ℕ) : ℕ := ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?.getD 0
    let R (i : ℕ) : ℕ := ([1, 3, 5, 7, 9, 11, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ)[i]?.getD 0
    let t (i : ℕ) : ℤ := ([6, 8, 10, 14, 17, -24, -18, 4, -28, -26, -24, -20, -16, 19, 8, 22, 9, 12, -12, -17, 6, -19, -23, -26,
      -20, 21, 17, 13, 9, -24, 0] : List ℤ)[i]?.getD 0
    let v (i : ℕ) : ℤ := ([2940, 3960, 4050, 5874, 8676, 2580, 1302, 1026, 8934, 6708, 5136, 2862, 1332, 8994, 3036, 10200, 2838,
      3102, 624, 2574, 1092, 3300, 3618, 8394, 3624, 6618, 4482, 2160, 1524, 8406, 0] : List ℤ)[i]?.getD 0
    let shift (s w : ℤ) (i : ℕ) (box : ℤ × ℤ) : ℤ × ℤ :=
      (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
       if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2)
    let before (j i : ℕ) : ℤ × ℤ :=
      (List.range j).foldl (fun box k => shift (-t k) (v k) i box) (0, 20000)
    let trial (j i : ℕ) : ℤ × ℤ := shift (t j) (v j) i (before j i)
    let c (h : ℝ) : ℝ := 2 / 3 + (128 / 33) * (h - 1 / 4)
    let A (h : ℝ) (l j : ℕ) : ℝ :=
      ((1 : ℝ) / 3 + (1 - c h * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    intro hRest
    obtain ⟨hFirst, hLast, hMono, hBlock, hCut⟩ := long_table_b_g_shared_aligned_knots_scales_and_doubles
    change P 0 = 1 at hFirst
    change P 31 = 512 at hLast
    change StrictMonoOn P (Set.Icc 0 31) at hMono
    have hAligned (q : ℕ) (hq : q < 31) :
        ∃ i k : ℕ, 1 ≤ i ∧ i ≤ 15 ∧ (i = 8 → 2 ^ k ≤ 2) ∧
          P q = i * 2 ^ k ∧ P (q + 1) = (i + 1) * 2 ^ k := by
      obtain ⟨hp1, hp15, _, hPow, hEight, hStart, hEnd, _⟩ := hBlock q hq
      change D q = 2 ^ E q at hPow
      change p q = 8 → D q ≤ 2 at hEight
      change P q = p q * D q at hStart
      change P (q + 1) = (p q + 1) * D q at hEnd
      refine ⟨p q, E q, hp1, hp15, ?_, ?_, ?_⟩
      · intro he
        rw [← hPow]
        exact hEight he
      · rw [← hPow]
        exact hStart
      · rw [← hPow]
        exact hEnd
    have hCap (h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hc0 : 0 ≤ c h) (hc1 : c h ≤ 1) : LongAudit.Cap ((1 : ℝ) / 3) h (c h) (1 / 100) := by
      apply long_shared_cap_of_ordered_aggregate_cut_bounds 1 31 P
        hFirst hLast hMono hAligned h (c h) (1 / 100) hHigh hc0 hc1
      intro d S Y U hBounds hY hLift hRaw
      have hCuts (k : ℕ) (hk : k < 24) : S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
          ∑ q ∈ Finset.range 31, ((A h (P (K k)) (P q) - A h (P (K k)) (P (q + 1))) * Y q -
            (if K k ≤ q then (1 : ℝ) else 0) * H q * U q) := by
        obtain ⟨hLeft, hRight, hDouble⟩ := hCut k hk
        exact hRaw (K k) hLeft ⟨R k, hRight, hDouble⟩
      let Holds (F : ℕ → ℤ × ℤ) : Prop :=
        ∀ i < 31, ((F i).1 : ℝ) / 60000 ≤ Y i ∧ Y i ≤ ((F i).2 : ℝ) / 60000
      have hInitial : Holds (fun _ => (0, 20000)) := by
        intro i hi
        change (0 : ℝ) / 60000 ≤ Y i ∧ Y i ≤ (20000 : ℝ) / 60000
        refine ⟨?_, ?_⟩
        · simpa only [zero_div] using (hBounds i hi).1
        · linarith only [(hBounds i hi).2.1, hHigh]
      have hFirstTrial (hTrial : Holds (trial 0)) : S ≤ (1 : ℝ) / 100 := by
        have hY5 := (hTrial 5 (by omega)).1
        change (2940 : ℝ) / 60000 ≤ Y 5 at hY5
        have hThreshold : (49 : ℝ) / 1000 ≤ Y 5 := by linarith only [hY5]
        have hFromFive : ∀ i : ℕ, 5 ≤ i → i < 31 → Y 5 ≤ Y i := by
          intro i
          induction i with
          | zero => omega
          | succ i ih =>
              intro hiLower hiUpper
              by_cases he : i + 1 = 5
              · rw [he]
              · exact (ih (by omega) (by omega)).trans (hY i hiUpper)
        have hLine (q : ℕ) (hqLower : 5 ≤ q) (hqUpper : q < 31) :
            (-64300 / 100000 : ℝ) * Y q + 987648000000 / 6144000000000 ≤ U q := by
          apply hLift q hqUpper (49 / 1000) (1 / 3) (-64300 / 100000) (987648000000 / 6144000000000)
          · by_cases he : q = 5
            · subst q
              exact Or.inl ⟨by rfl, hThreshold, (hBounds 5 (by omega)).2.1.trans hHigh⟩
            · refine Or.inr ⟨?_, ?_⟩
              · rw [ite_eq_right (show q ≠ 0 by omega)]
                exact hThreshold.trans (hFromFive (q - 1) (by omega) (by omega))
              · by_cases hFinal : q + 1 = 31
                · simpa only [ite_eq_left hFinal] using hHigh
                · simpa only [ite_eq_right hFinal] using (hBounds (q + 1) (by omega)).2.1.trans hHigh
          · intro k _ _ hlo hhi
            exact long_analytical_table_b_first_trial_defect_line_transfer.1 d k hlo hhi
        exact long_analytical_table_b_first_trial_compressed_score
          Y U S h hLow hHigh hBounds hY hThreshold hLine hCuts
      have hFinalTrial : trial 30 = before 30 := by
        funext i
        change shift (t 30) (v 30) i (before 30 i) = before 30 i
        have ht : t 30 = 0 := by rfl
        rw [ht]
        have hShiftZero (w : ℤ) (box : ℤ × ℤ) : shift 0 w i box = box := by
          rcases box with ⟨lo, hi⟩
          simp [shift]
        exact hShiftZero (v 30) (before 30 i)
      have hChain : Holds (fun _ => (0, 20000)) →
          (∀ j < 30, Holds (trial j) → S ≤ (1 : ℝ) / 100) →
          (Holds (before 30) → S ≤ (1 : ℝ) / 100) → S ≤ (1 : ℝ) / 100 :=
        long_signed_threshold_chain_propagation 31 30 60000 (by norm_num) S (1 / 100)
          Y hY (fun _ => 0) (fun _ => 20000) t v
      refine hChain hInitial ?_ ?_
      · intro j hj hTrial
        by_cases hjZero : j = 0
        · subst j
          exact hFirstTrial hTrial
        · exact hRest h d S Y U hLow hHigh hBounds hY hLift hCuts j (by omega) (by omega) hTrial
      · intro hFinal
        apply hRest h d S Y U hLow hHigh hBounds hY hLift hCuts 30 (by omega) (by omega)
        change Holds (trial 30)
        rw [hFinalTrial]
        exact hFinal
    change LongTargets.B_tail
    intro u huLow huHigh
    let h : ℝ := max u (1 / 4)
    have hCoefficient := (long_dyadic_boundary_affine_coefficient_above_five_twentyfourths
      LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl)).2 u u huLow.le le_rfl huHigh
    change (1 : ℝ) / 4 ≤ h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧ (2 : ℝ) / 3 ≤ c h ∧ c h ≤ 98 / 99 ∧
      ∀ d m : ℕ, (m : ℝ) ≤ (1 - u) * (2 : ℝ) ^ d → c h * (m : ℝ) ≤ (LongAudit.B d m : ℝ)
      at hCoefficient
    obtain ⟨hLow, hHigh, hu, hcLow, hcHigh, hRatio⟩ := hCoefficient
    have hc0 : 0 ≤ c h := by linarith only [hcLow]
    have hc1 : c h ≤ 1 := by linarith only [hcHigh]
    exact ⟨h, c h, hu, hHigh, hc0, hc1, hRatio, hCap h hLow hHigh hc0 hc1⟩
theorem long_analytical_table_g_first_trial_score_bound (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ)
      (hRange : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ 7 / 24 ∧ 0 ≤ U q)
      (hMono : ∀ i : ℕ, i + 1 < 31 → Y i ≤ Y (i + 1))
      (hBox : ∀ q < 31, ((if q < 1 then (0 : ℤ) else 2994 : ℤ) : ℝ) / 60000 ≤ Y q ∧
        Y q ≤ (17500 : ℝ) / 60000) :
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
            (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) → S ≤ (11 : ℝ) / 400)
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
    let K (i : ℕ) : ℕ := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0
    let J (i : ℕ) : ℕ := (([11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 209664, 174720, 147840,
        126720, 109824, 96096, 160160, 128128, 104832, 87360, 73920, 63360, 54912, 48048, 144144, 96096,
        68640, 51480, 120120, 60060, 90090, 45045] : List ℕ)[i]?).getD 0
    let N (q : ℕ) : ℕ := p q * P (q + 1)
    let A (l j : ℕ) : ℝ := ((4 : ℝ) / 3 + (1 - 101 / 112 * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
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
          (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) → S ≤ (11 : ℝ) / 400
    intro hLift hCut
    let V (i : ℕ) : ℤ := (([-6215384, 7725984, -56548032, 160000000, -60000000, 60000000, -368000000, 1392000000, 660000000,
        940000000, -192000000, 1920000000, 316000000, 804000000, -1344000000, 3648000000, 2400000000,
        3200000000, 1200000000, 5712000000, 2816000000, 4128000000, 192000000, 4160000000, 3840000000,
        6528000000, 5120000000, 5376000000, 8448000000, 8192000000, 19456000000] : List ℤ)[i]?).getD 0
    let T (i : ℕ) : ℤ := (([2297436, -7103628, -14841216, -43835520, -52054680, -99177864, -157807872, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℤ)[i]?).getD 0
    let Q (i : ℕ) : ℤ := (([-851282, -1452056, -1452056, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
        -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
        -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000, -2000000,
        -2000000, -2000000, -2000000] : List ℤ)[i]?).getD 0
    let m (i : ℕ) : ℤ := (([0, -65492, -65492, -65492, -65492, -65492, -65492, 100000, 100000, 100000, 100000, 100000, 100000,
        100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000,
        100000, 100000, 100000, 100000, 100000, 100000] : List ℤ)[i]?).getD 0
    let b (i : ℕ) : ℤ := (([0, 1005957120000, 1005957120000, 1005957120000, 1005957120000, 1005957120000, 1005957120000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000] : List ℤ)[i]?).getD 0
    have hSingleton : ∀ q < 7, P (q + 1) = P q + 1 := by
      have hSteps : (List.range 7).map (fun q => P (q + 1)) = (List.range 7).map (fun q => P q + 1) := by rfl
      intro q hq
      simpa [List.getElem?_map, List.getElem?_range, hq] using
        congrArg (fun xs : List ℕ => (xs[q]?).getD 0) hSteps
    have hLower : ∀ q < 31, 1 ≤ q → (2994 : ℝ) / 60000 ≤ Y q := by
      intro q hq hq1
      have hn : ¬ q < 1 := by omega
      simpa only [ite_eq_right hn, Int.cast_ofNat] using (hBox q hq).1
    have hU : ∀ i < 31, (m i : ℝ) / 100000 * Y i + (b i : ℝ) / 6144000000000 ≤ U i :=
      long_analytical_table_g_first_trial_averaged_defect_lines d P hSingleton Y U hRange hLower hLift
    have hNJ (i : ℕ) (hi : i < 31) : N i * J i = 23063040 :=
      (long_table_b_g_shared_aligned_knots_scales_and_doubles.2.2.2.1 i hi).2.2.2.2.2.2.2
    obtain ⟨hW, hQ, hMixed⟩ := long_analytical_table_g_first_trial_mixed_row_evaluation S Y U hCut
    have hEnd := long_analytical_table_g_first_trial_signed_endpoint_bound Y hMono hBox
    have hh : (7 : ℝ) / 24 = (1 - 0) * (((28 : ℤ) : ℝ) / 96) + 0 * (((28 : ℤ) : ℝ) / 96) := by norm_num
    have hc : (101 : ℝ) / 112 = (1 - 0) * (((9999 : ℤ) : ℝ) / 11088) + 0 * (((9999 : ℤ) : ℝ) / 11088) := by norm_num
    have hLast : Y (31 - 1) ≤ (7 : ℝ) / 24 := (hRange 30 (by omega)).2.1
    have hScore := long_exact_signed_endpoints_imply_interpolated_score_bound
      31 (by norm_num) N J hNJ 2000000 4 55 0 28 9999 28 9999 V T Q m b
      hW hQ (by norm_num) Y U S (7 / 24) (101 / 112) 0 (by norm_num) (by norm_num) hh hc
      hLast hU (by simpa only [Int.cast_ofNat] using hMixed) hEnd hEnd
    linarith only [hScore]
theorem long_analytic_table_a_region_zero_first_trial_score_bound (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
        (hc : c = 2 / 3 + (128 / 33 : ℝ) * (h - 1 / 4))
        (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ) :
        (fun P : ℕ → ℕ =>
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
            Y 3 ≤ 1 / 16 → 7 / 1000 ≤ Y 0 → S ≤ 67 / 2000)
            (fun l j => ((4 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
              (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
            (fun q => 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
          (fun q => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[q]?).getD 0) := by
      let P (q : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[q]?).getD 0
      let p (q : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 6, 7, 8, 9, 5, 3, 1, 1, 1, 1] : List ℕ)[q]?).getD 0
      let N (q : ℕ) : ℕ := p q * P (q + 1)
      intro hData hY hLift hRaw hThree hZero
      have hOrdered (a b : ℕ) (hab : a ≤ b) (hb : b < 20) : Y a ≤ Y b := by
        induction b with
        | zero =>
          have ha : a = 0 := by omega
          simp only [ha, le_rfl]
        | succ b ih =>
          rcases lt_or_eq_of_le hab with hlt | he
          · exact (ih (Nat.le_of_lt_succ hlt) (by omega)).trans (hY b hb)
          · simp only [he, le_rfl]
      have hLower (q : ℕ) (hq : q < 20) : (7 : ℝ) / 1000 ≤ Y q :=
        hZero.trans (hOrdered 0 q (Nat.zero_le q) hq)
      have hSmall (q : ℕ) (hq : q < 4) : Y q ≤ (1 : ℝ) / 16 :=
        (hOrdered q 3 (by omega) (by norm_num)).trans hThree
      have hBox : ∀ i < 20, (420 : ℝ) / 60000 ≤ Y i ∧
          Y i ≤ ((if i < 4 then (3750 : ℤ) else 16875) : ℝ) / 60000 := by
        intro i hi
        constructor
        · calc
            (420 : ℝ) / 60000 = 7 / 1000 := by norm_num
            _ ≤ Y i := hLower i hi
        · by_cases hf : i < 4
          · rw [ite_eq_left hf]
            calc
              Y i ≤ 1 / 16 := hSmall i hf
              _ = ((3750 : ℤ) : ℝ) / 60000 := by norm_num
          · rw [ite_eq_right hf]
            calc
              Y i ≤ 9 / 32 := (hData i hi).2.1.trans hh1
              _ = ((16875 : ℤ) : ℝ) / 60000 := by norm_num
      have hSingleton : ∀ q < 4, P (q + 1) = P q + 1 := by
        have hPrefix : (List.range 4).map (fun q => P (q + 1)) =
            (List.range 4).map (fun q => P q + 1) := by rfl
        intro q hq
        simpa [List.getElem?_map, List.getElem?_range, hq] using
          congrArg (fun values : List ℕ => (values[q]?).getD 0) hPrefix
      have hTransferBox : ∀ q < 20, 7 / 1000 ≤ Y q ∧ Y q ≤ h ∧
          (q < 4 → Y q ≤ 1 / 16) :=
        fun q hq => ⟨hLower q hq, (hData q hq).2.1, hSmall q⟩
      let W : ℤ := 11531520000000
      let kappa : ℤ := 15165101952000000000
      let Vs : List ℤ := [-62462876636160, 89367850091520, -236399019816960, 1451044833638400, 215007266073600, 1131279612503040, -1074687663329280, 8025937920000000, 3805401600000000, 1383782400000000, 3597834240000000, -369008640000000, 21033492480000000, 13837824000000000, 6918912000000000, 5535129600000000, 7380172800000000, 19188449280000000, 47233105920000000, 112178626560000000]
      let Ts : List ℤ := [8808720560640, -8808720560640, 35234882242560, -176174411212800, -134200485619200, -324496257845760, -209586852034560, -2093688140544000, -2079910020988800, -966085491571200, -1651694550105600, -2493123849216000, 0, 0, 0, 0, 0, 0, 0, 0]
      let Qs : List ℤ := [-7127159719680, -7127159719680, -7127159719680, -7127159719680, -8415115188480, -8415115188480, -8415115188480, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000]
      let Ms : List ℤ := [157179, 157179, 157179, 157179, -15541, -15541, -15541, -15541, -15541, -15541, -15541, -15541, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000]
      let Bs : List ℤ := [164432455680, 164432455680, 164432455680, 164432455680, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000]
      let Js : List ℕ := [11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 384384, 274560, 205920, 160160, 128128, 192192, 240240, 360360, 180180, 90090, 45045]
      let V (i : ℕ) := (Vs[i]?).getD 0
      let T (i : ℕ) := (Ts[i]?).getD 0
      let Q (i : ℕ) := (Qs[i]?).getD 0
      let m (i : ℕ) := (Ms[i]?).getD 0
      let b (i : ℕ) := (Bs[i]?).getD 0
      let j (i : ℕ) := (Js[i]?).getD 0
      let A : ℕ := 11088 * 23063040 ^ 2 * 10000000
      let B : ℕ := 60000
      let Cfix (H : ℤ) : ℤ :=
        W * (23998004110080000000000000 * (4 + 21) * H - 1769324847027978240000000000 * 67) +
          3686093431308288000000 * kappa * H + 24972948000 * ((List.range 20).map (fun i => Q i * (j i : ℤ) * b i)).sum
      let endpointCoeff (C : ℤ) (i : ℕ) : ℤ :=
        10000000 * (3696 * V i + C * T i) * (j i : ℤ) ^ 2 + 25572298752000 * (j i : ℤ) * Q i * m i -
          (if i = 20 - 1 then 5897749490093260800 * kappa else 0)
      have hU : ∀ i < 20, ((m i : ℝ) / 100000) * Y i +
          (b i : ℝ) / 6144000000000 ≤ U i :=
        long_analytic_table_a_first_trial_defect_line_transfer d P hSingleton h hh1 Y U hTransferBox hLift
      have hNj : ∀ q < 20, N q * j q = 23063040 := by
        intro q hq
        have hAligned := long_analytic_table_a_twenty_block_aligned_grid.2.2.2.1 q hq
        exact hAligned.2.2.2.2.2
      have hMixed : 0 < W ∧ (∀ q < 20, Q q ≤ 0) ∧
          0 ≤ (List.zipWith (fun (v : ℤ) (x : ℝ) => (v : ℝ) * x)
            ([W] ++ (List.range 20).map V ++ (List.range 20).map T ++ (List.range 20).map Q)
            ([((4 : ℝ) / 3 + 7) * h / 512 - S] ++
              (List.range 20).map (fun q => Y q / (3 * (N q : ℝ) ^ 2)) ++
              (List.range 20).map (fun q => c * Y q / (N q : ℝ) ^ 2) ++
              (List.range 20).map (fun q => U q / (N q : ℝ)))).sum :=
        long_analytic_table_a_first_trial_mixed_cut_row S h c Y U hRaw
      obtain ⟨hW, hQ, hEval⟩ := hMixed
      have hEndpoints :
          (Cfix 24 : ℝ) / ((A : ℝ) * (B : ℝ)) +
            (∑ i ∈ Finset.range 20, (endpointCoeff 7392 i : ℝ) / (A : ℝ) * Y i) ≤ 0 ∧
          (Cfix 27 : ℝ) / ((A : ℝ) * (B : ℝ)) +
            (∑ i ∈ Finset.range 20, (endpointCoeff 8736 i : ℝ) / (A : ℝ) * Y i) ≤ 0 := by
        let W : ℤ := 11531520000000
        let kappa : ℤ := 15165101952000000000
        let Vs : List ℤ := [-62462876636160, 89367850091520, -236399019816960, 1451044833638400, 215007266073600, 1131279612503040, -1074687663329280, 8025937920000000, 3805401600000000, 1383782400000000, 3597834240000000, -369008640000000, 21033492480000000, 13837824000000000, 6918912000000000, 5535129600000000, 7380172800000000, 19188449280000000, 47233105920000000, 112178626560000000]
        let Ts : List ℤ := [8808720560640, -8808720560640, 35234882242560, -176174411212800, -134200485619200, -324496257845760, -209586852034560, -2093688140544000, -2079910020988800, -966085491571200, -1651694550105600, -2493123849216000, 0, 0, 0, 0, 0, 0, 0, 0]
        let Qs : List ℤ := [-7127159719680, -7127159719680, -7127159719680, -7127159719680, -8415115188480, -8415115188480, -8415115188480, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000, -11531520000000]
        let Ms : List ℤ := [157179, 157179, 157179, 157179, -15541, -15541, -15541, -15541, -15541, -15541, -15541, -15541, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000]
        let Bs : List ℤ := [164432455680, 164432455680, 164432455680, 164432455680, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, 238709760000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000]
        let Js : List ℕ := [11531520, 3843840, 1921920, 1153152, 768768, 549120, 411840, 320320, 256256, 384384, 274560, 205920, 160160, 128128, 192192, 240240, 360360, 180180, 90090, 45045]
        let V (i : ℕ) := (Vs[i]?).getD 0
        let T (i : ℕ) := (Ts[i]?).getD 0
        let Q (i : ℕ) := (Qs[i]?).getD 0
        let m (i : ℕ) := (Ms[i]?).getD 0
        let b (i : ℕ) := (Bs[i]?).getD 0
        let j (i : ℕ) := (Js[i]?).getD 0
        let A : ℕ := 11088 * 23063040 ^ 2 * 10000000
        let B : ℕ := 60000
        let Cfix (H : ℤ) : ℤ :=
          W * (23998004110080000000000000 * (4 + 21) * H - 1769324847027978240000000000 * 67) +
            3686093431308288000000 * kappa * H + 24972948000 * ((List.range 20).map (fun i => Q i * (j i : ℤ) * b i)).sum
        let d (C : ℤ) (i : ℕ) : ℤ :=
          10000000 * (3696 * V i + C * T i) * (j i : ℤ) ^ 2 + 25572298752000 * (j i : ℤ) * Q i * m i -
            (if i = 20 - 1 then 5897749490093260800 * kappa else 0)
        let l (_ : ℕ) : ℤ := 420
        let r (i : ℕ) : ℤ := if i < 4 then 3750 else 16875
        let P24 (i : ℕ) := (([0, 1, 2, 3, 4, 7, 12, 20] : List ℕ)[i]?).getD 0
        let P27 (i : ℕ) := (([0, 1, 2, 3, 12, 20] : List ℕ)[i]?).getD 0
        have hAPos : 0 < A := by dsimp [A]; positivity
        have hBPos : 0 < B := by norm_num [B]
        have hCastBox : ∀ i < 20, (l i : ℝ) / (B : ℝ) ≤ Y i ∧ Y i ≤ (r i : ℝ) / (B : ℝ) := by
          intro i hi
          by_cases h : i < 4
          · simpa [l, r, B, h] using hBox i hi
          · simpa [l, r, B, h] using hBox i hi
        change (Cfix 24 : ℝ) / ((A : ℝ) * (B : ℝ)) + (∑ i ∈ Finset.range 20, (d 7392 i : ℝ) / (A : ℝ) * Y i) ≤ 0 ∧
          (Cfix 27 : ℝ) / ((A : ℝ) * (B : ℝ)) + (∑ i ∈ Finset.range 20, (d 8736 i : ℝ) / (A : ℝ) * Y i) ≤ 0
        let sumPrefix (k : ℕ) (f : ℕ → ℤ) := ((List.range k).map f).sum
        let blockSum (D : ℕ → ℤ) (P : ℕ → ℕ) (j : ℕ) :=
          sumPrefix (P (j + 1)) D - sumPrefix (P j) D
        let support (D : ℕ → ℤ) (P : ℕ → ℕ) (j : ℕ) :=
          max 0 (blockSum D P j) * r (P j) + min 0 (blockSum D P j) * l (P (j + 1) - 1)
        let discrepancy (D : ℕ → ℤ) (P : ℕ → ℕ) (j : ℕ) :=
          max 0 ((P j : ℤ) + 1 - (P (j + 1) : ℤ)) +
            sumPrefix (P (j + 1) - P j - 1) (fun u =>
              max 0 (max 0 (blockSum D P j) - (sumPrefix (P j + 1 + u) D - sumPrefix (P j) D)))
        constructor
        · let coefficients : List ℤ := [-550750650244101838073256171326668800000, -70932867559061994956873342228889600000, -77710439725395479128766189194444800000, 20964145678145883163267515411333120000, 1404705647392593328975821385236480000, 7211358636407683697677375320883200000, -7987489480292950926252486269337600000, 16024867064040303176240332800000000000, 314187942926054189520912384000000000, -1233111014282859884958449664000000000, 2078638369565205710713651200000000000, -7449146905765919010796339200000000000, 15218290662037090467840000000000000000, 4617964062962979176448000000000000000, 3778334233333346598912000000000000000, 4722917791666683248640000000000000000, 24795318406250087055360000000000000000, 17710941718750062182400000000000000000, 11512112117187540418560000000000000000, -82355595617120289147165081600000000000]
          let D (i : ℕ) : ℤ := (coefficients[i]?).getD 0
          have hC : Cfix 24 = 32463937337162908840590885114190233600000 := by rfl
          have hCoefficients : (List.range 20).map (d 7392) = coefficients := by
            change [d 7392 0, d 7392 1, d 7392 2, d 7392 3, d 7392 4]
              ++ [d 7392 5, d 7392 6, d 7392 7, d 7392 8, d 7392 9]
              ++ [d 7392 10, d 7392 11, d 7392 12, d 7392 13, d 7392 14]
              ++ [d 7392 15, d 7392 16, d 7392 17, d 7392 18, d 7392 19] = coefficients
            have h0 : [d 7392 0, d 7392 1, d 7392 2, d 7392 3, d 7392 4] =
                [-550750650244101838073256171326668800000, -70932867559061994956873342228889600000, -77710439725395479128766189194444800000, 20964145678145883163267515411333120000, 1404705647392593328975821385236480000] := by
              norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
            have h5 : [d 7392 5, d 7392 6, d 7392 7, d 7392 8, d 7392 9] =
                [7211358636407683697677375320883200000, -7987489480292950926252486269337600000, 16024867064040303176240332800000000000, 314187942926054189520912384000000000, -1233111014282859884958449664000000000] := by
              norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
            have h10 : [d 7392 10, d 7392 11, d 7392 12, d 7392 13, d 7392 14] =
                [2078638369565205710713651200000000000, -7449146905765919010796339200000000000, 15218290662037090467840000000000000000, 4617964062962979176448000000000000000, 3778334233333346598912000000000000000] := by
              norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
            have h15 : [d 7392 15, d 7392 16, d 7392 17, d 7392 18, d 7392 19] =
                [4722917791666683248640000000000000000, 24795318406250087055360000000000000000, 17710941718750062182400000000000000000, 11512112117187540418560000000000000000, -82355595617120289147165081600000000000] := by
              norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
            rw [h0, h5, h10, h15] <;> rfl
          have hSum : (∑ i ∈ Finset.range 20, (d 7392 i : ℝ) / (A : ℝ) * Y i) =
              ∑ i ∈ Finset.range 20, (D i : ℝ) / (A : ℝ) * Y i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hi' := Finset.mem_range.mp hi
            have hAt : d 7392 i = D i := by
              simpa [D, List.getElem?_map, List.getElem?_range, hi'] using
                congrArg (fun values : List ℤ => (values[i]?).getD 0) hCoefficients
            rw [hAt]
          rw [hC, hSum]
          apply long_executable_grouped_integer_support_with_shift 20 7 A B hAPos hBPos
            D l r 32463937337162908840590885114190233600000 Y P24 rfl rfl hY hCastBox
          change ((List.range 7).map (discrepancy D P24)).sum +
            max 0 (32463937337162908840590885114190233600000 + ((List.range 7).map (support D P24)).sum) = 0
          have hDiscrepancy : (List.range 7).map (discrepancy D P24) = [0, 0, 0, 0, 0, 0, 0] := by rfl
          have hSupport : (List.range 7).map (support D P24) = [-231315273102522771990767591957200896000000, -29791804374806037881886803736133632000000, -32638384684666101234081799461666816000000, 78615546293047061862253182792499200000000, 10607199809186127944261988620697600000000, 164285473328146983049651814400000000000000, 4781954264062516789248000000000000000] := by rfl
          rw [hDiscrepancy, hSupport] <;> rfl
        · let coefficients : List ℤ := [-535007732912317419164146554686668800000, -72682080595926930391218855188889600000, -75961226688530543694420676234444800000, 17815562211788999381445592083333120000, 338738178529421909639477833236480000, 5896304943528550653448623960883200000, -8465261105879329227065962109337600000, 13137650415305809313189068800000000000, -1521470607874777620160708608000000000, -3151538696202234297248120832000000000, 405223834645409070632140800000000000, -8869970567490274648601395200000000000, 15218290662037090467840000000000000000, 4617964062962979176448000000000000000, 3778334233333346598912000000000000000, 4722917791666683248640000000000000000, 24795318406250087055360000000000000000, 17710941718750062182400000000000000000, 11512112117187540418560000000000000000, -82355595617120289147165081600000000000]
          let D (i : ℕ) : ℤ := (coefficients[i]?).getD 0
          have hC : Cfix 27 = 220918895234986226748325413114190233600000 := by rfl
          have hCoefficients : (List.range 20).map (d 8736) = coefficients := by
            change [d 8736 0, d 8736 1, d 8736 2, d 8736 3, d 8736 4]
              ++ [d 8736 5, d 8736 6, d 8736 7, d 8736 8, d 8736 9]
              ++ [d 8736 10, d 8736 11, d 8736 12, d 8736 13, d 8736 14]
              ++ [d 8736 15, d 8736 16, d 8736 17, d 8736 18, d 8736 19] = coefficients
            have h0 : [d 8736 0, d 8736 1, d 8736 2, d 8736 3, d 8736 4] =
                [-535007732912317419164146554686668800000, -72682080595926930391218855188889600000, -75961226688530543694420676234444800000, 17815562211788999381445592083333120000, 338738178529421909639477833236480000] := by
              norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
            have h5 : [d 8736 5, d 8736 6, d 8736 7, d 8736 8, d 8736 9] =
                [5896304943528550653448623960883200000, -8465261105879329227065962109337600000, 13137650415305809313189068800000000000, -1521470607874777620160708608000000000, -3151538696202234297248120832000000000] := by
              norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
            have h10 : [d 8736 10, d 8736 11, d 8736 12, d 8736 13, d 8736 14] =
                [405223834645409070632140800000000000, -8869970567490274648601395200000000000, 15218290662037090467840000000000000000, 4617964062962979176448000000000000000, 3778334233333346598912000000000000000] := by
              norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
            have h15 : [d 8736 15, d 8736 16, d 8736 17, d 8736 18, d 8736 19] =
                [4722917791666683248640000000000000000, 24795318406250087055360000000000000000, 17710941718750062182400000000000000000, 11512112117187540418560000000000000000, -82355595617120289147165081600000000000] := by
              norm_num [d, pow_two, V, T, Q, m, j, Vs, Ts, Qs, Ms, Js, List.cons.injEq]
            rw [h0, h5, h10, h15] <;> rfl
          have hSum : (∑ i ∈ Finset.range 20, (d 8736 i : ℝ) / (A : ℝ) * Y i) =
              ∑ i ∈ Finset.range 20, (D i : ℝ) / (A : ℝ) * Y i := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hi' := Finset.mem_range.mp hi
            have hAt : d 8736 i = D i := by
              simpa [D, List.getElem?_map, List.getElem?_range, hi'] using
                congrArg (fun values : List ℤ => (values[i]?).getD 0) hCoefficients
            rw [hAt]
          rw [hC, hSum]
          apply long_executable_grouped_integer_support_with_shift 20 5 A B hAPos hBPos
            D l r 220918895234986226748325413114190233600000 Y P27 rfl rfl hY hCastBox
          change ((List.range 5).map (discrepancy D P27)).sum +
            max 0 (220918895234986226748325413114190233600000 + ((List.range 5).map (support D P27)).sum) = 0
          have hDiscrepancy : (List.range 5).map (discrepancy D P27) = [0, 0, 0, 0, 0] := by rfl
          have hSupport : (List.range 5).map (support D P27) = [-224703247823173316048941552968400896000000, -30526473850289310764311919179333632000000, -31903715209182828351656684018466816000000, 58444644773818404507295187730432000000000, 4781954264062516789248000000000000000] := by rfl
          rw [hDiscrepancy, hSupport] <;> rfl
      have hAScale : (A : ℝ) = 58977494900932608000000000 := by norm_num [A]
      have hABScale : (58977494900932608000000000 : ℝ) * (B : ℝ) =
          3538649694055956480000000000000 := by norm_num [B]
      rw [hAScale, hABScale] at hEndpoints
      let theta : ℝ := 32 * (h - 1 / 4)
      have hTheta0 : 0 ≤ theta := by
        dsimp only [theta]
        linarith
      have hTheta1 : theta ≤ 1 := by
        dsimp only [theta]
        linarith
      have hhInterp : h = (1 - theta) * (((24 : ℤ) : ℝ) / 96) +
          theta * (((27 : ℤ) : ℝ) / 96) := by
        norm_num [theta]
        ring
      have hcInterp : c = (1 - theta) * (((7392 : ℤ) : ℝ) / 11088) +
          theta * (((8736 : ℤ) : ℝ) / 11088) := by
        rw [hc]
        norm_num [theta]
        ring
      have hBound := long_exact_signed_endpoints_imply_interpolated_score_bound
        20 (by norm_num) N j hNj W 4 67 kappa 24 7392 27 8736 V T Q m b
        hW hQ (by norm_num [kappa]) Y U S h c theta hTheta0 hTheta1 hhInterp hcInterp
        ((hData 19 (by norm_num)).2.1) hU (by simpa only [Int.cast_ofNat] using hEval)
      simpa only [Int.cast_ofNat] using hBound hEndpoints.1 hEndpoints.2
theorem long_simultaneous_dyadic_defect_of_signed_profile_residuals (profiles : List (ℤ × ℤ × List ℤ × List ℕ × List ℕ)) (descriptors : List (ℤ × ℤ × ℤ × ℤ)) :
      (fun (pieces : List ℕ → ℕ) (xAt : List ℤ → ℕ → ℤ) (nAt : List ℕ → ℕ → ℕ)
        (residual : ℤ → ℤ → (ℕ → ℤ) → (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℤ) =>
        profiles.map (fun (m, b, X, k, i) =>
          ((List.range (pieces k)).map (residual m b (xAt X) (nAt k) (nAt i))).sum) =
            List.replicate profiles.length 0 →
        profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = descriptors →
        ∀ a ∈ descriptors, ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
          (fun z : ℝ =>
            (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
            (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
              (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z)
            ((n : ℝ) / (2 : ℝ) ^ d))
        (fun k => (k.length - 1) + 1)
        (fun X t => (X[t]?).getD 0)
        (fun xs t => (xs[t]?).getD 0)
        (fun m b X K I t =>
          (fun (D J : ℤ) =>
            (fun (w line : ℤ → ℤ) =>
              (fun tests : ℤ → ℤ =>
                tests (X t) + tests (X (t + 1)) +
                  (if K t = 0 then 0 else
                    min (max 0 (2 * 61440000 - 3 * (D * X t)) + max 0 (D * X (t + 1) - 61440000))
                      (max 0 (61440000 - D * X t) + max 0 (3 * (D * X (t + 1)) - 4 * 61440000))))
                (fun u => max 0 (J * w u - 61440000) +
                  max 0 (J * line u - 100000 * min (J * (I t : ℤ) * w u) (61440000 + J * ((I t : ℤ) - 3) * w u))))
              (fun u => if K t = 0 then u else |D * u - 61440000|)
              (fun u => if K t = 0 then m * u + b else
                D * (m * u + b) - 100000 * (((K t : ℤ) - 2) * D * u + 2 * max 0 (61440000 - D * u))))
            ((2 : ℤ) ^ K t) ((2 : ℤ) ^ I t)) := by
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
    let error : Profile → ℤ := fun (m, b, X, k, i) =>
      ((List.range (pieces k)).map (residual m b (xAt X) (nAt k) (nAt i))).sum
    let descriptor : Profile → Descriptor := fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))
    change profiles.map error = List.replicate profiles.length 0 → profiles.map descriptor = descriptors → _
    intro hErrors hDescriptors a hEntry d n hThird hlo hhi
    rw [← hDescriptors] at hEntry
    obtain ⟨entry, hIn, rfl⟩ := List.mem_map.mp hEntry
    have hMem : error entry ∈ profiles.map error := List.mem_map.mpr ⟨entry, hIn, rfl⟩
    rw [hErrors] at hMem
    have hZero : error entry = 0 := (List.mem_replicate.mp hMem).2
    rcases entry with ⟨m, b, X, k, i⟩
    have hs : 0 < pieces k := by dsimp only [pieces]; omega
    have hStart : (xAt X 0 : ℝ) / ((61440000 : ℤ) : ℝ) ≤ (n : ℝ) / (2 : ℝ) ^ d := by
      simpa only [Int.cast_ofNat] using hlo
    have hEnd : (n : ℝ) / (2 : ℝ) ^ d ≤ (xAt X (pieces k) : ℝ) / ((61440000 : ℤ) : ℝ) := by
      simpa only [Int.cast_ofNat] using hhi
    have hBound := long_dyadic_defect_of_signed_profile_interval_cover
      (pieces k) hs (xAt X) (nAt k) (nAt i) m b hZero d n hThird hStart hEnd
    simpa only [Int.cast_ofNat] using hBound
theorem long_analytical_mixed_aligned_score_of_grouped_endpoints (α n : ℕ) (hn : 0 < n) (P p D g K J : ℕ → ℕ)
      (hFirst : P 0 = 1) (hLast : P n = 512) (hMono : StrictMonoOn P (Set.Icc 0 n))
      (hBlocks : ∀ q < n, 1 ≤ p q ∧ 1 ≤ D q ∧ P q = p q * D q ∧ P (q + 1) = (p q + 1) * D q)
      (hG : ∀ i ≤ n, g i = LongAudit.F (P i) (P i))
      (hScale : ∀ q < n, p q * P (q + 1) * J q = 23063040)
      (pairs : List (ℕ × ℕ)) (hPositive : 0 < (pairs.map Prod.snd).sum)
      (Y U : ℕ → ℝ) (S h c θ : ℝ)
      (hY : ∀ q : ℕ, q + 1 < n → Y q ≤ Y (q + 1)) (hYLast : Y (n - 1) ≤ h)
      (m b l r : ℕ → ℤ)
      (hU : ∀ q < n, ((m q : ℝ) / 100000) * Y q + (b q : ℝ) / 6144000000000 ≤ U q)
      (hBox : ∀ q < n, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000)
      (W M kappa H0 C0 H1 C1 : ℤ) (hKappa : 0 ≤ kappa)
      (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
      (hh : h = (1 - θ) * ((H0 : ℝ) / 96) + θ * ((H1 : ℝ) / 96))
      (hc : c = (1 - θ) * ((C0 : ℝ) / 11088) + θ * ((C1 : ℝ) / 11088))
      (cuts : List (ℕ × ℕ × ℤ)) (blocks : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
      (results : List (ℤ × ℤ × ℤ))
      (hCutData : pairs.map (fun entry => (K entry.1, P (K entry.1), (entry.2 : ℤ))) = cuts)
      (hBlockData : (List.range n).map (fun q => (q, p q, P q, P (q + 1), g q, g (q + 1))) = blocks)
      (n0 n1 : ℕ) (G0 G1 : ℕ → ℕ) (row0 row1 : List ℤ) (fixed0 fixed1 : ℤ)
      (hStart0 : G0 0 = 0) (hEnd0 : G0 n0 = n)
      (hStart1 : G1 0 = 0) (hEnd1 : G1 n1 = n)
      (hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W) :
     (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) (coeffs : (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℤ × ℤ × ℤ) =>
      (∀ e ∈ pairs, K e.1 < n ∧ S ≤ ((α : ℝ) / 3 + 7) * h / 512 + ∑ q ∈ Finset.range n,
       ((A (P (K e.1)) (P q) - A (P (K e.1)) (P (q + 1))) * Y q -
        (if K e.1 ≤ q then (1 : ℝ) else 0) * H q * U q)) →
      blocks.map coeffs = results →
      (fun (rowAt : ℕ → ℤ × ℤ × ℤ) (sum : ℕ → (ℕ → ℤ) → ℤ) =>
       (fun (Cfix : ℤ → ℤ) (d : ℤ → ℕ → ℤ) (zero : ℕ → (ℕ → ℕ) → List ℤ → ℤ → Prop) =>
        (List.range n).map (d C0) = row0 → Cfix H0 = fixed0 → zero n0 G0 row0 fixed0 →
        (List.range n).map (d C1) = row1 → Cfix H1 = fixed1 → zero n1 G1 row1 fixed1 →
        S ≤ (M : ℝ) / 2000)
        (fun H => W * (23998004110080000000000000 * ((α : ℤ) + 21) * H -
         1769324847027978240000000000 * M) + 3686093431308288000000 * kappa * H +
         24972948000 * ((List.range n).map (fun i => (rowAt i).2.2 * (J i : ℤ) * b i)).sum)
        (fun C i => 10000000 * (3696 * (rowAt i).1 + C * (rowAt i).2.1) * (J i : ℤ) ^ 2 +
         25572298752000 * (J i : ℤ) * (rowAt i).2.2 * m i -
         (if i = n - 1 then 5897749490093260800 * kappa else 0))
        (fun k G row fixed =>
         (fun pre : ℕ → ℤ =>
          (fun block : ℕ → ℤ =>
           sum k (fun q => max 0 ((G q : ℤ) + 1 - (G (q + 1) : ℤ)) +
            sum (G (q + 1) - G q - 1) (fun u =>
             max 0 (max 0 (block q) - (pre (G q + 1 + u) - pre (G q))))) +
           max 0 (fixed + sum k (fun q =>
            max 0 (block q) * r (G q) + min 0 (block q) * l (G (q + 1) - 1))) = 0)
           (fun q => pre (G (q + 1)) - pre (G q)))
          (fun a => sum a (fun i => (row[i]?).getD 0))))
       (fun q => (results[q]?).getD (0, 0, 0))
       (fun a f => ((List.range a).map f).sum))
      (fun l j => ((α : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
       (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
      (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ))
      (fun (q, a, L, R, g, gNext) =>
       (fun (mixRows : (ℕ → ℕ → ℤ) → ℤ) (N : ℤ) =>
        (mixRows (fun k ell => (α : ℤ) * (ell : ℤ) * N + 6 * (ell : ℤ) *
         (((a : ℤ) + 1) ^ 2 * (g : ℤ) - (a : ℤ) ^ 2 * (gNext : ℤ) - N * (if k ≤ q then 1 else 0))),
        mixRows (fun _ ell =>
         2 * ((a : ℤ) ^ 2 * (gNext : ℤ) * ((min ell (2 * ell - R) : ℕ) : ℤ) -
          ((a : ℤ) + 1) ^ 2 * (g : ℤ) * ((min ell (2 * ell - L) : ℕ) : ℤ))),
        mixRows (fun k ell => -(ell : ℤ) * (if k ≤ q then 1 else 0))))
        (fun f => (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum) (((a * R : ℕ) : ℤ))) := by
    intro hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
    let N (q : ℕ) : ℕ := p q * P (q + 1)
    let mix (f : ℕ → ℤ) : ℤ := (pairs.map (fun e => (e.2 : ℤ) * f e.1)).sum
    let block (q : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
      (q, p q, P q, P (q + 1), g q, g (q + 1))
    let rowV (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (k ell : ℕ) : ℤ :=
      let (q, a, _, right, g, gNext) := row
      (α : ℤ) * (ell : ℤ) * ((a * right : ℕ) : ℤ) + 6 * (ell : ℤ) *
        (((a : ℤ) + 1) ^ 2 * (g : ℤ) - (a : ℤ) ^ 2 * (gNext : ℤ) -
          ((a * right : ℕ) : ℤ) * (if k ≤ q then (1 : ℤ) else 0))
    let rowT (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (_ ell : ℕ) : ℤ :=
      let (_, a, left, right, g, gNext) := row
      2 * ((a : ℤ) ^ 2 * (gNext : ℤ) * ((min ell (2 * ell - right) : ℕ) : ℤ) -
        ((a : ℤ) + 1) ^ 2 * (g : ℤ) * ((min ell (2 * ell - left) : ℕ) : ℤ))
    let rowQ (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (k ell : ℕ) : ℤ :=
      -(ell : ℤ) * (if k ≤ row.1 then (1 : ℤ) else 0)
    let Wmix : ℤ := mix (fun t => (P (K t) : ℤ))
    let Vmix (q : ℕ) : ℤ := mix (fun t => rowV (block q) (K t) (P (K t)))
    let Tmix (q : ℕ) : ℤ := mix (fun t => rowT (block q) (K t) (P (K t)))
    let Qmix (q : ℕ) : ℤ := mix (fun t => rowQ (block q) (K t) (P (K t)))
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    have hMixRows (f : ℕ → ℕ → ℤ) :
        mix (fun t => f (K t) (P (K t))) = mixRows f := by
      let rowValue : ℕ × ℕ × ℤ → ℤ := fun e => e.2.2 * f e.1 e.2.1
      have hSum := congrArg (fun rows : List (ℕ × ℕ × ℤ) => (rows.map rowValue).sum) hCutData
      change ((pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ)))).map rowValue).sum =
        mixRows f at hSum
      rw [List.map_map] at hSum
      exact hSum
    have hWmix : Wmix = W :=
      (hMixRows (fun _ ell => (ell : ℤ))).trans hWData
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    have hMapMix : (List.range n).map (fun q => (Vmix q, Tmix q, Qmix q)) =
        ((List.range n).map block).map rowTriple := by
      rw [List.map_map]
      apply List.map_congr_left
      intro q _
      simp only [Vmix, Tmix, Qmix, Function.comp_apply, rowTriple, hMixRows]
    have hData : (List.range n).map (fun q => (Vmix q, Tmix q, Qmix q)) = results := by
      change (List.range n).map block = blocks at hBlockData
      rw [hMapMix, hBlockData]
      exact hResults
    let V (q : ℕ) : ℤ := ((results[q]?).getD (0, 0, 0)).1
    let T (q : ℕ) : ℤ := ((results[q]?).getD (0, 0, 0)).2.1
    let Q (q : ℕ) : ℤ := ((results[q]?).getD (0, 0, 0)).2.2
    have hAt (q : ℕ) (hq : q < n) :
        (Vmix q, Tmix q, Qmix q) = (results[q]?).getD (0, 0, 0) := by
      simpa [List.getElem?_map, List.getElem?_range, hq] using
        congrArg (fun rows : List (ℤ × ℤ × ℤ) => (rows[q]?).getD (0, 0, 0)) hData
    have hV : (List.range n).map Vmix = (List.range n).map V := by
      apply List.map_congr_left
      intro q hq
      exact congrArg Prod.fst (hAt q (List.mem_range.mp hq))
    have hT : (List.range n).map Tmix = (List.range n).map T := by
      apply List.map_congr_left
      intro q hq
      exact congrArg (fun row : ℤ × ℤ × ℤ => row.2.1) (hAt q (List.mem_range.mp hq))
    have hQMap : (List.range n).map Qmix = (List.range n).map Q := by
      apply List.map_congr_left
      intro q hq
      exact congrArg (fun row : ℤ × ℤ × ℤ => row.2.2) (hAt q (List.mem_range.mp hq))
    let values : List ℝ := [((α : ℝ) / 3 + 7) * h / 512 - S] ++
      (List.range n).map (fun q => Y q / (3 * (N q : ℝ) ^ 2)) ++
      (List.range n).map (fun q => c * Y q / (N q : ℝ) ^ 2) ++
      (List.range n).map (fun q => U q / (N q : ℝ))
    have hMixed := long_shared_mixed_aligned_score_integer_row α n P p D g K
      hFirst hLast hMono hBlocks hG c h S Y U pairs hPositive hCuts
    change 0 < Wmix ∧ (∀ q < n, Qmix q ≤ 0) ∧
      0 ≤ (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x)
        ([Wmix] ++ (List.range n).map Vmix ++ (List.range n).map Tmix ++ (List.range n).map Qmix)
        values).sum at hMixed
    have hW : 0 < W := hWmix ▸ hMixed.1
    have hQ (q : ℕ) (hq : q < n) : Q q ≤ 0 := by
      have hqEq : Qmix q = Q q := congrArg (fun row : ℤ × ℤ × ℤ => row.2.2) (hAt q hq)
      exact hqEq ▸ hMixed.2.1 q hq
    have hEval : 0 ≤ (List.zipWith (fun (k : ℤ) (x : ℝ) => (k : ℝ) * x)
        ([W] ++ (List.range n).map V ++ (List.range n).map T ++ (List.range n).map Q)
        values).sum := by
      simpa only [hWmix, hV, hT, hQMap] using hMixed.2.2
    let Cfix (H : ℤ) : ℤ :=
      W * (23998004110080000000000000 * ((α : ℤ) + 21) * H -
        1769324847027978240000000000 * M) + 3686093431308288000000 * kappa * H +
      24972948000 * ((List.range n).map (fun i => Q i * (J i : ℤ) * b i)).sum
    let d (C : ℤ) (i : ℕ) : ℤ :=
      10000000 * (3696 * V i + C * T i) * (J i : ℤ) ^ 2 + 25572298752000 * (J i : ℤ) * Q i * m i -
        (if i = n - 1 then 5897749490093260800 * kappa else 0)
    have hEndpoint0 := long_grouped_integer_row_residual_implies_scaled_endpoint
      n n0 (d C0) l r (Cfix H0) fixed0 Y G0 row0 hY hBox hRow0 hFixed0 hStart0 hEnd0 hZero0
    have hEndpoint1 := long_grouped_integer_row_residual_implies_scaled_endpoint
      n n1 (d C1) l r (Cfix H1) fixed1 Y G1 row1 hY hBox hRow1 hFixed1 hStart1 hEnd1 hZero1
    exact long_exact_signed_endpoints_imply_interpolated_score_bound
      n hn N J hScale W (α : ℤ) M kappa H0 C0 H1 C1 V T Q m b hW hQ hKappa
      Y U S h c θ hθ0 hθ1 hh hc hYLast hU
      (by simpa only [Int.cast_natCast] using hEval) hEndpoint0 hEndpoint1
theorem long_averaged_defect_of_signed_profile_assignments (d n n₀ : ℕ) (hn₀ : 0 < n₀)
      (P : ℕ → ℕ) (hSingleton : ∀ q < n, q < n₀ → P (q + 1) = P q + 1)
      (h : ℝ) (H : ℤ) (hThird : h ≤ 1 / 3) (hCap : h ≤ (H : ℝ) / 60000)
      (Y U : ℕ → ℝ)
      (hLift : ∀ q < n, ∀ lo hi s b : ℝ,
        ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
          ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
            (if q + 1 = n then h ≤ hi else Y (q + 1) ≤ hi))) →
        (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
          lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
          s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
            (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
        s * Y q + b ≤ U q)
      (l r m b : ℕ → ℤ) (D : ℕ → ℤ × ℤ × ℤ × ℤ)
      (hBox : ∀ q < n, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000)
      (hProfile : ∀ q < n, ∀ a : ℕ, 3 * a ≤ 2 ^ d →
        (fun z : ℝ =>
          ((D q).2.2.1 : ℝ) / 61440000 ≤ z → z ≤ ((D q).2.2.2 : ℝ) / 61440000 →
          ((D q).1 : ℝ) / 100000 * z + ((D q).2.1 : ℝ) / 6144000000000 ≤
            (LongAudit.B d a : ℝ) / (2 : ℝ) ^ d - 2 * z) ((a : ℝ) / (2 : ℝ) ^ d))
      (hCoefficients : (List.range n).map (fun q => ((D q).1, (D q).2.1)) = (List.range n).map (fun q => (m q, b q))) :
      (List.range n).map (fun q =>
        max 0 ((D q).2.2.1 - 1024 * l (if q < n₀ then q else q - 1)) +
          max 0 (1024 * (if q < n₀ then r q else if q + 1 = n then H else r (q + 1)) - (D q).2.2.2)) =
            List.replicate n 0 →
      ∀ q < n, (m q : ℝ) / 100000 * Y q + (b q : ℝ) / 6144000000000 ≤ U q := by
    let loIndex (q : ℕ) : ℕ := if q < n₀ then q else q - 1
    let hiBound (q : ℕ) : ℤ := if q < n₀ then r q else if q + 1 = n then H else r (q + 1)
    let residual (q : ℕ) : ℤ :=
      max 0 ((D q).2.2.1 - 1024 * l (loIndex q)) + max 0 (1024 * hiBound q - (D q).2.2.2)
    change (List.range n).map residual = List.replicate n 0 → _
    intro hResidual q hq
    let lo : ℝ := ((D q).2.2.1 : ℝ) / 61440000
    let hi : ℝ := ((D q).2.2.2 : ℝ) / 61440000
    have hMem : residual q ∈ (List.range n).map residual := List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩
    rw [hResidual] at hMem
    have hZero : residual q = 0 := (List.mem_replicate.mp hMem).2
    dsimp only [residual] at hZero
    have hLoMax := le_max_right (0 : ℤ) ((D q).2.2.1 - 1024 * l (loIndex q))
    have hHiMax := le_max_right (0 : ℤ) (1024 * hiBound q - (D q).2.2.2)
    have hLoNonneg := le_max_left (0 : ℤ) ((D q).2.2.1 - 1024 * l (loIndex q))
    have hHiNonneg := le_max_left (0 : ℤ) (1024 * hiBound q - (D q).2.2.2)
    have hLowerInt : (D q).2.2.1 ≤ 1024 * l (loIndex q) := by omega
    have hUpperInt : 1024 * hiBound q ≤ (D q).2.2.2 := by omega
    have hLowerReal : ((D q).2.2.1 : ℝ) ≤ 1024 * (l (loIndex q) : ℝ) := by exact_mod_cast hLowerInt
    have hUpperReal : 1024 * (hiBound q : ℝ) ≤ ((D q).2.2.2 : ℝ) := by exact_mod_cast hUpperInt
    have hLo : lo ≤ (l (loIndex q) : ℝ) / 60000 := by
      change ((D q).2.2.1 : ℝ) / 61440000 ≤ (l (loIndex q) : ℝ) / 60000
      apply (div_le_div_iff₀ (by norm_num) (by norm_num)).2
      linarith only [hLowerReal]
    have hHi : (hiBound q : ℝ) / 60000 ≤ hi := by
      change (hiBound q : ℝ) / 60000 ≤ ((D q).2.2.2 : ℝ) / 61440000
      apply (div_le_div_iff₀ (by norm_num) (by norm_num)).2
      linarith only [hUpperReal]
    have hAllowed : (P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
        ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
          (if q + 1 = n then h ≤ hi else Y (q + 1) ≤ hi)) := by
      dsimp only [loIndex, hiBound] at hLo hHi
      by_cases hq₀ : q < n₀
      · rw [ite_eq_left hq₀] at hLo hHi
        exact Or.inl ⟨hSingleton q hq hq₀, hLo.trans (hBox q hq).1, (hBox q hq).2.trans hHi⟩
      · rw [ite_eq_right hq₀] at hLo hHi
        have hqNe : q ≠ 0 := by omega
        refine Or.inr ⟨?_, ?_⟩
        · rw [ite_eq_right hqNe]
          exact hLo.trans (hBox (q - 1) (by omega)).1
        · by_cases hEdge : q + 1 = n
          · rw [ite_eq_left hEdge] at hHi ⊢
            exact hCap.trans hHi
          · rw [ite_eq_right hEdge] at hHi ⊢
            exact (hBox (q + 1) (by omega)).2.trans hHi
    have hLine := hLift q hq lo hi (((D q).1 : ℝ) / 100000) (((D q).2.1 : ℝ) / 6144000000000) hAllowed
      (fun a _ hUpper hLeft hRight => by
        have hPos : 0 < (2 : ℝ) ^ d := by positivity
        have hScaled := (div_le_iff₀ hPos).mp (hUpper.trans hThird)
        have hThirdReal : (3 : ℝ) * (a : ℝ) ≤ (2 : ℝ) ^ d := by linarith only [hScaled]
        have hThirdNat : 3 * a ≤ 2 ^ d := by exact_mod_cast hThirdReal
        exact hProfile q hq a hThirdNat hLeft hRight)
    have hPair : ((D q).1, (D q).2.1) = (m q, b q) := by
      simpa [List.getElem?_map, List.getElem?_range, hq] using
        congrArg (fun xs : List (ℤ × ℤ) => (xs[q]?).getD (0, 0)) hCoefficients
    have hSlope : (D q).1 = m q := congrArg Prod.fst hPair
    have hIntercept : (D q).2.1 = b q := congrArg Prod.snd hPair
    rwa [hSlope, hIntercept] at hLine
theorem long_analytic_table_a_four_region_threshold_coverage (h S : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 1 / 3)
        (Y : ℕ → ℝ) (hY : ∀ i : ℕ, i + 1 < 20 → Y i ≤ Y (i + 1))
        (hBox : ∀ i < 20, 0 ≤ Y i ∧ Y i ≤ h) :
        (fun (counts : List ℕ) (ts vs : List (List ℤ)) =>
          (fun (count : ℕ → ℕ) (t v : ℕ → ℕ → ℤ) =>
            (fun (shift : ℤ → ℤ → ℕ → (ℤ × ℤ) → ℤ × ℤ)
              (Holds : (ℕ → ℤ × ℤ) → Prop) =>
              (fun (initial : ℕ → ℕ → ℤ × ℤ) (compatible : ℕ → Prop) =>
                (fun trial : ℕ → ℕ → ℕ → ℤ × ℤ =>
                  (∀ r < 4, compatible r → ∀ j ≤ count r, Holds (trial r j) → S ≤ 67 / 2000) →
                  S ≤ 67 / 2000)
                  (fun r j i => shift (t r j) (v r j) i
                    ((List.range j).foldl (fun box k => shift (-t r k) (v r k) i box) (initial r i))))
                (fun r i => shift (if r % 2 = 0 then -4 else 4) 3750 i (0, if r < 2 then 16875 else 20000))
                (fun r => (if r < 2 then 1 / 4 ≤ h ∧ h ≤ 9 / 32 else 9 / 32 ≤ h ∧ h ≤ 1 / 3) ∧
                  (if r % 2 = 0 then Y 3 ≤ 1 / 16 else 1 / 16 ≤ Y 3)))
              (fun s w i box =>
                (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
                 if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2))
              (fun F => ∀ i < 20, ((F i).1 : ℝ) / 60000 ≤ Y i ∧ Y i ≤ ((F i).2 : ℝ) / 60000))
            (fun r => (counts[r]?).getD 0)
            (fun r j => (((ts[r]?).getD [])[j]?).getD 0)
            (fun r j => (((vs[r]?).getD [])[j]?).getD 0))
          [24, 23, 31, 29]
          [
            [1, 2, 3, 5, 6, 7, 8, 9, -12, -11, -10, -9, -8, -7, -6, -5, 1, 2, 3, 4, 5, 6, 8, 9, 0],
            [1, 2, 3, 4, 5, 6, 7, 8, -12, -11, -10, -9, -7, -6, -5, -4, -3, -2, 1, 2, 4, 5, 6, 0],
            [1, 2, 5, 6, 7, 8, 9, -12, -11, -10, -9, -7, -6, -5, -4, -3, 1, 2, 3, 6, 7, 8, 9, -12, -11, -10, -9, -7, -6, -5, -4, 0],
            [1, 2, 3, 4, 5, 6, 7, 8, 9, -12, -11, -10, -9, -3, -2, 1, 2, 3, 4, 5, 9, -12, -11, -10, -9, -8, -7, -6, -3, 0]]
          [
            [420, 1470, 2448, 4620, 4878, 5442, 8046, 8076, 3852, 4512, 3720, 3480, 3204, 1338, 1290, 1014, 168, 534, 1020, 2448, 2742, 3300, 6630, 4782, 0],
            [528, 1980, 2442, 5700, 5832, 6264, 7908, 15264, 13128, 13026, 12870, 13074, 4566, 4506, 4314, 3870, 678, 582, 138, 1008, 4974, 4926, 4752, 0],
            [588, 2004, 6096, 7662, 8130, 9810, 9810, 4686, 4488, 3630, 3486, 1794, 1716, 1380, 900, 120, 258, 984, 1914, 4728, 5472, 8220, 7974, 7434, 7212, 6954, 6726, 3462, 3492, 3450, 3480, 0],
            [978, 3324, 4026, 7908, 8040, 8958, 11658, 16098, 16224, 9108, 7458, 7014, 6186, 192, 96, 450, 1986, 2508, 6240, 6114, 15108, 10362, 9612, 9012, 10032, 13956, 5820, 5802, 1800, 0]] := by
      let counts : List ℕ := [24, 23, 31, 29]
      let ts : List (List ℤ) := [
          [1, 2, 3, 5, 6, 7, 8, 9, -12, -11, -10, -9, -8, -7, -6, -5, 1, 2, 3, 4, 5, 6, 8, 9, 0],
          [1, 2, 3, 4, 5, 6, 7, 8, -12, -11, -10, -9, -7, -6, -5, -4, -3, -2, 1, 2, 4, 5, 6, 0],
          [1, 2, 5, 6, 7, 8, 9, -12, -11, -10, -9, -7, -6, -5, -4, -3, 1, 2, 3, 6, 7, 8, 9, -12, -11, -10, -9, -7, -6, -5, -4, 0],
          [1, 2, 3, 4, 5, 6, 7, 8, 9, -12, -11, -10, -9, -3, -2, 1, 2, 3, 4, 5, 9, -12, -11, -10, -9, -8, -7, -6, -3, 0]]
      let vs : List (List ℤ) := [
          [420, 1470, 2448, 4620, 4878, 5442, 8046, 8076, 3852, 4512, 3720, 3480, 3204, 1338, 1290, 1014, 168, 534, 1020, 2448, 2742, 3300, 6630, 4782, 0],
          [528, 1980, 2442, 5700, 5832, 6264, 7908, 15264, 13128, 13026, 12870, 13074, 4566, 4506, 4314, 3870, 678, 582, 138, 1008, 4974, 4926, 4752, 0],
          [588, 2004, 6096, 7662, 8130, 9810, 9810, 4686, 4488, 3630, 3486, 1794, 1716, 1380, 900, 120, 258, 984, 1914, 4728, 5472, 8220, 7974, 7434, 7212, 6954, 6726, 3462, 3492, 3450, 3480, 0],
          [978, 3324, 4026, 7908, 8040, 8958, 11658, 16098, 16224, 9108, 7458, 7014, 6186, 192, 96, 450, 1986, 2508, 6240, 6114, 15108, 10362, 9612, 9012, 10032, 13956, 5820, 5802, 1800, 0]]
      let count (r : ℕ) : ℕ := (counts[r]?).getD 0
      let t (r j : ℕ) : ℤ := (((ts[r]?).getD [])[j]?).getD 0
      let v (r j : ℕ) : ℤ := (((vs[r]?).getD [])[j]?).getD 0
      let shift (s w : ℤ) (i : ℕ) (box : ℤ × ℤ) : ℤ × ℤ :=
        (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
         if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2)
      let Holds (F : ℕ → ℤ × ℤ) : Prop :=
        ∀ i < 20, ((F i).1 : ℝ) / 60000 ≤ Y i ∧ Y i ≤ ((F i).2 : ℝ) / 60000
      let initial (r i : ℕ) : ℤ × ℤ :=
        shift (if r % 2 = 0 then -4 else 4) 3750 i (0, if r < 2 then 16875 else 20000)
      let compatible (r : ℕ) : Prop :=
        (if r < 2 then 1 / 4 ≤ h ∧ h ≤ 9 / 32 else 9 / 32 ≤ h ∧ h ≤ 1 / 3) ∧
          (if r % 2 = 0 then Y 3 ≤ 1 / 16 else 1 / 16 ≤ Y 3)
      let before (r j i : ℕ) : ℤ × ℤ :=
        (List.range j).foldl (fun box k => shift (-t r k) (v r k) i box) (initial r i)
      let trial (r j i : ℕ) : ℤ × ℤ := shift (t r j) (v r j) i (before r j i)
      change (∀ r < 4, compatible r → ∀ j ≤ count r, Holds (trial r j) → S ≤ 67 / 2000) →
        S ≤ 67 / 2000
      intro hTrials
      have ordered (i j : ℕ) (hij : i ≤ j) : j < 20 → Y i ≤ Y j := by
        induction j, hij using Nat.le_induction with
        | base => intro _; exact le_rfl
        | succ j hij ih =>
          intro hj
          exact (ih (by omega)).trans (hY j hj)
      have hScale : (((3750 : ℤ) : ℝ) / 60000) = 1 / 16 := by norm_num
      have hInitial (r : ℕ) (hRegion : compatible r) : Holds (initial r) := by
        intro i hi
        have hUpper : Y i ≤ ((if r < 2 then (16875 : ℤ) else 20000) : ℝ) / 60000 := by
          by_cases hLow : r < 2
          · have hRange : 1 / 4 ≤ h ∧ h ≤ 9 / 32 := by
              simpa only [ite_eq_left hLow] using hRegion.1
            have hh := hRange.2
            rw [ite_eq_left hLow]
            calc
              Y i ≤ 9 / 32 := (hBox i hi).2.trans hh
              _ = ((16875 : ℤ) : ℝ) / 60000 := by norm_num
          · rw [ite_eq_right hLow]
            calc
              Y i ≤ 1 / 3 := (hBox i hi).2.trans hh1
              _ = ((20000 : ℤ) : ℝ) / 60000 := by norm_num
        by_cases he : r % 2 = 0
        · have hThree : Y 3 ≤ 1 / 16 := by simpa only [ite_eq_left he] using hRegion.2
          have hMin : min (if r < 2 then (16875 : ℤ) else 20000) 3750 = 3750 := by
            split <;> norm_num
          constructor
          · simpa [initial, shift, he] using (hBox i hi).1
          · by_cases hi4 : i + 1 ≤ 4
            · have hSmall := ((ordered i 3 (by omega) (by norm_num)).trans hThree).trans_eq hScale.symm
              simpa [initial, shift, he, hi4, hMin] using hSmall
            · simpa [initial, shift, he, hi4] using hUpper
        · have hThree : 1 / 16 ≤ Y 3 := by simpa only [ite_eq_right he] using hRegion.2
          constructor
          · by_cases hi4 : 4 ≤ i + 1
            · have hLarge := (hScale.le.trans hThree).trans (ordered 3 i (by omega) hi)
              simpa [initial, shift, he, hi4] using hLarge
            · simpa [initial, shift, he, hi4] using (hBox i hi).1
          · simpa [initial, shift, he] using hUpper
      have shiftZero (w : ℤ) (i : ℕ) (box : ℤ × ℤ) : shift 0 w i box = box := by
        simp [shift]
      have go (r : ℕ) (hr : r < 4) (hRegion : compatible r) (htLast : t r (count r) = 0) :
          S ≤ 67 / 2000 := by
        refine long_signed_threshold_chain_propagation 20 (count r) 60000 (by norm_num)
          S (67 / 2000) Y hY (fun i => (initial r i).1) (fun i => (initial r i).2)
          (t r) (v r) ?_ ?_ ?_
        · exact hInitial r hRegion
        · intro j hj hCurrent
          exact hTrials r hr hRegion j hj.le hCurrent
        · intro hFinal
          change Holds (before r (count r)) at hFinal
          apply hTrials r hr hRegion (count r) le_rfl
          simpa only [trial, htLast, shiftZero] using hFinal
      rcases le_total h (9 / 32) with hLow | hHigh
      · rcases le_total (Y 3) (1 / 16) with hSmall | hLarge
        · exact go 0 (by norm_num) (by simpa [compatible] using And.intro (And.intro hh0 hLow) hSmall) rfl
        · exact go 1 (by norm_num) (by simpa [compatible] using And.intro (And.intro hh0 hLow) hLarge) rfl
      · rcases le_total (Y 3) (1 / 16) with hSmall | hLarge
        · exact go 2 (by norm_num) (by simpa [compatible] using And.intro (And.intro hHigh hh1) hSmall) rfl
        · exact go 3 (by norm_num) (by simpa [compatible] using And.intro (And.intro hHigh hh1) hLarge) rfl
theorem long_first_two_g_trials_scalar_profile_bounds : ∀ a ∈ ([(0, 0, 0, 17920000),
          (-65492, 1005957120000, 3065856, 17920000),
          (100000, -1536000000000, 0, 17920000),
          (262625, 0, 0, 3065856),
          (-164103, 2520619468800, 9369600, 17920000),
          (67464, -1036247040000, 9369600, 17920000),
          (47619, -731427840000, 9369600, 17920000)] : List (ℤ × ℤ × ℤ × ℤ)), ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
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
    let row0 : Profile := (0, 0, [0, 17920000], [0], [0])
    let row1 : Profile := (-65492, 1005957120000, [3065856, 3840000, 15360000, 17920000], [4, 0, 0], [1, 2, 0])
    let row2 : Profile := (100000, -1536000000000, [0, 15360000, 17920000], [0, 2], [0, 1])
    let row3 : Profile := (262625, 0, [0, 2880000, 3065856], [0, 4], [3, 1])
    let row4 : Profile := (-164103, 2520619468800, [9369600, 10240000, 15360000, 17920000], [3, 0, 0], [1, 1, 0])
    let row5 : Profile := (67464, -1036247040000, [9369600, 15360000, 17920000], [0, 2], [0, 1])
    let row6 : Profile := (47619, -731427840000, [9369600, 15360000, 17920000], [0, 2], [0, 1])
    let profiles : List Profile := [row0, row1, row2, row3, row4, row5, row6]
    let descriptors : List Descriptor := [(0, 0, 0, 17920000),
        (-65492, 1005957120000, 3065856, 17920000),
        (100000, -1536000000000, 0, 17920000),
        (262625, 0, 0, 3065856),
        (-164103, 2520619468800, 9369600, 17920000),
        (67464, -1036247040000, 9369600, 17920000),
        (47619, -731427840000, 9369600, 17920000)]
    change ∀ a ∈ descriptors, ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
      (fun z : ℝ =>
        (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
        (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
          (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z) ((n : ℝ) / (2 : ℝ) ^ d)
    have hPiece0_0 : checked row0 0 = 0 := by
      norm_num [checked, residual, row0, xAt, nAt, abs, max_def, min_def]
    have hPiece1_0 : checked row1 0 = 0 := by
      norm_num [checked, residual, row1, xAt, nAt, abs, max_def, min_def]
    have hPiece1_1 : checked row1 1 = 0 := by
      norm_num [checked, residual, row1, xAt, nAt, abs, max_def, min_def]
    have hPiece1_2 : checked row1 2 = 0 := by
      norm_num [checked, residual, row1, xAt, nAt, abs, max_def, min_def]
    have hPiece2_0 : checked row2 0 = 0 := by
      norm_num [checked, residual, row2, xAt, nAt, abs, max_def, min_def]
    have hPiece2_1 : checked row2 1 = 0 := by
      norm_num [checked, residual, row2, xAt, nAt, abs, max_def, min_def]
    have hPiece3_0 : checked row3 0 = 0 := by
      norm_num [checked, residual, row3, xAt, nAt, abs, max_def, min_def]
    have hPiece3_1 : checked row3 1 = 0 := by
      norm_num [checked, residual, row3, xAt, nAt, abs, max_def, min_def]
    have hPiece4_0 : checked row4 0 = 0 := by
      norm_num [checked, residual, row4, xAt, nAt, abs, max_def, min_def]
    have hPiece4_1 : checked row4 1 = 0 := by
      norm_num [checked, residual, row4, xAt, nAt, abs, max_def, min_def]
    have hPiece4_2 : checked row4 2 = 0 := by
      norm_num [checked, residual, row4, xAt, nAt, abs, max_def, min_def]
    have hPiece5_0 : checked row5 0 = 0 := by
      norm_num [checked, residual, row5, xAt, nAt, abs, max_def, min_def]
    have hPiece5_1 : checked row5 1 = 0 := by
      norm_num [checked, residual, row5, xAt, nAt, abs, max_def, min_def]
    have hPiece6_0 : checked row6 0 = 0 := by
      norm_num [checked, residual, row6, xAt, nAt, abs, max_def, min_def]
    have hPiece6_1 : checked row6 1 = 0 := by
      norm_num [checked, residual, row6, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      change [checked row0 0 + (0),
        checked row1 0 + (checked row1 1 + (checked row1 2 + (0))),
        checked row2 0 + (checked row2 1 + (0)),
        checked row3 0 + (checked row3 1 + (0)),
        checked row4 0 + (checked row4 1 + (checked row4 2 + (0))),
        checked row5 0 + (checked row5 1 + (0)),
        checked row6 0 + (checked row6 1 + (0))] = List.replicate profiles.length 0
      simp only [hPiece0_0, hPiece1_0, hPiece1_1, hPiece1_2, hPiece2_0, hPiece2_1, hPiece3_0, hPiece3_1,
        hPiece4_0, hPiece4_1, hPiece4_2, hPiece5_0, hPiece5_1, hPiece6_0, hPiece6_1, add_zero] <;> rfl
    have hDescriptors : profiles.map descriptor = descriptors := by rfl
    exact long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles descriptors hErrors hDescriptors
theorem long_analytic_table_a_tail_of_remaining_ordered_trials :
        (fun (P : ℕ → ℕ) (counts : List ℕ) (ts vs : List (List ℤ)) =>
          (fun (count : ℕ → ℕ) (t v : ℕ → ℕ → ℤ)
            (shift : ℤ → ℤ → ℕ → (ℤ × ℤ) → ℤ × ℤ) =>
            (fun initial : ℕ → ℕ → ℤ × ℤ =>
              (fun trial : ℕ → ℕ → ℕ → ℤ × ℤ =>
                (∀ (h c : ℝ), 1 / 4 ≤ h → h ≤ 1 / 3 →
                  c = 2 / 3 + (128 / 33 : ℝ) * (h - 1 / 4) →
                  (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
                    ∀ (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ),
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
                      ∀ r < 4,
                        ((if r < 2 then 1 / 4 ≤ h ∧ h ≤ 9 / 32 else 9 / 32 ≤ h ∧ h ≤ 1 / 3) ∧
                          (if r % 2 = 0 then Y 3 ≤ 1 / 16 else 1 / 16 ≤ Y 3)) →
                        ∀ j ≤ count r, (r ≠ 0 ∨ j ≠ 0) →
                          (∀ i < 20, ((trial r j i).1 : ℝ) / 60000 ≤ Y i ∧
                            Y i ≤ ((trial r j i).2 : ℝ) / 60000) → S ≤ 67 / 2000)
                    (fun l j => ((4 : ℝ) / 3 + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
                      (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
                    (fun q => 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ))) →
                LongTargets.A_tail)
                (fun r j i => shift (t r j) (v r j) i
                  ((List.range j).foldl (fun box k => shift (-t r k) (v r k) i box) (initial r i))))
              (fun r i => shift (if r % 2 = 0 then -4 else 4) 3750 i
                (0, if r < 2 then 16875 else 20000)))
            (fun r => (counts[r]?).getD 0)
            (fun r j => (((ts[r]?).getD [])[j]?).getD 0)
            (fun r j => (((vs[r]?).getD [])[j]?).getD 0)
            (fun s w i box =>
              (if 0 < s ∧ s.natAbs ≤ i + 1 then max box.1 w else box.1,
               if s < 0 ∧ i + 1 ≤ s.natAbs then min box.2 w else box.2)))
          (fun q => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[q]?).getD 0)
          [24,23,31,29]
          [
            [1,2,3,5,6,7,8,9,-12,-11,-10,-9,-8,-7,-6,-5,1,2,3,4,5,6,8,9,0],
            [1,2,3,4,5,6,7,8,-12,-11,-10,-9,-7,-6,-5,-4,-3,-2,1,2,4,5,6,0],
            [1,2,5,6,7,8,9,-12,-11,-10,-9,-7,-6,-5,-4,-3,1,2,3,6,7,8,9,-12,-11,-10,-9,-7,-6,-5,-4,0],
            [1,2,3,4,5,6,7,8,9,-12,-11,-10,-9,-3,-2,1,2,3,4,5,9,-12,-11,-10,-9,-8,-7,-6,-3,0]]
          [
            [420,1470,2448,4620,4878,5442,8046,8076,3852,4512,3720,3480,3204,1338,1290,1014,168,534,1020,2448,2742,3300,6630,4782,0],
            [528,1980,2442,5700,5832,6264,7908,15264,13128,13026,12870,13074,4566,4506,4314,3870,678,582,138,1008,4974,4926,4752,0],
            [588,2004,6096,7662,8130,9810,9810,4686,4488,3630,3486,1794,1716,1380,900,120,258,984,1914,4728,5472,8220,7974,7434,7212,6954,6726,3462,3492,3450,3480,0],
            [978,3324,4026,7908,8040,8958,11658,16098,16224,9108,7458,7014,6186,192,96,450,1986,2508,6240,6114,15108,10362,9612,9012,10032,13956,5820,5802,1800,0]] := by
      intro hRemaining u hu0 hu1
      let P (q : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 24, 32, 64, 128, 256, 512] : List ℕ)[q]?).getD 0
      let p (q : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 5, 6, 7, 8, 9, 5, 3, 1, 1, 1, 1] : List ℕ)[q]?).getD 0
      let k (q : ℕ) : ℕ := (([0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 3, 5, 6, 7, 8] : List ℕ)[q]?).getD 0
      let h : ℝ := max u (1 / 4)
      let c : ℝ := 2 / 3 + (128 / 33 : ℝ) * (h - 1 / 4)
      have hBoundary : 1 / 4 ≤ h ∧ h ≤ 1 / 3 ∧ u ≤ h ∧
          2 / 3 ≤ c ∧ c ≤ 98 / 99 ∧
          (∀ d m : ℕ, (m : ℝ) ≤ (1 - u) * (2 : ℝ) ^ d →
            c * (m : ℝ) ≤ (LongAudit.B d m : ℝ)) :=
        (long_dyadic_boundary_affine_coefficient_above_five_twentyfourths
          LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl)).2
          u u hu0.le le_rfl hu1
      obtain ⟨hh0, hh1, huh, hcLow, hcHigh, hRatio⟩ := hBoundary
      have hc0 : 0 ≤ c := le_trans (by norm_num) hcLow
      have hc1 : c ≤ 1 := hcHigh.trans (by norm_num)
      have hc : c = 2 / 3 + (128 / 33 : ℝ) * (h - 1 / 4) := rfl
      have hGrid := long_analytic_table_a_twenty_block_aligned_grid
      have hFirst : P 0 = 1 := hGrid.1
      have hLast : P 20 = 512 := hGrid.2.1
      have hMono : StrictMonoOn P (Set.Icc 0 20) := hGrid.2.2.1
      have hAligned : ∀ q < 20, ∃ i j : ℕ, 1 ≤ i ∧ i ≤ 15 ∧ (i = 8 → 2 ^ j ≤ 2) ∧
          P q = i * 2 ^ j ∧ P (q + 1) = (i + 1) * 2 ^ j := by
        intro q hq
        obtain ⟨hp0, hp1, hEight, hStart, hEnd, _⟩ := hGrid.2.2.2.1 q hq
        exact ⟨p q, k q, hp0, hp1, hEight, hStart, hEnd⟩
      refine ⟨h, c, huh, hh1, hc0, hc1, hRatio, ?_⟩
      refine long_shared_cap_of_ordered_aggregate_cut_bounds
        4 20 P hFirst hLast hMono hAligned h c (67 / 2000) hh1 hc0 hc1 ?_
      intro d S Y U hData hY hLift hRaw
      refine long_analytic_table_a_four_region_threshold_coverage h S hh0 hh1 Y hY
        (fun q hq => ⟨(hData q hq).1, (hData q hq).2.1⟩) ?_
      intro r hr hRegion j hj hHolds
      by_cases hr0 : r = 0
      · subst r
        by_cases hj0 : j = 0
        · subst j
          have hLocal : (1 : ℝ) / 4 ≤ h ∧ h ≤ 9 / 32 := hRegion.1
          have hThree : Y 3 ≤ 1 / 16 := hRegion.2
          have hAtZero := (hHolds 0 (by norm_num)).1
          change ((420 : ℤ) : ℝ) / 60000 ≤ Y 0 at hAtZero
          have hLower : (7 : ℝ) / 1000 ≤ Y 0 := by
            calc
              (7 : ℝ) / 1000 = ((420 : ℤ) : ℝ) / 60000 := by norm_num
              _ ≤ Y 0 := hAtZero
          exact long_analytic_table_a_region_zero_first_trial_score_bound
            h c hLocal.1 hLocal.2 hc d S Y U hData hY hLift hRaw hThree hLower
        · exact hRemaining h c hh0 hh1 hc d S Y U hData hY hLift hRaw
            0 hr hRegion j hj (Or.inr hj0) hHolds
      · exact hRemaining h c hh0 hh1 hc d S Y U hData hY hLift hRaw
          r hr hRegion j hj (Or.inl hr0) hHolds
theorem long_analytical_table_g_second_trial_score_of_defect_lines (S : ℝ) (Y U : ℕ → ℝ) (hMono : ∀ i : ℕ, i + 1 < 31 → Y i ≤ Y (i + 1)) :
      (fun (P K : ℕ → ℕ) (l r m b : ℕ → ℤ) =>
        (fun (A : ℕ → ℕ → ℝ) (H : ℕ → ℝ) =>
          (∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000) → (∀ q < 31, (m q : ℝ) / 100000 * Y q + (b q : ℝ) / 6144000000000 ≤ U q) → (∀ t < 24, S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
          ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
            (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) → S ≤ (11 : ℝ) / 400)
          (fun l j => ((4 : ℝ) / 3 + (1 - 101 / 112 * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
          (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ))
          (fun q => (1 : ℝ) / (P q : ℝ) - 1 / (P (q + 1) : ℝ)))
        (fun i => (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64,
          96, 128, 256, 512] : List ℕ)[i]?).getD 0)
        (fun i => (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0)
        (fun i => (([0, 0, 0, 0, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150,
          9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150] : List ℤ)[i]?).getD 0)
        (fun i => (([2994, 2994, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500, 17500] : List ℤ)[i]?).getD 0)
        (fun i => (([262625, 262625, 0, 0, -164103, -164103, -164103, 67464, 0, 100000, 100000, 100000, 100000, 0, 47619,
          100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000,
          100000, 100000, 100000, 100000] : List ℤ)[i]?).getD 0)
        (fun i => (([0, 0, 0, 0, 2520619468800, 2520619468800, 2520619468800, -1036247040000, 0, -1536000000000,
          -1536000000000, -1536000000000, -1536000000000, 0, -731427840000, -1536000000000,
          -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
          -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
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
    let l (i : ℕ) : ℤ := (([0, 0, 0, 0, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150,
        9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150] : List ℤ)[i]?).getD 0
    let r (i : ℕ) : ℤ := (([2994, 2994, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
        17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
        17500, 17500, 17500] : List ℤ)[i]?).getD 0
    let m (i : ℕ) : ℤ := (([262625, 262625, 0, 0, -164103, -164103, -164103, 67464, 0, 100000, 100000, 100000, 100000, 0, 47619,
        100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000, 100000,
        100000, 100000, 100000, 100000] : List ℤ)[i]?).getD 0
    let b (i : ℕ) : ℤ := (([0, 0, 0, 0, 2520619468800, 2520619468800, 2520619468800, -1036247040000, 0, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, 0, -731427840000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000, -1536000000000,
        -1536000000000, -1536000000000, -1536000000000] : List ℤ)[i]?).getD 0
    let A (l j : ℕ) : ℝ := ((4 : ℝ) / 3 + (1 - 101 / 112 * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
        (2 * (LongAudit.F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
    let H (q : ℕ) : ℝ := 1 / (P q : ℝ) - 1 / (P (q + 1) : ℝ)
    change (∀ q < 31, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000) → (∀ q < 31, (m q : ℝ) / 100000 * Y q + (b q : ℝ) / 6144000000000 ≤ U q) → (∀ t < 24, S ≤ ((4 : ℝ) / 3 + 7) * (7 / 24) / 512 + ∑ q ∈ Finset.range 31,
        ((A (P (K t)) (P q) - A (P (K t)) (P (q + 1))) * Y q -
          (if K t ≤ q then (1 : ℝ) else 0) * H q * U q)) → S ≤ (11 : ℝ) / 400
    intro hBox hU hCut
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
    let pairs : List (ℕ × ℕ) := [(0, 13405680), (1, 2056740), (2, 1806100), (3, 4452105), (4, 3850824)]
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 13405680), (1, 2, 2056740), (2, 3, 1806100), (3, 4, 4452105), (4, 5, 3850824)]
    let Block := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
    let blocks : List Block := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5), (4, 5, 5, 6, 5, 7),
        (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13), (8, 9, 9, 10, 13, 15), (9, 10,
        10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22), (12, 13, 13, 14, 22, 25),
        (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35), (16, 9, 18, 20, 35,
        40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57), (20, 13, 26,
        28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100), (24,
        5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192), (27, 2, 64, 96, 192,
        304), (28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let results : List (ℤ × ℤ × ℤ) := [(-40868160, 93188640, -13405680), (1169310240, -126096480, -17519160), (-211497120, 78176160,
        -22937460), (7110494400, -2628302400, -40745880), (-1800000000, -3882325500, -60000000),
        (1800000000, -6303983220, -60000000), (-11040000000, -9380134656, -60000000), (41760000000,
        -8564232576, -60000000), (19800000000, -10012142400, -60000000), (28200000000, 0, -60000000),
        (-5760000000, 0, -60000000), (57600000000, 0, -60000000), (9480000000, 0, -60000000),
        (24120000000, 0, -60000000), (-40320000000, 0, -60000000), (109440000000, 0, -60000000),
        (72000000000, 0, -60000000), (96000000000, 0, -60000000), (36000000000, 0, -60000000),
        (171360000000, 0, -60000000), (84480000000, 0, -60000000), (123840000000, 0, -60000000),
        (5760000000, 0, -60000000), (124800000000, 0, -60000000), (115200000000, 0, -60000000),
        (195840000000, 0, -60000000), (153600000000, 0, -60000000), (161280000000, 0, -60000000),
        (253440000000, 0, -60000000), (245760000000, 0, -60000000), (583680000000, 0, -60000000)]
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
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = 60000000 := by norm_num [cuts]
    let rowAt (q : ℕ) : ℤ × ℤ × ℤ := (results[q]?).getD (0, 0, 0)
    let signed (q : ℕ) : ℤ :=
      10000000 * (3696 * (rowAt q).1 + 9999 * (rowAt q).2.1) * (J q : ℤ) ^ 2 +
        25572298752000 * (J q : ℤ) * (rowAt q).2.2 * m q - (if q = 31 - 1 then 5897749490093260800 * 0 else 0)
    let Cfix : ℤ := 60000000 * (23998004110080000000000000 * ((4 : ℤ) + 21) * 28 - 1769324847027978240000000000 * 55) +
      3686093431308288000000 * 0 * 28 + 24972948000 * ((List.range 31).map (fun q => (rowAt q).2.2 * (J q : ℤ) * b q)).sum
    let EndpointInput := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ
    let input (q : ℕ) : EndpointInput := ((rowAt q).1, (rowAt q).2.1, (rowAt q).2.2, J q, m q, b q)
    let inputs : List EndpointInput := [(-40868160, 93188640, -13405680, 11531520, 262625, 0), (1169310240, -126096480, -17519160, 3843840,
        262625, 0), (-211497120, 78176160, -22937460, 1921920, 0, 0), (7110494400, -2628302400,
        -40745880, 1153152, 0, 0), (-1800000000, -3882325500, -60000000, 768768, -164103,
        2520619468800), (1800000000, -6303983220, -60000000, 549120, -164103, 2520619468800),
        (-11040000000, -9380134656, -60000000, 411840, -164103, 2520619468800), (41760000000,
        -8564232576, -60000000, 320320, 67464, -1036247040000), (19800000000, -10012142400, -60000000,
        256256, 0, 0), (28200000000, 0, -60000000, 209664, 100000, -1536000000000), (-5760000000, 0,
        -60000000, 174720, 100000, -1536000000000), (57600000000, 0, -60000000, 147840, 100000,
        -1536000000000), (9480000000, 0, -60000000, 126720, 100000, -1536000000000), (24120000000, 0,
        -60000000, 109824, 0, 0), (-40320000000, 0, -60000000, 96096, 47619, -731427840000),
        (109440000000, 0, -60000000, 160160, 100000, -1536000000000), (72000000000, 0, -60000000,
        128128, 100000, -1536000000000), (96000000000, 0, -60000000, 104832, 100000, -1536000000000),
        (36000000000, 0, -60000000, 87360, 100000, -1536000000000), (171360000000, 0, -60000000, 73920,
        100000, -1536000000000), (84480000000, 0, -60000000, 63360, 100000, -1536000000000),
        (123840000000, 0, -60000000, 54912, 100000, -1536000000000), (5760000000, 0, -60000000, 48048,
        100000, -1536000000000), (124800000000, 0, -60000000, 144144, 100000, -1536000000000),
        (115200000000, 0, -60000000, 96096, 100000, -1536000000000), (195840000000, 0, -60000000, 68640,
        100000, -1536000000000), (153600000000, 0, -60000000, 51480, 100000, -1536000000000),
        (161280000000, 0, -60000000, 120120, 100000, -1536000000000), (253440000000, 0, -60000000,
        60060, 100000, -1536000000000), (245760000000, 0, -60000000, 90090, 100000, -1536000000000),
        (583680000000, 0, -60000000, 45045, 100000, -1536000000000)]
    let coeff (a : EndpointInput) : ℤ :=
      let (v, t, q, j, m, _b) := a
      10000000 * (3696 * v + 9999 * t) * j ^ 2 + 25572298752000 * j * q * m
    let fixedPart (a : EndpointInput) : ℤ :=
      let (_v, _t, q, j, _m, b) := a
      q * j * b
    let row : List ℤ := [1918032387742472601600000000, -144143805990017433600000000, -366854060544491520000000000,
        -111635972491051008000000000, -75174790622387045990400000000000,
        -31743747651441183621120000000000, -124593919228316793176064000000000,
        37343910497352583348224000000000, -17684561927816516468736000000000,
        13647684770463744000000000000000, -33306849737441280000000000000000,
        23846916084203520000000000000000, -13816729876561920000000000000000,
        10752359614591795200000000000000, -20782538801103049850880000000000,
        79182747783659520000000000000000, 24027868292972544000000000000000,
        22908613721849856000000000000000, -3249448754872320000000000000000,
        23265283984588800000000000000000, 2813200155279360000000000000000,
        5376179807295897600000000000000, -6880707738442137600000000000000,
        73721868626165760000000000000000, 24573956208721920000000000000000,
        23570937587957760000000000000000, 7146507672944640000000000000000,
        67578379573985280000000000000000, 24573956208721920000000000000000,
        59899018258759680000000000000000, 36860934313082880000000000000000]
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
    have hFixed : Cfix = -6030707221387485532127232000000000000 := by
      dsimp only [Cfix]
      rw [hFixedMap]
      rfl
    let G (q : ℕ) : ℕ := (([0, 5, 6, 7, 11, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ)[q]?).getD 0
    let sumPrefix (p : ℕ) (f : ℕ → ℤ) : ℤ := ((List.range p).map f).sum
    let prefixValue (q : ℕ) : ℤ := sumPrefix q (fun i => (row[i]?).getD 0)
    let groupSum (q : ℕ) : ℤ := prefixValue (G (q + 1)) - prefixValue (G q)
    let support (q : ℕ) : ℤ := max 0 (groupSum q) * r (G q) + min 0 (groupSum q) * l (G (q + 1) - 1)
    let discrepancy (q : ℕ) : ℤ := max 0 ((G q : ℤ) + 1 - (G (q + 1) : ℤ)) +
      sumPrefix (G (q + 1) - G q - 1) (fun u =>
        max 0 (max 0 (groupSum q) - (prefixValue (G q + 1 + u) - prefixValue (G q))))
    have hZero : sumPrefix 18 discrepancy + max 0 (-6030707221387485532127232000000000000 + sumPrefix 18 support) = 0 := by
      change ((List.range 18).map discrepancy).sum + max 0 (-6030707221387485532127232000000000000 + ((List.range 18).map support).sum) = 0
      have hDiscrepancy : (List.range 18).map discrepancy = List.replicate 18 0 := by rfl
      have hSupport : (List.range 18).map support = [-687837481298120711061504000000000000, -290455291010686830133248000000000000,
        -1140034360939098657560985600000000000, 3213044774290391040000000000000,
        122869781043609600000000000000, 1385698086214041600000000000000000000,
        420487695127019520000000000000000000, 344035386922106880000000000000000000,
        407142469730304000000000000000000000, 22901763922329600000000000000000000,
        1290132700957900800000000000000000000, 430044233652633600000000000000000000,
        412491407789260800000000000000000000, 125063884276531200000000000000000000,
        1182621642544742400000000000000000000, 430044233652633600000000000000000000,
        1048232819528294400000000000000000000, 645066350478950400000000000000000000] := by rfl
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
      60000000 55 0 28 9999 28 9999 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      cuts blocks results hCutData hBlockData 18 18 G G row row (-6030707221387485532127232000000000000) (-6030707221387485532127232000000000000)
      (by rfl) (by rfl) (by rfl) (by rfl) hWData
      (by simpa only [Nat.cast_ofNat] using hRaw) hResult hRow hFixed hZero hRow hFixed hZero
    linarith only [hScore]
theorem long_averaged_defect_of_signed_profile_lookup (d n n₀ : ℕ) (hn₀ : 0 < n₀)
          (P : ℕ → ℕ) (hSingleton : ∀ q < n, q < n₀ → P (q + 1) = P q + 1)
          (h : ℝ) (H : ℤ) (hThird : h ≤ 1 / 3) (hCap : h ≤ (H : ℝ) / 60000)
          (Y U : ℕ → ℝ)
          (hLift : ∀ q < n, ∀ lo hi s b : ℝ,
            ((P (q + 1) = P q + 1 ∧ lo ≤ Y q ∧ Y q ≤ hi) ∨
              ((if q = 0 then lo ≤ 0 else lo ≤ Y (q - 1)) ∧
                (if q + 1 = n then h ≤ hi else Y (q + 1) ≤ hi))) →
            (∀ k : ℕ, k ≤ 2 ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ h →
              lo ≤ (k : ℝ) / (2 : ℝ) ^ d → (k : ℝ) / (2 : ℝ) ^ d ≤ hi →
              s * ((k : ℝ) / (2 : ℝ) ^ d) + b ≤
                (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * ((k : ℝ) / (2 : ℝ) ^ d)) →
            s * Y q + b ≤ U q)
          (l r m b : ℕ → ℤ)
        (ds : List (ℤ × ℤ × ℤ × ℤ)) (idx : ℕ → ℕ) (L₀ R₀ : ℤ)
        (hBox : ∀ q < n, (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000)
        (hScalar : ∀ a ∈ ds, ∀ d k : ℕ, 3 * k ≤ 2 ^ d →
          (fun z : ℝ =>
            (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
            (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
              (LongAudit.B d k : ℝ) / (2 : ℝ) ^ d - 2 * z) ((k : ℝ) / (2 : ℝ) ^ d)) :
        (fun D : ℕ → ℤ × ℤ × ℤ × ℤ =>
          (List.range n).map (fun q => ((D q).1, (D q).2.1,
            max 0 ((D q).2.2.1 - 1024 * l (if q < n₀ then q else q - 1)) +
              max 0 (1024 * (if q < n₀ then r q else if q + 1 = n then H else r (q + 1)) - (D q).2.2.2))) =
            (List.range n).map (fun q => (m q, b q, (0 : ℤ))) →
          ∀ q < n, (m q : ℝ) / 100000 * Y q + (b q : ℝ) / 6144000000000 ≤ U q)
          (fun q => (ds[idx q]?).getD (0, 0, L₀, R₀)) := by
      let D (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (ds[idx q]?).getD (0, 0, L₀, R₀)
      let residual (q : ℕ) : ℤ :=
        max 0 ((D q).2.2.1 - 1024 * l (if q < n₀ then q else q - 1)) +
          max 0 (1024 * (if q < n₀ then r q else if q + 1 = n then H else r (q + 1)) - (D q).2.2.2)
      change (List.range n).map (fun q => ((D q).1, (D q).2.1, residual q)) =
        (List.range n).map (fun q => (m q, b q, (0 : ℤ))) → _
      intro hCheck
      have hAt (q : ℕ) (hq : q < n) : ((D q).1, (D q).2.1, residual q) = (m q, b q, 0) := by
        simpa [List.getElem?_map, List.getElem?_range, hq] using
          congrArg (fun xs : List (ℤ × ℤ × ℤ) => (xs[q]?).getD (0, 0, 0)) hCheck
      have hCoefficients : (List.range n).map (fun q => ((D q).1, (D q).2.1)) =
          (List.range n).map (fun q => (m q, b q)) := by
        apply List.map_congr_left
        intro q hq
        exact congrArg (fun a : ℤ × ℤ × ℤ => (a.1, a.2.1)) (hAt q (List.mem_range.mp hq))
      have hResidual : (List.range n).map residual = List.replicate n 0 := by
        calc
          (List.range n).map residual = (List.range n).map (fun _ => (0 : ℤ)) := by
            apply List.map_congr_left
            intro q hq
            exact congrArg (fun a : ℤ × ℤ × ℤ => a.2.2) (hAt q (List.mem_range.mp hq))
          _ = List.replicate n 0 := by simp
      have hProfile : ∀ q < n, ∀ a : ℕ, 3 * a ≤ 2 ^ d →
          (fun z : ℝ =>
            ((D q).2.2.1 : ℝ) / 61440000 ≤ z → z ≤ ((D q).2.2.2 : ℝ) / 61440000 →
            ((D q).1 : ℝ) / 100000 * z + ((D q).2.1 : ℝ) / 6144000000000 ≤
              (LongAudit.B d a : ℝ) / (2 : ℝ) ^ d - 2 * z) ((a : ℝ) / (2 : ℝ) ^ d) := by
        intro q _ a ha hlo hhi
        cases hLookup : ds[idx q]? with
        | none =>
          have hNonnegative := (long_dyadic_defect_lower_envelope_and_affine_interval
            LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl) d a ha).1
          simpa [D, hLookup] using hNonnegative
        | some entry =>
          have hMem : entry ∈ ds := List.mem_of_getElem? hLookup
          simp only [D, hLookup, Option.getD_some] at hlo hhi ⊢
          exact hScalar entry hMem d a ha hlo hhi
      exact long_averaged_defect_of_signed_profile_assignments d n n₀ hn₀ P hSingleton h H
        hThird hCap Y U hLift l r m b D hBox hProfile hCoefficients hResidual
theorem long_g_scalar_profile_bounds_7_through_12 : ∀ a ∈ ([(314813, -165888, 0, 1867776),
          (10351, -158991360000, 0, 17920000),
          (-92056, 1121495040000, 3182592, 9369600),
          (0, 768000000000, 2666496, 9873408),
          (-66667, 1024001280000, 3158016, 17920000),
          (-43392, 666501120000, 3182592, 17920000)] : List (ℤ × ℤ × ℤ × ℤ)), ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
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
    let row7 : Profile := (314813, -165888, [0, 1680000, 1860000, 1867776], [0, 5, 5], [4, 3, 4])
    let row8 : Profile := (10351, -158991360000, [0, 15360000, 17920000], [0, 2], [0, 1])
    let row9 : Profile := (-92056, 1121495040000, [3182592, 3840000, 9369600], [4, 0], [1, 2])
    let row10 : Profile := (0, 768000000000, [2666496, 7680000, 9873408], [0, 0], [3, 1])
    let row11 : Profile := (-66667, 1024001280000, [3158016, 3840000, 15360000, 17920000], [4, 0, 0], [1, 2, 0])
    let row12 : Profile := (-43392, 666501120000, [3182592, 15360000, 17920000], [0, 0], [2, 0])
    let profiles : List Profile := [row7, row8, row9, row10, row11, row12]
    let descriptors : List Descriptor := [(314813, -165888, 0, 1867776),
        (10351, -158991360000, 0, 17920000),
        (-92056, 1121495040000, 3182592, 9369600),
        (0, 768000000000, 2666496, 9873408),
        (-66667, 1024001280000, 3158016, 17920000),
        (-43392, 666501120000, 3182592, 17920000)]
    change ∀ a ∈ descriptors, ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
        (fun z : ℝ =>
          (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
          (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
            (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z) ((n : ℝ) / (2 : ℝ) ^ d)
    have hPiece7_0 : checked row7 0 = 0 := by
      norm_num [checked, residual, row7, xAt, nAt, abs, max_def, min_def]
    have hPiece7_1 : checked row7 1 = 0 := by
      norm_num [checked, residual, row7, xAt, nAt, abs, max_def, min_def]
    have hPiece7_2 : checked row7 2 = 0 := by
      norm_num [checked, residual, row7, xAt, nAt, abs, max_def, min_def]
    have hPiece8_0 : checked row8 0 = 0 := by
      norm_num [checked, residual, row8, xAt, nAt, abs, max_def, min_def]
    have hPiece8_1 : checked row8 1 = 0 := by
      norm_num [checked, residual, row8, xAt, nAt, abs, max_def, min_def]
    have hPiece9_0 : checked row9 0 = 0 := by
      norm_num [checked, residual, row9, xAt, nAt, abs, max_def, min_def]
    have hPiece9_1 : checked row9 1 = 0 := by
      norm_num [checked, residual, row9, xAt, nAt, abs, max_def, min_def]
    have hPiece10_0 : checked row10 0 = 0 := by
      norm_num [checked, residual, row10, xAt, nAt, abs, max_def, min_def]
    have hPiece10_1 : checked row10 1 = 0 := by
      norm_num [checked, residual, row10, xAt, nAt, abs, max_def, min_def]
    have hPiece11_0 : checked row11 0 = 0 := by
      norm_num [checked, residual, row11, xAt, nAt, abs, max_def, min_def]
    have hPiece11_1 : checked row11 1 = 0 := by
      norm_num [checked, residual, row11, xAt, nAt, abs, max_def, min_def]
    have hPiece11_2 : checked row11 2 = 0 := by
      norm_num [checked, residual, row11, xAt, nAt, abs, max_def, min_def]
    have hPiece12_0 : checked row12 0 = 0 := by
      norm_num [checked, residual, row12, xAt, nAt, abs, max_def, min_def]
    have hPiece12_1 : checked row12 1 = 0 := by
      norm_num [checked, residual, row12, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      change [checked row7 0 + (checked row7 1 + (checked row7 2 + (0))),
        checked row8 0 + (checked row8 1 + (0)),
        checked row9 0 + (checked row9 1 + (0)),
        checked row10 0 + (checked row10 1 + (0)),
        checked row11 0 + (checked row11 1 + (checked row11 2 + (0))),
        checked row12 0 + (checked row12 1 + (0))] = List.replicate profiles.length 0
      simp only [hPiece7_0, hPiece7_1, hPiece7_2, hPiece8_0, hPiece8_1, hPiece9_0, hPiece9_1, hPiece10_0,
        hPiece10_1, hPiece11_0, hPiece11_1, hPiece11_2, hPiece12_0, hPiece12_1, add_zero]
      rfl
    have hDescriptors : profiles.map descriptor = descriptors := by rfl
    exact long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles descriptors hErrors hDescriptors
theorem long_g_scalar_profile_bounds_13_through_20 : ∀ a ∈ ([(260328, 0, 0, 3182592),
          (100000, 0, 0, 9873408),
          (-200000, 3072000000000, 11489280, 17920000),
          (-21508, 330362880000, 11489280, 17920000),
          (-17857, 274283520000, 11489280, 17920000),
          (471739, 0, 0, 706560),
          (67380, -3686400, 0, 11489280),
          (-42857, 658283520000, 1867776, 17920000)] : List (ℤ × ℤ × ℤ × ℤ)), ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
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
    let row13 : Profile := (260328, 0, [0, 2880000, 3182592], [0, 4], [3, 1])
    let row14 : Profile := (100000, 0, [0, 9873408], [0], [1])
    let row15 : Profile := (-200000, 3072000000000, [11489280, 17920000], [0], [1])
    let row16 : Profile := (-21508, 330362880000, [11489280, 15360000, 17920000], [0, 0], [1, 0])
    let row17 : Profile := (-17857, 274283520000, [11489280, 15360000, 17920000], [0, 0], [1, 0])
    let row18 : Profile := (471739, 0, [0, 706560], [0], [5])
    let row19 : Profile := (67380, -3686400, [0, 11489280], [0], [1])
    let row20 : Profile := (-42857, 658283520000, [1867776, 1920000, 7680000, 15360000, 17920000], [5, 0, 0, 0], [2, 3, 1, 0])
    let profiles : List Profile := [row13, row14, row15, row16, row17, row18, row19, row20]
    let descriptors : List Descriptor := [(260328, 0, 0, 3182592),
        (100000, 0, 0, 9873408),
        (-200000, 3072000000000, 11489280, 17920000),
        (-21508, 330362880000, 11489280, 17920000),
        (-17857, 274283520000, 11489280, 17920000),
        (471739, 0, 0, 706560),
        (67380, -3686400, 0, 11489280),
        (-42857, 658283520000, 1867776, 17920000)]
    change ∀ a ∈ descriptors, ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
        (fun z : ℝ =>
          (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
          (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
            (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z) ((n : ℝ) / (2 : ℝ) ^ d)
    have hPiece13_0 : checked row13 0 = 0 := by
      norm_num [checked, residual, row13, xAt, nAt, abs, max_def, min_def]
    have hPiece13_1 : checked row13 1 = 0 := by
      norm_num [checked, residual, row13, xAt, nAt, abs, max_def, min_def]
    have hPiece14_0 : checked row14 0 = 0 := by
      norm_num [checked, residual, row14, xAt, nAt, abs, max_def, min_def]
    have hPiece15_0 : checked row15 0 = 0 := by
      norm_num [checked, residual, row15, xAt, nAt, abs, max_def, min_def]
    have hPiece16_0 : checked row16 0 = 0 := by
      norm_num [checked, residual, row16, xAt, nAt, abs, max_def, min_def]
    have hPiece16_1 : checked row16 1 = 0 := by
      norm_num [checked, residual, row16, xAt, nAt, abs, max_def, min_def]
    have hPiece17_0 : checked row17 0 = 0 := by
      norm_num [checked, residual, row17, xAt, nAt, abs, max_def, min_def]
    have hPiece17_1 : checked row17 1 = 0 := by
      norm_num [checked, residual, row17, xAt, nAt, abs, max_def, min_def]
    have hPiece18_0 : checked row18 0 = 0 := by
      norm_num [checked, residual, row18, xAt, nAt, abs, max_def, min_def]
    have hPiece19_0 : checked row19 0 = 0 := by
      norm_num [checked, residual, row19, xAt, nAt, abs, max_def, min_def]
    have hPiece20_0 : checked row20 0 = 0 := by
      norm_num [checked, residual, row20, xAt, nAt, abs, max_def, min_def]
    have hPiece20_1 : checked row20 1 = 0 := by
      norm_num [checked, residual, row20, xAt, nAt, abs, max_def, min_def]
    have hPiece20_2 : checked row20 2 = 0 := by
      norm_num [checked, residual, row20, xAt, nAt, abs, max_def, min_def]
    have hPiece20_3 : checked row20 3 = 0 := by
      norm_num [checked, residual, row20, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      change [checked row13 0 + (checked row13 1 + (0)),
        checked row14 0 + (0),
        checked row15 0 + (0),
        checked row16 0 + (checked row16 1 + (0)),
        checked row17 0 + (checked row17 1 + (0)),
        checked row18 0 + (0),
        checked row19 0 + (0),
        checked row20 0 + (checked row20 1 + (checked row20 2 + (checked row20 3 + (0))))] = List.replicate profiles.length 0
      simp only [hPiece13_0, hPiece13_1, hPiece14_0, hPiece15_0, hPiece16_0, hPiece16_1, hPiece17_0, hPiece17_1,
        hPiece18_0, hPiece19_0, hPiece20_0, hPiece20_1, hPiece20_2, hPiece20_3, add_zero]
      rfl
    have hDescriptors : profiles.map descriptor = descriptors := by rfl
    exact long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles descriptors hErrors hDescriptors
end Frankl.Literature


#print axioms Frankl.Literature.long_signed_integer_endpoint_common_scaling_equality
#check Frankl.Literature.long_signed_integer_endpoint_common_scaling_equality

#print axioms Frankl.Literature.long_signed_threshold_chain_propagation
#check Frankl.Literature.long_signed_threshold_chain_propagation

#print axioms Frankl.Literature.long_signed_profile_endpoint_scaling_soundness
#check Frankl.Literature.long_signed_profile_endpoint_scaling_soundness

#print axioms Frankl.Literature.long_g01_witness_obligations_imply_covered_endpoint
#check Frankl.Literature.long_g01_witness_obligations_imply_covered_endpoint

#print axioms Frankl.Literature.longcert_node_inclusive_split_child_coverage
#check Frankl.Literature.longcert_node_inclusive_split_child_coverage

#print axioms Frankl.Literature.longcert_a02_first_left_box_and_scan_witness
#check Frankl.Literature.longcert_a02_first_left_box_and_scan_witness

#print axioms Frankl.Literature.longcert_goodcuts_sparse_to_dense_normalized_sum
#check Frankl.Literature.longcert_goodcuts_sparse_to_dense_normalized_sum

#print axioms Frankl.Literature.longcert_a01_interval_width_getd_path_identity
#check Frankl.Literature.longcert_a01_interval_width_getd_path_identity

#print axioms Frankl.Literature.long_exact_grouped_signed_test_implies_real_score_endpoint
#check Frankl.Literature.long_exact_grouped_signed_test_implies_real_score_endpoint

#print axioms Frankl.Literature.long_table_d_two_analytic_bit_sum_caps
#check Frankl.Literature.long_table_d_two_analytic_bit_sum_caps

#print axioms Frankl.Literature.long_cert_scan_runrows_width_and_a01_getd
#check Frankl.Literature.long_cert_scan_runrows_width_and_a01_getd

#print axioms Frankl.Literature.long_exact_signed_endpoints_imply_interpolated_score_bound
#check Frankl.Literature.long_exact_signed_endpoints_imply_interpolated_score_bound

#print axioms Frankl.Literature.long_dyadic_defect_of_exact_affine_endpoint_tests
#check Frankl.Literature.long_dyadic_defect_of_exact_affine_endpoint_tests

#print axioms Frankl.Literature.long_table_g_cap_of_aligned_knot_strict_cut_contradiction
#check Frankl.Literature.long_table_g_cap_of_aligned_knot_strict_cut_contradiction

#print axioms Frankl.Literature.long_analytic_normalized_integer_cut_list_combination
#check Frankl.Literature.long_analytic_normalized_integer_cut_list_combination

#print axioms Frankl.Literature.long_dyadic_defect_of_signed_profile_interval_cover
#check Frankl.Literature.long_dyadic_defect_of_signed_profile_interval_cover

#print axioms Frankl.Literature.long_analytic_dyadic_knot_doubled_four_bit_prefix
#check Frankl.Literature.long_analytic_dyadic_knot_doubled_four_bit_prefix

#print axioms Frankl.Literature.long_table_b_g_shared_aligned_knots_scales_and_doubles
#check Frankl.Literature.long_table_b_g_shared_aligned_knots_scales_and_doubles

#print axioms Frankl.Literature.long_analytical_table_b_first_trial_signed_endpoint_bounds
#check Frankl.Literature.long_analytical_table_b_first_trial_signed_endpoint_bounds

#print axioms Frankl.Literature.long_table_g_ordered_trial_boxes_imply_strict_cut_contradiction
#check Frankl.Literature.long_table_g_ordered_trial_boxes_imply_strict_cut_contradiction

#print axioms Frankl.Literature.long_analytic_table_a_twenty_block_aligned_grid
#check Frankl.Literature.long_analytic_table_a_twenty_block_aligned_grid

#print axioms Frankl.Literature.long_shared_mixed_aligned_score_integer_row
#check Frankl.Literature.long_shared_mixed_aligned_score_integer_row

#print axioms Frankl.Literature.long_analytical_table_b_first_trial_defect_line_transfer
#check Frankl.Literature.long_analytical_table_b_first_trial_defect_line_transfer

#print axioms Frankl.Literature.long_grouped_integer_row_residual_implies_scaled_endpoint
#check Frankl.Literature.long_grouped_integer_row_residual_implies_scaled_endpoint

#print axioms Frankl.Literature.long_table_b_g_shared_knot_popcount_prefixes
#check Frankl.Literature.long_table_b_g_shared_knot_popcount_prefixes

#print axioms Frankl.Literature.long_analytic_table_a_twenty_one_knot_bit_sums
#check Frankl.Literature.long_analytic_table_a_twenty_one_knot_bit_sums

#print axioms Frankl.Literature.long_analytical_table_g_first_trial_signed_endpoint_bound
#check Frankl.Literature.long_analytical_table_g_first_trial_signed_endpoint_bound

#print axioms Frankl.Literature.long_shared_cap_of_ordered_aggregate_cut_bounds
#check Frankl.Literature.long_shared_cap_of_ordered_aggregate_cut_bounds

#print axioms Frankl.Literature.long_analytical_table_g_first_trial_averaged_defect_lines
#check Frankl.Literature.long_analytical_table_g_first_trial_averaged_defect_lines

#print axioms Frankl.Literature.long_analytic_table_a_first_trial_defect_line_transfer
#check Frankl.Literature.long_analytic_table_a_first_trial_defect_line_transfer

#print axioms Frankl.Literature.long_analytical_table_b_first_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_first_trial_compressed_score

#print axioms Frankl.Literature.long_analytic_table_a_first_trial_mixed_cut_row
#check Frankl.Literature.long_analytic_table_a_first_trial_mixed_cut_row

#print axioms Frankl.Literature.long_analytical_table_g_first_trial_mixed_row_evaluation
#check Frankl.Literature.long_analytical_table_g_first_trial_mixed_row_evaluation

#print axioms Frankl.Literature.long_analytical_table_b_tail_of_remaining_ordered_trials
#check Frankl.Literature.long_analytical_table_b_tail_of_remaining_ordered_trials

#print axioms Frankl.Literature.long_analytical_table_g_first_trial_score_bound
#check Frankl.Literature.long_analytical_table_g_first_trial_score_bound

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_first_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_first_trial_score_bound

#print axioms Frankl.Literature.long_simultaneous_dyadic_defect_of_signed_profile_residuals
#check Frankl.Literature.long_simultaneous_dyadic_defect_of_signed_profile_residuals

#print axioms Frankl.Literature.long_analytical_mixed_aligned_score_of_grouped_endpoints
#check Frankl.Literature.long_analytical_mixed_aligned_score_of_grouped_endpoints

#print axioms Frankl.Literature.long_averaged_defect_of_signed_profile_assignments
#check Frankl.Literature.long_averaged_defect_of_signed_profile_assignments

#print axioms Frankl.Literature.long_analytic_table_a_four_region_threshold_coverage
#check Frankl.Literature.long_analytic_table_a_four_region_threshold_coverage

#print axioms Frankl.Literature.long_first_two_g_trials_scalar_profile_bounds
#check Frankl.Literature.long_first_two_g_trials_scalar_profile_bounds

#print axioms Frankl.Literature.long_analytic_table_a_tail_of_remaining_ordered_trials
#check Frankl.Literature.long_analytic_table_a_tail_of_remaining_ordered_trials

#print axioms Frankl.Literature.long_analytical_table_g_second_trial_score_of_defect_lines
#check Frankl.Literature.long_analytical_table_g_second_trial_score_of_defect_lines

#print axioms Frankl.Literature.long_averaged_defect_of_signed_profile_lookup
#check Frankl.Literature.long_averaged_defect_of_signed_profile_lookup

#print axioms Frankl.Literature.long_g_scalar_profile_bounds_7_through_12
#check Frankl.Literature.long_g_scalar_profile_bounds_7_through_12

#print axioms Frankl.Literature.long_g_scalar_profile_bounds_13_through_20
#check Frankl.Literature.long_g_scalar_profile_bounds_13_through_20
