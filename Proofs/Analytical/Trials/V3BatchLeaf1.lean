import V3BatchCore
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem long_analytical_table_g_second_trial_score_bound (d : ℕ) (S : ℝ) (Y U : ℕ → ℝ) (hMono : ∀ i : ℕ, i + 1 < 31 → Y i ≤ Y (i + 1)) :
      (fun (P K : ℕ → ℕ) (l r : ℕ → ℤ) =>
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
        (fun i => (([0, 0, 0, 0, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150,
          9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150, 9150] : List ℤ)[i]?).getD 0)
        (fun i => (([2994, 2994, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500, 17500,
          17500, 17500, 17500] : List ℤ)[i]?).getD 0) := by
    let P (i : ℕ) : ℕ := (([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 26, 28, 30, 32, 40, 48, 56, 64,
        96, 128, 256, 512] : List ℕ)[i]?).getD 0
    let K (i : ℕ) : ℕ := (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 25, 27, 29, 30] : List ℕ)[i]?).getD 0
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
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 17920000), (-65492, 1005957120000, 3065856, 17920000), (100000, -1536000000000, 0,
        17920000), (262625, 0, 0, 3065856), (-164103, 2520619468800, 9369600, 17920000), (67464,
        -1036247040000, 9369600, 17920000), (47619, -731427840000, 9369600, 17920000)]
    let assignment (q : ℕ) : ℕ := (([3, 3, 0, 0, 4, 4, 4, 5, 0, 2, 2, 2, 2, 0, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] : List ℕ)[q]?).getD 0
    let D (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (descriptors[assignment q]?).getD (0, 0, 0, 17920000)
    have hSingleton : ∀ q < 31, q < 15 → P (q + 1) = P q + 1 := by
      have hSteps : (List.range 15).map (fun q => P (q + 1)) = (List.range 15).map (fun q => P q + 1) := by rfl
      intro q _ hq
      simpa [List.getElem?_map, List.getElem?_range, hq] using
        congrArg (fun xs : List ℕ => (xs[q]?).getD 0) hSteps
    have hAssign : (List.range 31).map (fun q => assignment q - 6) = List.replicate 31 0 := by rfl
    have hLookup : (List.range descriptors.length).map (fun i => (descriptors[i]?).getD (0, 0, 0, 17920000)) = descriptors := by rfl
    have hDesc (q : ℕ) (hq : q < 31) : D q ∈ descriptors := by
      have hm : assignment q - 6 ∈ (List.range 31).map (fun q => assignment q - 6) :=
        List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩
      rw [hAssign] at hm
      have hz := (List.mem_replicate.mp hm).2
      have hLength : descriptors.length = 7 := by rfl
      have hi : assignment q < descriptors.length := by omega
      have hMem : D q ∈ (List.range descriptors.length).map (fun i => (descriptors[i]?).getD (0, 0, 0, 17920000)) :=
        List.mem_map.mpr ⟨assignment q, List.mem_range.mpr hi, rfl⟩
      exact hLookup ▸ hMem
    have hCoefficients : (List.range 31).map (fun q => ((D q).1, (D q).2.1)) = (List.range 31).map (fun q => (m q, b q)) := by rfl
    let input (q : ℕ) : ℤ × ℤ × ℤ × ℤ :=
      ((D q).2.2.1, (D q).2.2.2, l (if q < 15 then q else q - 1),
        if q < 15 then r q else if q + 1 = 31 then 17500 else r (q + 1))
    let residual (a : ℤ × ℤ × ℤ × ℤ) : ℤ :=
      max 0 (a.1 - 1024 * a.2.2.1) + max 0 (1024 * a.2.2.2 - a.2.1)
    let inputs : List (ℤ × ℤ × ℤ × ℤ) := [(0, 3065856, 0, 2994), (0, 3065856, 0, 2994), (0, 17920000, 0, 17500), (0, 17920000, 0, 17500),
        (9369600, 17920000, 9150, 17500), (9369600, 17920000, 9150, 17500), (9369600, 17920000, 9150,
        17500), (9369600, 17920000, 9150, 17500), (0, 17920000, 9150, 17500), (0, 17920000, 9150,
        17500), (0, 17920000, 9150, 17500), (0, 17920000, 9150, 17500), (0, 17920000, 9150, 17500), (0,
        17920000, 9150, 17500), (9369600, 17920000, 9150, 17500), (0, 17920000, 9150, 17500), (0,
        17920000, 9150, 17500), (0, 17920000, 9150, 17500), (0, 17920000, 9150, 17500), (0, 17920000,
        9150, 17500), (0, 17920000, 9150, 17500), (0, 17920000, 9150, 17500), (0, 17920000, 9150,
        17500), (0, 17920000, 9150, 17500), (0, 17920000, 9150, 17500), (0, 17920000, 9150, 17500), (0,
        17920000, 9150, 17500), (0, 17920000, 9150, 17500), (0, 17920000, 9150, 17500), (0, 17920000,
        9150, 17500), (0, 17920000, 9150, 17500)]
    have hInputs : (List.range 31).map input = inputs := by rfl
    have hResidual : (List.range 31).map (fun q => residual (input q)) = List.replicate 31 0 := by
      change (List.range 31).map (residual ∘ input) = _
      rw [← List.map_map, hInputs]
      rfl
    have hU : ∀ q < 31, (m q : ℝ) / 100000 * Y q + (b q : ℝ) / 6144000000000 ≤ U q :=
      long_averaged_defect_of_signed_profile_assignments d 31 15 (by norm_num) P hSingleton
        (7 / 24) 17500 (by norm_num) (by norm_num) Y U hLift l r m b D hBox
        (fun q hq => long_first_two_g_trials_scalar_profile_bounds (D q) (hDesc q hq) d)
        hCoefficients hResidual
    exact long_analytical_table_g_second_trial_score_of_defect_lines S Y U hMono hBox hU hCut
theorem long_analytical_table_b_third_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hY5 : Y 5 ≤ 49 / 1000) (hY7 : Y 7 ≤ 66 / 1000) (hY9 : 675 / 10000 ≤ Y 9) :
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
    let pairs : List (ℕ × ℕ) := [(0, 45353468160), (1, 14570075520), (3, 18317819520), (7, 9476026560), (9, 58071581568),
      (16, 16933460544), (17, 424263840)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 7, 9, 16, 17] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 45353468160), (1, 2, 14570075520), (3, 4, 18317819520), (7, 8, 9476026560), (9, 10, 58071581568),
      (17, 20, 16933460544), (19, 24, 424263840)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153140468480
    let kappa : ℤ := 868314772765440000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-5156803491840, 2215574000640, -45353468160), (11155915330560, -2448695208960, -74493619200),
      (-19201226204160, 7696689960960, -74493619200), (143707877913600, -46076725094400, -147764897280)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(42590746598400, -17014527129600, -147764897280), (142653158968320, -51466373038080, -147764897280),
      (-68099252981760, 3026885621760, -147764897280), (955080523837440, -297273268131840, -223573109760)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(571154801817600, -192329667129600, -223573109760), (391681683993600, -456539276793600, -804288925440),
      (-291054688404480, -378387474296832, -804288925440), (893870154777600, -788944845072384, -804288925440)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(-66472616770560, -707155129384704, -804288925440), (176636917416960, -937650412258560, -804288925440),
      (-1102825310146560, -931169686487040, -804288925440),
      (1906579265310720, -929442430844928, -804288925440)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1137832375680000, -994404944332800, -804288925440),
      (1097392718822400, -542021339059200, -1142958136320),
      (-205274155806720, -544615552825344, -1142958136320),
      (2214029699481600, -895985339977728, -1153140468480)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(364392388039680, -926402991241728, -1153140468480),
      (927124936657920, -1171113195732480, -1153140468480),
      (-1549820789637120, -1312050072453120, -1153140468480),
      (1845024749568000, -558162468864000, -1153140468480)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(1383768562176000, -24437597184000, -1153140468480), (2601484896890880, 0, -1153140468480),
      (1402218809671680, 0, -1153140468480), (2435432669429760, 0, -1153140468480)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(3542447519170560, 0, -1153140468480), (3837651479101440, 0, -1153140468480),
      (9446526717788160, 0, -1153140468480)]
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
    let l (q : ℕ) : ℤ := if 9 ≤ q then 4050 else 0
    let r (q : ℕ) : ℤ := if q ≤ 5 then 2940 else if q ≤ 7 then 3960 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · by_cases hq9 : 9 ≤ q
        · have hb := hY9.trans (hOrder 9 q hq9 hq)
          simp only [l, ite_eq_left hq9]
          linarith only [hb]
        · simpa [l, hq9] using (hBounds q hq).1
      · by_cases hq5 : q ≤ 5
        · have hb := (hOrder q 5 hq5 (by omega)).trans hY5
          simp only [r, ite_eq_left hq5]
          linarith only [hb]
        · by_cases hq7 : q ≤ 7
          · have hb := (hOrder q 7 hq7 (by omega)).trans hY7
            simp only [r, ite_eq_right hq5, ite_eq_left hq7]
            linarith only [hb]
          · simp only [r, ite_eq_right hq5, ite_eq_right hq7]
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
    let profile5 : Profile := (-79500, 1220582400000, [4147200, 4800000, 15360000, 20480000], [4, 0, 0], [2, 2, 0])
    have hPiece5at0 : profilePiece profile5 0 = 0 := by
      norm_num [profilePiece, profile5, pieceResidual, abs, max_def, min_def]
    have hPiece5at1 : profilePiece profile5 1 = 0 := by
      norm_num [profilePiece, profile5, pieceResidual, abs, max_def, min_def]
    have hPiece5at2 : profilePiece profile5 2 = 0 := by
      norm_num [profilePiece, profile5, pieceResidual, abs, max_def, min_def]
    have hProf5 : profileError profile5 = 0 := by
      change profilePiece profile5 0 + (profilePiece profile5 1 + (profilePiece profile5 2 + (0))) = 0
      simp only [hPiece5at0, hPiece5at1, hPiece5at2, add_zero]
    let profiles : List Profile := [profile0, profile2, profile4, profile5]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (263800, -73728000, 0, 3010560), (200000, 0, 0, 4147200),
      (-79500, 1220582400000, 4147200, 20480000)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf2, hProf4, hProf5]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([1, 1, 1, 1, 1, 1, 2, 2, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -5156803491840, 2215574000640, -45353468160, 263800, -73728000, 11531520),
      (1, 11155915330560, -2448695208960, -74493619200, 263800, -73728000, 3843840),
      (2, -19201226204160, 7696689960960, -74493619200, 263800, -73728000, 1921920),
      (3, 143707877913600, -46076725094400, -147764897280, 263800, -73728000, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 42590746598400, -17014527129600, -147764897280, 263800, -73728000, 768768),
      (5, 142653158968320, -51466373038080, -147764897280, 263800, -73728000, 549120),
      (6, -68099252981760, 3026885621760, -147764897280, 200000, 0, 411840),
      (7, 955080523837440, -297273268131840, -223573109760, 200000, 0, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 571154801817600, -192329667129600, -223573109760, 0, 0, 256256),
      (9, 391681683993600, -456539276793600, -804288925440, -79500, 1220582400000, 209664),
      (10, -291054688404480, -378387474296832, -804288925440, -79500, 1220582400000, 174720),
      (11, 893870154777600, -788944845072384, -804288925440, -79500, 1220582400000, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, -66472616770560, -707155129384704, -804288925440, -79500, 1220582400000, 126720),
      (13, 176636917416960, -937650412258560, -804288925440, -79500, 1220582400000, 109824),
      (14, -1102825310146560, -931169686487040, -804288925440, -79500, 1220582400000, 96096),
      (15, 1906579265310720, -929442430844928, -804288925440, -79500, 1220582400000, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1137832375680000, -994404944332800, -804288925440, -79500, 1220582400000, 128128),
      (17, 1097392718822400, -542021339059200, -1142958136320, -79500, 1220582400000, 104832),
      (18, -205274155806720, -544615552825344, -1142958136320, -79500, 1220582400000, 87360),
      (19, 2214029699481600, -895985339977728, -1153140468480, -79500, 1220582400000, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 364392388039680, -926402991241728, -1153140468480, -79500, 1220582400000, 63360),
      (21, 927124936657920, -1171113195732480, -1153140468480, -79500, 1220582400000, 54912),
      (22, -1549820789637120, -1312050072453120, -1153140468480, -79500, 1220582400000, 48048),
      (23, 1845024749568000, -558162468864000, -1153140468480, 0, 0, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 1383768562176000, -24437597184000, -1153140468480, 0, 0, 96096),
      (25, 2601484896890880, 0, -1153140468480, 0, 0, 68640),
      (26, 1402218809671680, 0, -1153140468480, 0, 0, 51480),
      (27, 2435432669429760, 0, -1153140468480, 0, 0, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 3542447519170560, 0, -1153140468480, 0, 0, 60060),
      (29, 3837651479101440, 0, -1153140468480, 0, 0, 90090),
      (30, 9446526717788160, 0, -1153140468480, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -1738213903168528907029708800000 := by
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
    let coeff0at0 : List ℤ := [-7094551212623598908682346168320000000, 1486052607089156328581706547200000000,
      -1485680819000596327276373606400000000, 1384309920082915660256136658944000000]
    let coeff0at4 : List ℤ := [-579304249985950389469345480704000000, -104702503576439669193556623360000000,
      -700197815766859601223352320000000000, 1000973097691262773635317760000000000]
    let coeff0at8 : List ℤ := [452635205225208996591304704000000000, -504300912809294803637958082560000000,
      -896558336656230170277760204800000000, -310830493245428331615721881600000000]
    let coeff0at12 : List ℤ := [-671645709875565633691503820800000000, -577665526952318234509505986560000000,
      -854897117415146348731422474240000000, 307098030803979450122344857600000000]
    let coeff0at16 : List ℤ := [-306838473410902824211049349120000000, 249013452720842213119135580160000000,
      -162148931568583797030204211200000000, 258530198233780558412277350400000000]
    let coeff0at20 : List ℤ := [-72307290119633813321338060800000000, -28976165653772776337320181760000000,
      -243504503279560278545572823040000000, 559594914545626964715110400000000000]
    let coeff0at24 : List ℤ := [455605710608709932946554880000000000, 453010033544840876214190080000000000,
      137348786766254946511749120000000000, 1298789404684410809997066240000000000]
    let coeff0at28 : List ℤ := [472287056248876658180751360000000000, 1151199699606636854315581440000000000,
      -4412672423944504392714396106752000000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 3, 7, 8, 10, 11, 12, 13, 14, 15, 17, 23, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = 7213998850859261413683172579737600000000 := by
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
    let prefixValues0 : List ℤ := [0, -7094551212623598908682346168320000000, -5608498605534442580100639621120000000,
      -7094179424535038907377013227520000000, -5709869504452123247120876568576000000,
      -6289173754438073636590222049280000000, -6393876258014513305783778672640000000,
      -7094074073781372907007130992640000000, -6093100976090110133371813232640000000,
      -5640465770864901136780508528640000000, -6144766683674195940418466611200000000,
      -7041325020330426110696226816000000000, -7352155513575854442311948697600000000,
      -8023801223451420076003452518400000000, -8601466750403738310512958504960000000,
      -9456363867818884659244380979200000000, -9149265837014905209122036121600000000,
      -9456104310425808033333085470720000000, -9207090857704965820213949890560000000,
      -9369239789273549617244154101760000000, -9110709591039769058831876751360000000,
      -9183016881159402872153214812160000000, -9211993046813175648490534993920000000,
      -9455497550092735927036107816960000000, -8895902635547108962320997416960000000,
      -8440296924938399029374442536960000000, -7987286891393558153160252456960000000,
      -7849938104627303206648503336960000000, -6551148699942892396651437096960000000,
      -6078861643694015738470685736960000000, -4927661944087378884155104296960000000,
      -9340334368031883276869500403712000000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 13).map (groupError prefix0 G0) = List.replicate 13 0 := by rfl
    have hSupport0 : (List.range 13).map (groupSupport prefix0 G0) =
        [0, 1093056980366403837678845952000000000, 309731215778041087453770547200000000,
        3963853466857400583595858329600000000000, -209246115715547518538946183168000000000,
        -3631061263457732189624928829440000000000, -1258863497643984743043673620480000000000,
        -2720165124996040816450590474240000000000, -2339545384156888849763499245568000000000,
        -3462333325531342712362261020672000000000, 5191147861532518225910169600000000000,
        12135206661442125939553075200000000000, 2303263641217053003332148264960000000000] := by rfl
    have hZeroFast0 : sumPrefix 13 (groupError prefix0 G0) +
        max 0 (7213998850859261413683172579737600000000 + sumPrefix 13 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 13).map (groupError prefix0 G0)).sum +
        max 0 (7213998850859261413683172579737600000000 + ((List.range 13).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 13 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (7213998850859261413683172579737600000000 + sumPrefix 13 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [3464560248013529073021804871680000000, 189371043000478375311782707200000000,
      -466754908952161773437740646400000000, -811641449053770837519086125056000000]
    let coeff1at4 : List ℤ := [-939699019737784651433801416704000000, -660896232873557543083164303360000000,
      -681797678545353043114721280000000000, -92207639023362837766471680000000000]
    let coeff1at8 : List ℤ := [-14629913698092082790400000000000, -1223574117428578671326197186560000000,
      -1310548473765025702306696396800000000, -928844832261806362614929817600000000]
    let coeff1at12 : List ℤ := [-1078625670451787642002263244800000000, -982990595563777627767397416960000000,
      -1163079246689514568793551011840000000, -547375504329253329173898854400000000]
    let coeff1at16 : List ℤ := [-891924020574887220360637317120000000, 35526111469915543213084508160000000,
      -311113605812053012473131827200000000, 83064260686556767812216422400000000]
    let coeff1at20 : List ℤ := [-205597510746791097131650252800000000, -155537603212539088895276482560000000,
      -352064304707551501445486346240000000, 143950670084534596314071040000000000]
    let coeff1at24 : List ℤ := [447517785449841217681489920000000000, 453010033544840876214190080000000000,
      137348786766254946511749120000000000, 1298789404684410809997066240000000000]
    let coeff1at28 : List ℤ := [472287056248876658180751360000000000, 1151199699606636854315581440000000000,
      -4412672423944504392714396106752000000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 37689974160014898851099786713497600000000 := by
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
    let prefixValues1 : List ℤ := [0, 3464560248013529073021804871680000000, 3653931291014007448333587578880000000,
      3187176382061845674895846932480000000, 2375534933008074837376760807424000000,
      1435835913270290185942959390720000000, 774939680396732642859795087360000000,
      93142001851379599745073807360000000, 934362828016761978602127360000000,
      919732914318669895811727360000000, -1222654384514260001430385459200000000,
      -2533202858279285703737081856000000000, -3462047690541092066352011673600000000,
      -4540673360992879708354274918400000000, -5523663956556657336121672335360000000,
      -6686743203246171904915223347200000000, -7234118707575425234089122201600000000,
      -8126042728150312454449759518720000000, -8090516616680396911236675010560000000,
      -8401630222492449923709806837760000000, -8318565961805893155897590415360000000,
      -8524163472552684253029240668160000000, -8679701075765223341924517150720000000,
      -9031765380472774843370003496960000000, -8887814710388240247055932456960000000,
      -8440296924938399029374442536960000000, -7987286891393558153160252456960000000,
      -7849938104627303206648503336960000000, -6551148699942892396651437096960000000,
      -6078861643694015738470685736960000000, -4927661944087378884155104296960000000,
      -9340334368031883276869500403712000000]
    let prefix1 (i : ℕ) : ℤ := (prefixValues1[min i 31]?).getD 0
    have hScan1 : row1.scanl (· + ·) 0 = prefixValues1 := by
      norm_num [row1, coeff1at0, coeff1at4, coeff1at8, coeff1at12, coeff1at16, coeff1at20, coeff1at24, coeff1at28, prefixValues1,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq1 : (fun i => sumPrefix i D1) = prefix1 := by
      have hLength : row1.length = 31 := by rfl
      funext i
      simpa only [D1, hScan1, hLength, prefix1] using hPrefix row1 i
    have hGroupErrors1 : (List.range 14).map (groupError prefix1 G1) = List.replicate 14 0 := by rfl
    have hSupport1 : (List.range 14).map (groupSupport prefix1 G1) =
        [2704014768096889493686478438400000000, -4955475175585743618871098605568000000000,
        -5307721318748354094342120407040000000000, -3761821570660315768590465761280000000000,
        -4368433965329739950109166141440000000000, -3981111912033299392457959538688000000000,
        -4710470949092534003613881597952000000000, -2216870792533475983154290360320000000000,
        -3612292283328293242460581134336000000000, -1116129352085656750503191642112000000000,
        -496259662743949033743707013120000000000, -629927293010783310025869754368000000000,
        -1425860434065583580854219702272000000000, -1249704399614389155672962472345600000000] := by rfl
    have hZeroFast1 : sumPrefix 14 (groupError prefix1 G1) +
        max 0 (37689974160014898851099786713497600000000 + sumPrefix 14 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 14).map (groupError prefix1 G1)).sum +
        max 0 (37689974160014898851099786713497600000000 + ((List.range 14).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 14 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (37689974160014898851099786713497600000000 + sumPrefix 14 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 13 14 G0 G1 row0 row1
      7213998850859261413683172579737600000000 37689974160014898851099786713497600000000 (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
theorem long_analytic_table_a_region_zero_second_trial_score_bound (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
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
          (fun q => (((0 : ℤ) :: List.replicate 19 1470)[q]?).getD 0)
          (fun q => ((([420, 3750, 3750, 3750] : List ℤ) ++ List.replicate 16 16875)[q]?).getD 0) := by
      let P (q : ℕ) := (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[q]?).getD 0
      let p (q : ℕ) := (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[q]?).getD 0
      let k (q : ℕ) := (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[q]?).getD 0
      let J (q : ℕ) := (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[q]?).getD 0
      let g (q : ℕ) := (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[q]?).getD 0
      let D (q : ℕ) : ℕ := 2 ^ k q
      let l (q : ℕ) : ℤ := (((0 : ℤ) :: List.replicate 19 1470)[q]?).getD 0
      let r (q : ℕ) : ℤ := ((([420,3750,3750,3750] : List ℤ) ++ List.replicate 16 16875)[q]?).getD 0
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
      let profile1 : Profile := (68518,444445224960,[1505280,1920000,3840000],[5,0],[1,3])
      let profile2 : Profile := (100000,384000000000,[1505280,3840000],[0],[4])
      let profile3 : Profile := (-39523,607073280000,[1505280,1920000,7680000,15360000,17280000],[5,0,0,0],[1,3,1,0])
      let profile4 : Profile := (63320,-972595200000,[1505280,15360000,17280000],[0,2],[0,1])
      let profile5 : Profile := (100000,-1536000000000,[1505280,15360000,17280000],[0,2],[0,1])
      let profile6 : Profile := (0,0,[1505280,17280000],[0],[0])
      let profiles : List Profile := [profile0, profile1, profile2, profile3, profile4, profile5, profile6]
      let ds : List (ℤ × ℤ × ℤ × ℤ) := [(539508,0,0,430080),(68518,444445224960,1505280,3840000),(100000,384000000000,1505280,3840000),(-39523,607073280000,1505280,17280000),(63320,-972595200000,1505280,17280000),(100000,-1536000000000,1505280,17280000),(0,0,1505280,17280000)]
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
        change piece profile3 0 + (piece profile3 1 + (piece profile3 2 + (piece profile3 3 + (0)))) = 0
        norm_num [piece, profile3, residual, xAt, nAt, abs, max_def, min_def]
      have hTest4 : error profile4 = 0 := by
        change piece profile4 0 + (piece profile4 1 + (0)) = 0
        norm_num [piece, profile4, residual, xAt, nAt, abs, max_def, min_def]
      have hTest5 : error profile5 = 0 := by
        change piece profile5 0 + (piece profile5 1 + (0)) = 0
        norm_num [piece, profile5, residual, xAt, nAt, abs, max_def, min_def]
      have hTest6 : error profile6 = 0 := by
        change piece profile6 0 + (0) = 0
        norm_num [piece, profile6, residual, xAt, nAt, abs, max_def, min_def]
      have hErrors : profiles.map error = List.replicate profiles.length 0 := by
        simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6] <;> rfl
      have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
      have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals
        profiles ds hErrors hDescriptors
      let idx (q : ℕ) : ℕ := (([0,1,1,2,3,3,3,4,5,3,5,6,5,5,5,5,5,5,5,5] : List ℕ)[q]?).getD 0
      let m (q : ℕ) : ℤ := (([539508,68518,68518,100000,-39523,-39523,-39523,63320,100000,-39523,100000,0,100000,100000,100000,100000,100000,100000,100000,100000] : List ℤ)[q]?).getD 0
      let b (q : ℕ) : ℤ := (([0,444445224960,444445224960,384000000000,607073280000,607073280000,607073280000,-972595200000,-1536000000000,607073280000,-1536000000000,0,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000] : List ℤ)[q]?).getD 0
      let chosen (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (ds[idx q]?).getD (0, 0, 1505280, 17280000)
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
          ds idx 1505280 17280000 hBox hScalar hCheck
      let pairs : List (ℕ × ℕ) := [(0,1580025807360),(1,3485332730880),(4,125550577152),(6,336155339520)]
      let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1580025807360),(1,2,3485332730880),(4,5,125550577152),(6,7,336155339520)]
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
        have he : entry = (0,1580025807360) ∨ entry = (1,3485332730880) ∨ entry = (4,125550577152) ∨ entry = (6,336155339520) := by
          simpa [pairs] using hEntry
        rcases he with rfl | rfl | rfl | rfl
        · exact hSelected 0 1 (by norm_num) (by norm_num) rfl
        · exact hSelected 1 3 (by norm_num) (by norm_num) rfl
        · exact hSelected 4 9 (by norm_num) (by norm_num) rfl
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
      let results0 : List (ℤ × ℤ × ℤ) := [(4102753374720,19903011448320,-1580025807360),(38121060257280,-75668335142400,-8550691269120),(-338893014620160,-199214572677120,-8550691269120),(1280223354009600,-119233610496000,-8550691269120)]
      have hResults0 : blocks0.map rowTriple = results0 := by
        norm_num [blocks0, results0, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks1 : List Block := [(4,5,5,6,5,7),(5,6,6,7,7,9),(6,7,7,8,9,12),(7,8,8,9,12,13)]
      let results1 : List (ℤ × ℤ × ℤ) := [(77609781849600,-73751104627200,-9178444154880),(938923964858880,-189857782033920,-9178444154880),(-2121801801799680,-477452419411968,-11531531531520),(8025945945937920,-1403327938940928,-11531531531520)]
      have hResults1 : blocks1.map rowTriple = results1 := by
        norm_num [blocks1, results1, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks2 : List Block := [(8,9,9,10,13,15),(9,5,10,12,15,20),(10,6,12,14,20,25),(11,7,14,16,25,32)]
      let results2 : List (ℤ × ℤ × ℤ) := [(3805405405401600,-1429021014220800,-11531531531520),(1383783783782400,-779880387686400,-11531531531520),(3597837837834240,-1317728930918400,-11531531531520),(-369009009008640,0,-11531531531520)]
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
      let G0 (j : ℕ) : ℕ := (([0,1,2,3,4,7,12,20] : List ℕ)[j]?).getD 0
      let row0 : List ℤ := [-35570396266047911526222533964595200000,-119414867168397941754101853113548800000,-129455275723149715758903506396774400000,25985221649685291233062158336000000000,5604855369621467459753830137200640000,11326148204197645323743461480857600000,-14487529680138089664059284861747200000,13811885614725740459638394978304000000,-5257370725640151791749300224000000000,3518948511479662809219222239969280000,-5415091273719423774071193600000000000,-578317042602180601876316160000000000,15218305880327752504930467840000000000,4617968680927042139427176448000000000,3778338011667579932258598912000000000,4722922514584474915323248640000000000,24795343201568493305447055360000000000,17710959429691780932462182400000000000,11512123629299657606100418560000000000,-82355588532743601647140208640000000000]
      have hFixed0 : Cfix 24 = 118483748261810970854447700775010304000000 := by rfl
      have hRow0 : (List.range 20).map (dRow 7392) = row0 := by
        change [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4]
          ++ [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9]
          ++ [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14]
          ++ [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = row0
        have hChunk0 : [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4] = [-35570396266047911526222533964595200000,-119414867168397941754101853113548800000,-129455275723149715758903506396774400000,25985221649685291233062158336000000000,5604855369621467459753830137200640000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9] = [11326148204197645323743461480857600000,-14487529680138089664059284861747200000,13811885614725740459638394978304000000,-5257370725640151791749300224000000000,3518948511479662809219222239969280000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14] = [-5415091273719423774071193600000000000,-578317042602180601876316160000000000,15218305880327752504930467840000000000,4617968680927042139427176448000000000,3778338011667579932258598912000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = [4722922514584474915323248640000000000,24795343201568493305447055360000000000,17710959429691780932462182400000000000,11512123629299657606100418560000000000,-82355588532743601647140208640000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero0 : ((List.range 7).map (discrepancy row0 G0)).sum +
          max 0 (118483748261810970854447700775010304000000 + ((List.range 7).map (support row0 G0)).sum) = 0 := by
        have hDiscrepancy : (List.range 7).map (discrepancy row0 G0) =
            List.replicate 7 0 := by rfl
        have hSupport : (List.range 7).map (support row0 G0) =
            [0,-175539854737544974378529724076916736000000,-190299255313030082165588154403258368000000,97444581186319842123983093760000000000000,41233621955867265140516364012748800000000,102600929546611544832088622078361600000000,6291258578657248650854400000000000000] := by rfl
        rw [hDiscrepancy, hSupport] <;> rfl
      let G1 (j : ℕ) : ℕ := (([0,1,2,3,12,20] : List ℕ)[j]?).getD 0
      let row1 : List ℤ := [202406876213360710642355404800000,-134440890232448297540164086713548800000,-139345154884981629269748004316774400000,23854282360276920115056869376000000000,5019043194929368433294010105200640000,10556730464088534397240672360857600000,-15575924378317870108745670013747200000,11876682510460288547373453410304000000,-6518576555487256556492292096000000000,1970282128041548281005099743969280000,-6750148500821246643221299200000000000,-578317042602180601876316160000000000,15218305880327752504930467840000000000,4617968680927042139427176448000000000,3778338011667579932258598912000000000,4722922514584474915323248640000000000,24795343201568493305447055360000000000,17710959429691780932462182400000000000,11512123629299657606100418560000000000,-82355588532743601647140208640000000000]
      have hFixed1 : Cfix 27 = 306938726914644115422411348775010304000000 := by rfl
      have hRow1 : (List.range 20).map (dRow 8736) = row1 := by
        change [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4]
          ++ [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9]
          ++ [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14]
          ++ [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = row1
        have hChunk0 : [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4] = [202406876213360710642355404800000,-134440890232448297540164086713548800000,-139345154884981629269748004316774400000,23854282360276920115056869376000000000,5019043194929368433294010105200640000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9] = [10556730464088534397240672360857600000,-15575924378317870108745670013747200000,11876682510460288547373453410304000000,-6518576555487256556492292096000000000,1970282128041548281005099743969280000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14] = [-6750148500821246643221299200000000000,-578317042602180601876316160000000000,15218305880327752504930467840000000000,4617968680927042139427176448000000000,3778338011667579932258598912000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = [4722922514584474915323248640000000000,24795343201568493305447055360000000000,17710959429691780932462182400000000000,11512123629299657606100418560000000000,-82355588532743601647140208640000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero1 : ((List.range 5).map (discrepancy row1 G1)).sum +
          max 0 (306938726914644115422411348775010304000000 + ((List.range 5).map (support row1 G1)).sum) = 0 := by
        have hDiscrepancy : (List.range 5).map (discrepancy row1 G1) =
            List.replicate 5 0 := by rfl
        have hSupport : (List.range 5).map (support row1 G1) =
            [85010888009611498469789270016000000,-197628108641698997384041207468916736000000,-204837377680922995026529566345658368000000,89452703177130396988629478224691200000000,6291258578657248650854400000000000000] := by rfl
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
        7 5 G0 G1 row0 row1 118483748261810970854447700775010304000000 306938726914644115422411348775010304000000
        rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
      simpa only [Int.cast_ofNat] using hBound
theorem long_analytic_table_a_region_zero_fifth_trial_score_bound (h c : ℝ) (hh0 : 1 / 4 ≤ h) (hh1 : h ≤ 9 / 32)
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
          (fun q => (([0,0,0,0,0,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878] : List ℤ)[q]?).getD 0)
          (fun q => (([420,1470,2448,3750,4620,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0) := by
      let P (q : ℕ) := (([1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,24,32,64,128,256,512] : List ℕ)[q]?).getD 0
      let p (q : ℕ) := (([1,2,3,4,5,6,7,8,9,5,6,7,8,9,5,3,1,1,1,1] : List ℕ)[q]?).getD 0
      let k (q : ℕ) := (([0,0,0,0,0,0,0,0,0,1,1,1,1,1,2,3,5,6,7,8] : List ℕ)[q]?).getD 0
      let J (q : ℕ) := (([11531520,3843840,1921920,1153152,768768,549120,411840,320320,256256,384384,274560,205920,160160,128128,192192,240240,360360,180180,90090,45045] : List ℕ)[q]?).getD 0
      let g (q : ℕ) := (([0,1,2,4,5,7,9,12,13,15,20,25,32,35,40,52,80,192,448,1024,2304] : List ℕ)[q]?).getD 0
      let D (q : ℕ) : ℕ := 2 ^ k q
      let l (q : ℕ) : ℤ := (([0,0,0,0,0,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878,4878] : List ℤ)[q]?).getD 0
      let r (q : ℕ) : ℤ := (([420,1470,2448,3750,4620,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875,16875] : List ℤ)[q]?).getD 0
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
      let profile0 : Profile := (539509,-30720,[0,360000,430080],[0,7],[6,2])
      let profile1 : Profile := (363776,-737280,[0,1440000,1505280],[0,5],[4,1])
      let profile2 : Profile := (300000,0,[0,2506752],[0],[3])
      let profile3 : Profile := (200000,0,[0,3840000],[0],[2])
      let profile4 : Profile := (200001,-3840000,[0,3840000,4730880],[0,4],[2,1])
      let profile5 : Profile := (-96384,1480458240000,[4995072,15360000,17280000],[0,0],[2,0])
      let profile6 : Profile := (100000,-1536000000000,[4995072,15360000,17280000],[0,2],[0,1])
      let profiles : List Profile := [profile0, profile1, profile2, profile3, profile4, profile5, profile6]
      let ds : List (ℤ × ℤ × ℤ × ℤ) := [(539509,-30720,0,430080),(363776,-737280,0,1505280),(300000,0,0,2506752),(200000,0,0,3840000),(200001,-3840000,0,4730880),(-96384,1480458240000,4995072,17280000),(100000,-1536000000000,4995072,17280000)]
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
        change piece profile5 0 + (piece profile5 1 + (0)) = 0
        norm_num [piece, profile5, residual, xAt, nAt, abs, max_def, min_def]
      have hTest6 : error profile6 = 0 := by
        change piece profile6 0 + (piece profile6 1 + (0)) = 0
        norm_num [piece, profile6, residual, xAt, nAt, abs, max_def, min_def]
      have hErrors : profiles.map error = List.replicate profiles.length 0 := by
        simp only [profiles, List.map_cons, List.map_nil, hTest0, hTest1, hTest2, hTest3, hTest4, hTest5, hTest6] <;> rfl
      have hDescriptors : profiles.map (fun (m, b, X, k, _i) => (m, b, xAt X 0, xAt X (pieces k))) = ds := by rfl
      have hScalar := long_simultaneous_dyadic_defect_of_signed_profile_residuals
        profiles ds hErrors hDescriptors
      let idx (q : ℕ) : ℕ := (([0,1,2,3,4,5,5,5,5,5,5,5,6,6,6,6,6,6,6,6] : List ℕ)[q]?).getD 0
      let m (q : ℕ) : ℤ := (([539509,363776,300000,200000,200001,-96384,-96384,-96384,-96384,-96384,-96384,-96384,100000,100000,100000,100000,100000,100000,100000,100000] : List ℤ)[q]?).getD 0
      let b (q : ℕ) : ℤ := (([-30720,-737280,0,0,-3840000,1480458240000,1480458240000,1480458240000,1480458240000,1480458240000,1480458240000,1480458240000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000,-1536000000000] : List ℤ)[q]?).getD 0
      let chosen (q : ℕ) : ℤ × ℤ × ℤ × ℤ := (ds[idx q]?).getD (0, 0, 4995072, 17280000)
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
          ds idx 4995072 17280000 hBox hScalar hCheck
      let pairs : List (ℕ × ℕ) := [(0,1564931047680),(1,509381832960),(3,290233944000),(4,2135637504),(5,472871118720),(6,451307450880),(7,222477615360)]
      let cuts : List (ℕ × ℕ × ℤ) := [(0,1,1564931047680),(1,2,509381832960),(3,4,290233944000),(4,5,2135637504),(5,6,472871118720),(6,7,451307450880),(7,8,222477615360)]
      let W : ℤ := 11531508468480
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
        have he : entry = (0,1564931047680) ∨ entry = (1,509381832960) ∨ entry = (3,290233944000) ∨ entry = (4,2135637504) ∨ entry = (5,472871118720) ∨ entry = (6,451307450880) ∨ entry = (7,222477615360) := by
          simpa [pairs] using hEntry
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hSelected 0 1 (by norm_num) (by norm_num) rfl
        · exact hSelected 1 3 (by norm_num) (by norm_num) rfl
        · exact hSelected 3 7 (by norm_num) (by norm_num) rfl
        · exact hSelected 4 9 (by norm_num) (by norm_num) rfl
        · exact hSelected 5 10 (by norm_num) (by norm_num) rfl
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
      let results0 : List (ℤ × ℤ × ℤ) := [(4283844364800,19933154841600,-1564931047680),(252932244364800,-28083264168960,-2583694713600),(90730183864320,38982072729600,-2583694713600),(1856946034944000,-404349981235200,-3744630489600)]
      have hResults0 : blocks0.map rowTriple = results0 := by
        norm_num [blocks0, results0, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks1 : List Block := [(4,5,5,6,5,7),(5,6,6,7,7,9),(6,7,7,8,9,12),(7,8,8,9,12,13)]
      let results1 : List (ℤ × ℤ × ℤ) := [(1053770708390400,-188905151635200,-3755308677120),(1590566469972480,-813753962461440,-6592535389440),(-1523777728112640,-1248261356998656,-9751687545600),(8025929894062080,-3698947578433536,-11531508468480)]
      have hResults1 : blocks1.map rowTriple = results1 := by
        norm_num [blocks1, results1, rowTriple, mixRows, cuts, rowV, rowT, rowQ,
          pow_two, min_def, List.cons.injEq, Prod.mk.injEq]
      let blocks2 : List Block := [(8,9,9,10,13,15),(9,5,10,12,15,20),(10,6,12,14,20,25),(11,7,14,16,25,32)]
      let results2 : List (ℤ × ℤ × ℤ) := [(3805397794598400,-3681451153036800,-11531508468480),(1383781016217600,-2620179388569600,-11531508468480),(3597830642165760,-2712430296576000,-11531508468480),(-369008270991360,-1423856738304000,-11531508468480)]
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
      let G0 (j : ℕ) : ℕ := (([0,1,3,4,5,7,10,11,12,20] : List ℕ)[j]?).getD 0
      let row0 : List ℤ := [-31983048377209385901189197778124800000,15064497540197610401952643940352000000,-15064476774472664001879736320000000000,29434213601235903342333394944000000000,31967125747909445568618823680000,8510962472042094399740224890470400000,-15303915599751441902857227337728000000,11485946874456342674349212093644800000,-1350855610465060642453729742684160000,-10135187036631682396676180662026240000,2713252820753595136279637812838400000,811442122937358723226186599628800000,15218275443746428430749532160000000000,4617959444998916213468823552000000000,3778330454999113265565401088000000000,4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-82355602701496976647189954560000000000]
      have hFixed0 : Cfix 24 = -138551496788724398775501075800653824000000 := by rfl
      have hRow0 : (List.range 20).map (dRow 7392) = row0 := by
        change [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4]
          ++ [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9]
          ++ [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14]
          ++ [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = row0
        have hChunk0 : [dRow 7392 0, dRow 7392 1, dRow 7392 2, dRow 7392 3, dRow 7392 4] = [-31983048377209385901189197778124800000,15064497540197610401952643940352000000,-15064476774472664001879736320000000000,29434213601235903342333394944000000000,31967125747909445568618823680000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 7392 5, dRow 7392 6, dRow 7392 7, dRow 7392 8, dRow 7392 9] = [8510962472042094399740224890470400000,-15303915599751441902857227337728000000,11485946874456342674349212093644800000,-1350855610465060642453729742684160000,-10135187036631682396676180662026240000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 7392 10, dRow 7392 11, dRow 7392 12, dRow 7392 13, dRow 7392 14] = [2713252820753595136279637812838400000,811442122937358723226186599628800000,15218275443746428430749532160000000000,4617959444998916213468823552000000000,3778330454999113265565401088000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 7392 15, dRow 7392 16, dRow 7392 17, dRow 7392 18, dRow 7392 19] = [4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-82355602701496976647189954560000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero0 : ((List.range 9).map (discrepancy row0 G0)).sum +
          max 0 (-138551496788724398775501075800653824000000 + ((List.range 9).map (support row0 G0)).sum) = 0 := by
        have hDiscrepancy : (List.range 9).map (discrepancy row0 G0) =
            List.replicate 9 0 := by rfl
        have hSupport : (List.range 9).map (support row0 G0) =
            [0,30525615671208107174201917440000000,110378301004634637533750231040000000000000,147688120955341638527018965401600000,-33136025356966197120204737937722572800000,-467178939872979400246361377996800000,45786141350216917924718888091648000000000,13693085824567928454441898868736000000000,3272649949467784927641600000000000000] := by rfl
        rw [hDiscrepancy, hSupport] <;> rfl
      let G1 (j : ℕ) : ℕ := (([0,3,5,7,10,11,12,20] : List ℕ)[j]?).getD 0
      let row1 : List ℤ := [3641422472183466447614283821875200000,9487795286573429206214982500352000000,-13129236879154677409350942720000000000,22207683614420387061188001792000000000,-1500459967867505843569407893176320000,5213142766711009228155037050470400000,-18149436928501420724536347721728000000,6385061587655910399466258877644800000,-4599980438093348593209455054684160000,-15338271768244217836213390006026240000,-34846265095476561247146187161600000,-9480369137632241077400371200000,15218275443746428430749532160000000000,4617959444998916213468823552000000000,3778330454999113265565401088000000000,4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-82355602701496976647189954560000000000]
      have hFixed1 : Cfix 27 = 49903440354089092472004332199346176000000 := by rfl
      have hRow1 : (List.range 20).map (dRow 8736) = row1 := by
        change [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4]
          ++ [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9]
          ++ [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14]
          ++ [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = row1
        have hChunk0 : [dRow 8736 0, dRow 8736 1, dRow 8736 2, dRow 8736 3, dRow 8736 4] = [3641422472183466447614283821875200000,9487795286573429206214982500352000000,-13129236879154677409350942720000000000,22207683614420387061188001792000000000,-1500459967867505843569407893176320000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk1 : [dRow 8736 5, dRow 8736 6, dRow 8736 7, dRow 8736 8, dRow 8736 9] = [5213142766711009228155037050470400000,-18149436928501420724536347721728000000,6385061587655910399466258877644800000,-4599980438093348593209455054684160000,-15338271768244217836213390006026240000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk2 : [dRow 8736 10, dRow 8736 11, dRow 8736 12, dRow 8736 13, dRow 8736 14] = [-34846265095476561247146187161600000,-9480369137632241077400371200000,15218275443746428430749532160000000000,4617959444998916213468823552000000000,3778330454999113265565401088000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        have hChunk3 : [dRow 8736 15, dRow 8736 16, dRow 8736 17, dRow 8736 18, dRow 8736 19] = [4722913068748891581956751360000000000,24795293610931680805272944640000000000,17710924007808343432337817600000000000,11512100605075423231019581440000000000,-82355602701496976647189954560000000000] := by
          norm_num [dRow, pow_two, rowAt, results, results0, results1, results2, results3, results4,
            J, m, b, kappa, List.cons.injEq]
        rw [hChunk0, hChunk1, hChunk2, hChunk3] <;> rfl
      have hZero1 : ((List.range 7).map (discrepancy row1 G1)).sum +
          max 0 (49903440354089092472004332199346176000000 + ((List.range 7).map (support row1 G1)).sum) = 0 := by
        have hDiscrepancy : (List.range 7).map (discrepancy row1 G1) =
            List.replicate 7 0 := by rfl
        have hSupport : (List.range 7).map (support row1 G1) =
            [0,77652088674573304566069727120588800000000,-63103242921213627279348033454394572800000,-66112463837929118114128227400993996800000,-169980081135734665763579100974284800000,-46245240653370071975559010713600000,3272649949467784927641600000000000000] := by rfl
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
        9 7 G0 G1 row0 row1 (-138551496788724398775501075800653824000000) (49903440354089092472004332199346176000000)
        rfl rfl rfl rfl hWData hCuts hResults hRow0 hFixed0 hZero0 hRow1 hFixed1 hZero1
      simpa only [Int.cast_ofNat] using hBound
theorem long_analytical_table_b_ninth_trial_compressed_score (d : ℕ) (Y U : ℕ → ℝ) (S h : ℝ) (hLow : 1 / 4 ≤ h) (hHigh : h ≤ 1 / 3)
        (hBounds : ∀ q < 31, 0 ≤ Y q ∧ Y q ≤ h ∧ 0 ≤ U q)
        (hY : ∀ q : ℕ, q + 1 < 31 → Y q ≤ Y (q + 1))
        (hLower17 : 1302 / 60000 ≤ Y 17) (hLower23 : 2580 / 60000 ≤ Y 23) (hUpper3 : Y 3 ≤ 1026 / 60000) (hUpper5 : Y 5 ≤ 2940 / 60000) (hUpper7 : Y 7 ≤ 3960 / 60000) (hUpper9 : Y 9 ≤ 4050 / 60000) (hUpper13 : Y 13 ≤ 5874 / 60000) (hUpper16 : Y 16 ≤ 8676 / 60000) (hUpper27 : Y 27 ≤ 8934 / 60000) :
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
    let pairs : List (ℕ × ℕ) := [(0, 21679257600), (1, 17337640320), (3, 18309170880), (7, 16145569440), (15, 4555671120),
      (16, 9213684480), (17, 5646600960), (19, 4285761480), (21, 5655129480), (22, 20540520)]
    have hPositive : 0 < (pairs.map Prod.snd).sum := by norm_num [pairs]
    have hEach : ∀ entry ∈ pairs, K entry.1 < 31 ∧ S ≤ ((1 : ℝ) / 3 + 7) * h / 512 +
        ∑ q ∈ Finset.range 31, ((A (P (K entry.1)) (P q) - A (P (K entry.1)) (P (q + 1))) * Y q -
          (if K entry.1 ≤ q then (1 : ℝ) else 0) * H q * U q) := by
      intro entry hEntry
      have hIndex : entry.1 ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨entry, hEntry, rfl⟩
      change entry.1 ∈ [0, 1, 3, 7, 15, 16, 17, 19, 21, 22] at hIndex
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
    let cuts : List (ℕ × ℕ × ℤ) := [(0, 1, 21679257600), (1, 2, 17337640320), (3, 4, 18309170880), (7, 8, 16145569440),
      (15, 16, 4555671120), (17, 20, 9213684480), (19, 24, 5646600960), (23, 32, 4285761480),
      (27, 64, 5655129480), (29, 128, 20540520)]
    have hCutData : pairs.map (fun e => (K e.1, P (K e.1), (e.2 : ℤ))) = cuts := by rfl
    let mixRows (f : ℕ → ℕ → ℤ) : ℤ := (cuts.map (fun e => e.2.2 * f e.1 e.2.1)).sum
    let W : ℤ := 1153140468480
    let kappa : ℤ := 313884835520256000
    have hWData : (cuts.map (fun e => e.2.2 * (e.2.1 : ℤ))).sum = W := by norm_num [cuts, W]
    let rowTriple (row : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ :=
      (mixRows (rowV row), mixRows (rowT row), mixRows (rowQ row))
    let block0 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 1, 1, 2, 0, 1), (1, 2, 2, 3, 1, 2), (2, 3, 3, 4, 2, 4), (3, 4, 4, 5, 4, 5)]
    let result0 : List (ℤ × ℤ × ℤ) := [(-4872712965120, 2262922421760, -21679257600), (11808922245120, -2540324666880, -56354538240),
      (-17895212375040, 7664678461440, -56354538240), (145888718976000, -46800904550400, -129591221760)]
    let block4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(4, 5, 5, 6, 5, 7), (5, 6, 6, 7, 7, 9), (6, 7, 7, 8, 9, 12), (7, 8, 8, 9, 12, 13)]
    let result4 : List (ℤ × ℤ × ℤ) := [(45862008192000, -17192977401600, -129591221760), (147232925199360, -52150711092480, -129591221760),
      (-61992898007040, 3473017067520, -129591221760), (939881611468800, -313460016629760, -258755777280)]
    let block8 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(8, 9, 9, 10, 13, 15), (9, 10, 10, 11, 15, 17), (10, 11, 11, 12, 17, 20), (11, 12, 12, 13, 20, 22)]
    let result8 : List (ℤ × ℤ × ℤ) := [(552156161356800, -210492358876800, -258755777280), (751733561779200, -282884300899200, -258755777280),
      (141007564938240, -132750858240000, -258755777280), (1404489181455360, -508900322810880, -258755777280)]
    let block12 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(12, 13, 13, 14, 22, 25), (13, 14, 14, 15, 25, 28), (14, 15, 15, 16, 28, 32), (15, 8, 16, 18, 32, 35)]
    let result12 : List (ℤ × ℤ × ℤ) := [(529249581020160, -300480985284480, -258755777280), (864008684098560, -431122947615360, -258755777280),
      (-317257576796160, -174222263255040, -258755777280), (2314942307758080, -670465635840000, -331646515200)]
    let block16 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(16, 9, 18, 20, 35, 40), (17, 10, 20, 22, 40, 45), (18, 11, 22, 24, 45, 52), (19, 12, 24, 26, 52, 57)]
    let result16 : List (ℤ × ℤ × ℤ) := [(1648286178739200, -519383639174400, -331646515200),
      (1925082788428800, -843638565369600, -515920204800), (787953927720960, -665629500856320, -515920204800),
      (3153215545159680, -1589922803589120, -651438627840)]
    let block20 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(20, 13, 26, 28, 57, 64), (21, 14, 28, 30, 64, 71), (22, 15, 30, 32, 71, 80), (23, 4, 32, 40, 80, 100)]
    let result20 : List (ℤ × ℤ × ℤ) := [(1460109207997440, -1396975846506240, -651438627840),
      (2191413575070720, -1800401099777280, -651438627840),
      (-104919488593920, -1645964145745920, -651438627840),
      (2194999923916800, -1022744346624000, -788582995200)]
    let block24 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(24, 5, 40, 48, 100, 128), (25, 6, 48, 56, 128, 156), (26, 7, 56, 64, 156, 192),
      (27, 2, 64, 96, 192, 304)]
    let result24 : List (ℤ × ℤ × ℤ) := [(1908731323699200, -918607802112000, -788582995200),
      (3336432763023360, -953367493478400, -788582995200),
      (2382149297848320, -1104594891079680, -788582995200),
      (2438461492346880, -813411649290240, -1150511281920)]
    let block28 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(28, 3, 96, 128, 304, 448), (29, 1, 128, 256, 448, 1024), (30, 1, 256, 512, 1024, 2304)]
    let result28 : List (ℤ × ℤ × ℤ) := [(3548505165004800, -1764794153041920, -1150511281920),
      (3837651479101440, -9423004631040, -1153140468480), (9446526717788160, 0, -1153140468480)]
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
    let l (q : ℕ) : ℤ := if q ≤ 16 then 0 else if q ≤ 22 then 1302 else 2580
    let r (q : ℕ) : ℤ := if q ≤ 3 then 1026 else if q ≤ 5 then 2940 else if q ≤ 7 then 3960 else if q ≤ 9 then 4050 else if q ≤ 13 then 5874 else if q ≤ 16 then 8676 else if q ≤ 27 then 8934 else 20000
    have hOrder (i j : ℕ) (hij : i ≤ j) : j < 31 → Y i ≤ Y j := by
      induction j, hij using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ j hij ih =>
        intro hj
        exact (ih (by omega)).trans (hY j hj)
    have hBox (q : ℕ) (hq : q < 31) : (l q : ℝ) / 60000 ≤ Y q ∧ Y q ≤ (r q : ℝ) / 60000 := by
      constructor
      · by_cases hl0 : q ≤ 16
        · simpa [l, ite_eq_left hl0] using (hBounds q hq).1
        · by_cases hl1 : q ≤ 22
          · have hb := hLower17.trans (hOrder 17 q (by omega) hq)
            simpa [l, ite_eq_right hl0, ite_eq_left hl1] using hb
          · have hb := hLower23.trans (hOrder 23 q (by omega) hq)
            simpa [l, ite_eq_right hl0, ite_eq_right hl1] using hb
      · by_cases hr0 : q ≤ 3
        · have hb := (hOrder q 3 (by omega) (by omega)).trans hUpper3
          simpa [r, ite_eq_left hr0] using hb
        · by_cases hr1 : q ≤ 5
          · have hb := (hOrder q 5 (by omega) (by omega)).trans hUpper5
            simpa [r, ite_eq_right hr0, ite_eq_left hr1] using hb
          · by_cases hr2 : q ≤ 7
            · have hb := (hOrder q 7 (by omega) (by omega)).trans hUpper7
              simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_left hr2] using hb
            · by_cases hr3 : q ≤ 9
              · have hb := (hOrder q 9 (by omega) (by omega)).trans hUpper9
                simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_left hr3] using hb
              · by_cases hr4 : q ≤ 13
                · have hb := (hOrder q 13 (by omega) (by omega)).trans hUpper13
                  simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_left hr4] using hb
                · by_cases hr5 : q ≤ 16
                  · have hb := (hOrder q 16 (by omega) (by omega)).trans hUpper16
                    simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4, ite_eq_left hr5] using hb
                  · by_cases hr6 : q ≤ 27
                    · have hb := (hOrder q 27 (by omega) (by omega)).trans hUpper27
                      simpa [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4, ite_eq_right hr5, ite_eq_left hr6] using hb
                    · simp only [r, ite_eq_right hr0, ite_eq_right hr1, ite_eq_right hr2, ite_eq_right hr3, ite_eq_right hr4, ite_eq_right hr5, ite_eq_right hr6]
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
    let profile21 : Profile := (400000, 0, [0, 1118208], [0], [4])
    have hPiece21at0 : profilePiece profile21 0 = 0 := by
      norm_num [profilePiece, profile21, pieceResidual, abs, max_def, min_def]
    have hProf21 : profileError profile21 = 0 := by
      change profilePiece profile21 0 + (0) = 0
      simp only [hPiece21at0, add_zero]
    let profile22 : Profile := (100000, 0, [0, 9148416], [0], [1])
    have hPiece22at0 : profilePiece profile22 0 = 0 := by
      norm_num [profilePiece, profile22, pieceResidual, abs, max_def, min_def]
    have hProf22 : profileError profile22 = 0 := by
      change profilePiece profile22 0 + (0) = 0
      simp only [hPiece22at0, add_zero]
    let profile23 : Profile := (39500, 464640000000, [1333248, 3840000, 7680000, 9148416], [0, 0, 0], [4, 3, 1])
    have hPiece23at0 : profilePiece profile23 0 = 0 := by
      norm_num [profilePiece, profile23, pieceResidual, abs, max_def, min_def]
    have hPiece23at1 : profilePiece profile23 1 = 0 := by
      norm_num [profilePiece, profile23, pieceResidual, abs, max_def, min_def]
    have hPiece23at2 : profilePiece profile23 2 = 0 := by
      norm_num [profilePiece, profile23, pieceResidual, abs, max_def, min_def]
    have hProf23 : profileError profile23 = 0 := by
      change profilePiece profile23 0 + (profilePiece profile23 1 + (profilePiece profile23 2 + (0))) = 0
      simp only [hPiece23at0, hPiece23at1, hPiece23at2, add_zero]
    let profile24 : Profile := (0, 768000000000, [2635776, 7680000, 10444800], [0, 0], [3, 1])
    have hPiece24at0 : profilePiece profile24 0 = 0 := by
      norm_num [profilePiece, profile24, pieceResidual, abs, max_def, min_def]
    have hPiece24at1 : profilePiece profile24 1 = 0 := by
      norm_num [profilePiece, profile24, pieceResidual, abs, max_def, min_def]
    have hProf24 : profileError profile24 = 0 := by
      change profilePiece profile24 0 + (profilePiece profile24 1 + (0)) = 0
      simp only [hPiece24at0, hPiece24at1, add_zero]
    let profiles : List Profile := [profile0, profile2, profile4, profile8, profile14, profile21, profile22, profile23, profile24]
    let descriptors : List (ℤ × ℤ × ℤ × ℤ) := [(0, 0, 0, 20480000), (263800, -73728000, 0, 3010560), (200000, 0, 0, 4147200), (163800, 0, 0, 6014976),
      (-60400, 927571968000, 2641920, 20480000), (400000, 0, 0, 1118208), (100000, 0, 0, 9148416),
      (39500, 464640000000, 1333248, 9148416), (0, 768000000000, 2635776, 10444800)]
    have hProfileErrors : profiles.map profileError = List.replicate profiles.length 0 := by
      change profiles.map profileError = [0, 0, 0, 0, 0, 0, 0, 0, 0]
      simp only [profiles, List.map_cons, List.map_nil, hProf0, hProf2, hProf4, hProf8, hProf14, hProf21, hProf22, hProf23, hProf24]
    have hDescriptorData : profiles.map
        (fun (m, b, X, k, _i) => (m, b, (X[0]?).getD 0, (X[pieces k]?).getD 0)) = descriptors := by rfl
    have hProfiles := long_simultaneous_dyadic_defect_of_signed_profile_residuals
      profiles descriptors hProfileErrors hDescriptorData
    let assignment (i : ℕ) : ℕ := ([5, 5, 5, 5, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 8, 8, 8, 4, 0, 0, 0] : List ℕ)[i]?.getD 0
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
    let endInput0 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(0, -4872712965120, 2262922421760, -21679257600, 400000, 0, 11531520),
      (1, 11808922245120, -2540324666880, -56354538240, 400000, 0, 3843840),
      (2, -17895212375040, 7664678461440, -56354538240, 400000, 0, 1921920),
      (3, 145888718976000, -46800904550400, -129591221760, 400000, 0, 1153152)]
    let endInput4 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(4, 45862008192000, -17192977401600, -129591221760, 263800, -73728000, 768768),
      (5, 147232925199360, -52150711092480, -129591221760, 263800, -73728000, 549120),
      (6, -61992898007040, 3473017067520, -129591221760, 200000, 0, 411840),
      (7, 939881611468800, -313460016629760, -258755777280, 200000, 0, 320320)]
    let endInput8 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(8, 552156161356800, -210492358876800, -258755777280, 200000, 0, 256256),
      (9, 751733561779200, -282884300899200, -258755777280, 200000, 0, 209664),
      (10, 141007564938240, -132750858240000, -258755777280, 163800, 0, 174720),
      (11, 1404489181455360, -508900322810880, -258755777280, 163800, 0, 147840)]
    let endInput12 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(12, 529249581020160, -300480985284480, -258755777280, 163800, 0, 126720),
      (13, 864008684098560, -431122947615360, -258755777280, 163800, 0, 109824),
      (14, -317257576796160, -174222263255040, -258755777280, 100000, 0, 96096),
      (15, 2314942307758080, -670465635840000, -331646515200, 100000, 0, 160160)]
    let endInput16 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(16, 1648286178739200, -519383639174400, -331646515200, 100000, 0, 128128),
      (17, 1925082788428800, -843638565369600, -515920204800, 100000, 0, 104832),
      (18, 787953927720960, -665629500856320, -515920204800, 39500, 464640000000, 87360),
      (19, 3153215545159680, -1589922803589120, -651438627840, 39500, 464640000000, 73920)]
    let endInput20 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(20, 1460109207997440, -1396975846506240, -651438627840, 39500, 464640000000, 63360),
      (21, 2191413575070720, -1800401099777280, -651438627840, 39500, 464640000000, 54912),
      (22, -104919488593920, -1645964145745920, -651438627840, 39500, 464640000000, 48048),
      (23, 2194999923916800, -1022744346624000, -788582995200, 39500, 464640000000, 144144)]
    let endInput24 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(24, 1908731323699200, -918607802112000, -788582995200, 0, 768000000000, 96096),
      (25, 3336432763023360, -953367493478400, -788582995200, 0, 768000000000, 68640),
      (26, 2382149297848320, -1104594891079680, -788582995200, 0, 768000000000, 51480),
      (27, 2438461492346880, -813411649290240, -1150511281920, -60400, 927571968000, 120120)]
    let endInput28 : List (ℕ × ℤ × ℤ × ℤ × ℤ × ℤ × ℕ) := [(28, 3548505165004800, -1764794153041920, -1150511281920, 0, 0, 60060),
      (29, 3837651479101440, -9423004631040, -1153140468480, 0, 0, 90090),
      (30, 9446526717788160, 0, -1153140468480, 0, 0, 45045)]
    let endInputs := endInput0 ++ endInput4 ++ endInput8 ++ endInput12 ++ endInput16 ++ endInput20 ++ endInput24 ++ endInput28
    have hEndInputs : (List.range 31).map endpointInput = endInputs := by rfl
    have hEndpointMap (C : ℤ) : (List.range 31).map (drow C) = endInputs.map (variableTerm C) := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantMap :
        (List.range 31).map (fun i => Q i * (j i : ℤ) * b i) = endInputs.map constantTerm := by
      rw [← hEndInputs, List.map_map] <;> rfl
    have hConstantSum : ((List.range 31).map (fun i => Q i * (j i : ℤ) * b i)).sum = -405598586252328848389570560000 := by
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
    let coeff0at0 : List ℤ := [-4261961015200014963572736000000000000, 1458462202961560676157358080000000000,
      -1458178827894060675162439680000000000, 1041199343013903655608778752000000000]
    let coeff0at4 : List ℤ := [-421394080522825746164238778368000000, -1594398443731624645487493120000000,
      -618044492116287884214927360000000000, 762926845926866876136161280000000000]
    let coeff0at8 : List ℤ := [-20767544144364270444871680000000000, 24673303191235623817052160000000000,
      -329836614781706018465419100160000000, 152137586706036353346809364480000000]
    let coeff0at12 : List ℤ := [-179908364654488244499681116160000000, -118248160081067799291491254272000000,
      -290793952711625465410250342400000000, 787598843701890110906695680000000000]
    let coeff0at16 : List ℤ := [261169447364938571276353536000000000, -41715479750685683651444736000000000,
      -198776438784540160705953792000000000, -54019071457590929303745331200000000]
    let coeff0at20 : List ℤ := [-239601863056107006349384089600000000, -193204748842727218016598097920000000,
      -321456876197484767510978887680000000, -3152547625937511068467200000000]
    let coeff0at24 : List ℤ := [24408668869705641253404672000000000, 248960675600671509011496960000000000,
      16941563952575952338288640000000000, 646295939304079394118901432320000000]
    let coeff0at28 : List ℤ := [2522038100750008854773760000000000, 1145546367010011834466959360000000000,
      -1142783544264281872266800450764800000]
    let row0 := coeff0at0 ++ coeff0at4 ++ coeff0at8 ++ coeff0at12 ++ coeff0at16 ++ coeff0at20 ++ coeff0at24 ++ coeff0at28
    let G0 (i : ℕ) : ℕ := ([0, 1, 3, 7, 24, 25, 26, 27, 28, 29, 31] : List ℕ)[i]?.getD 0
    have hFixed0 : Cfix 24 = -8555001330992291971013639279738880000000 := by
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
    let prefixValues0 : List ℤ := [0, -4261961015200014963572736000000000000, -2803498812238454287415377920000000000,
      -4261677640132514962577817600000000000, -3220478297118611306969038848000000000,
      -3641872377641437053133277626368000000, -3643466776085168677778765119488000000,
      -4261511268201456561993692479488000000, -3498584422274589685857531199488000000,
      -3519351966418953956302402879488000000, -3494678663227718332485350719488000000,
      -3824515278009424350950769819648000000, -3672377691303387997603960455168000000,
      -3852286055957876242103641571328000000, -3970534216038944041395132825600000000,
      -4261328168750569506805383168000000000, -3473729325048679395898687488000000000,
      -3212559877683740824622333952000000000, -3254275357434426508273778688000000000,
      -3453051796218966668979732480000000000, -3507070867676557598283477811200000000,
      -3746672730732664604632861900800000000, -3939877479575391822649459998720000000,
      -4261334355772876590160438886400000000, -4261337508320502527671507353600000000,
      -4236928839450796886418102681600000000, -3987968163850125377406605721600000000,
      -3971026599897549425068317081600000000, -3324730660593470030949415649280000000,
      -3322208622492720022094641889280000000, -2176662255482708187627682529280000000,
      -3319445799746990059894482980044800000]
    let prefix0 (i : ℕ) : ℤ := (prefixValues0[min i 31]?).getD 0
    have hScan0 : row0.scanl (· + ·) 0 = prefixValues0 := by
      norm_num [row0, coeff0at0, coeff0at4, coeff0at8, coeff0at12, coeff0at16, coeff0at20, coeff0at24, coeff0at28, prefixValues0,
        List.scanl_cons, List.scanl_nil, List.cons.injEq]
    have hPreEq0 : (fun i => sumPrefix i D0) = prefix0 := by
      have hLength : row0.length = 31 := by rfl
      funext i
      simpa only [D0, hScan0, hLength, prefix0] using hPrefix row0 i
    have hGroupErrors0 : (List.range 10).map (groupError prefix0 G0) = List.replicate 10 0 := by rfl
    have hSupport0 : (List.range 10).map (groupSupport prefix0 G0) =
        [0, 290742819255001020786278400000000000, 170697601265918999312373645312000000,
        688089128577975915853098516480000000, 218067047681950198957917339648000000000,
        2224214675816399261508713840640000000000, 151355932352313558190270709760000000000,
        5774007921742645307058265396346880000000, 50440762015000177095475200000000000000,
        55256454914599244003178184704000000000] := by rfl
    have hZeroFast0 : sumPrefix 10 (groupError prefix0 G0) +
        max 0 (-8555001330992291971013639279738880000000 + sumPrefix 10 (groupSupport prefix0 G0)) = 0 := by
      change ((List.range 10).map (groupError prefix0 G0)).sum +
        max 0 (-8555001330992291971013639279738880000000 + ((List.range 10).map (groupSupport prefix0 G0)).sum) = 0
      rw [hGroupErrors0, hSupport0] <;> norm_num
    have hZero0 : sumPrefix 10 (groupError (fun i => sumPrefix i D0) G0) +
        max 0 (-8555001330992291971013639279738880000000 + sumPrefix 10 (groupSupport (fun i => sumPrefix i D0) G0)) = 0 := by
      simpa only [hPreEq0] using hZeroFast0
    let coeff1at0 : List ℤ := [6522806305248992598278799360000000000, 113259194318431374079426560000000000,
      -443490758585720412296970240000000000, -1189265391919631448189960192000000000]
    let coeff1at4 : List ℤ := [-785568711107683590423202234368000000, -565183724362648466299677573120000000,
      -596932366122625472428769280000000000, -389778387420677762061434880000000000]
    let coeff1at8 : List ℤ := [-516163459738498145936474112000000000, -421008170423228450344009728000000000,
      -475078066302312032478859100160000000, -246505865483998556923122155520000000]
    let coeff1at12 : List ℤ := [-352840348689428885981531996160000000, -304612860653485346347309596672000000,
      -348454966419555095465164800000000000, 171213015995752518443335680000000000]
    let coeff1at16 : List ℤ := [-44424226968878588444540928000000000, -374001574999475630660124672000000000,
      -380841165448164140774326272000000000, -365382754446433335022662451200000000]
    let coeff1at20 : List ℤ := [-440597780115964812202711449600000000, -387772918854404976654648606720000000,
      -457644926159392585729053818880000000, -761605418809931641768850227200000000]
    let coeff1at24 : List ℤ := [-279615949340268490137796608000000000, 87976610215134628266639360000000000,
      -87975978107450390048931840000000000, 225657423956380947577118392320000000]
    let coeff1at28 : List ℤ := [-225634392003735640678072320000000000, 1142805357266193643025203200000000000,
      -1142783544264281872266800450764800000]
    let row1 := coeff1at0 ++ coeff1at4 ++ coeff1at8 ++ coeff1at12 ++ coeff1at16 ++ coeff1at20 ++ coeff1at24 ++ coeff1at28
    let G1 (i : ℕ) : ℕ := ([0, 15, 18, 19, 20, 21, 22, 23, 24, 25, 27, 29, 31] : List ℕ)[i]?.getD 0
    have hFixed1 : Cfix 32 = 5571529579762232864164996574085120000000 := by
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
    let prefixValues1 : List ℤ := [0, 6522806305248992598278799360000000000, 6636065499567423972358225920000000000,
      6192574740981703560061255680000000000, 5003309349062072111871295488000000000,
      4217740637954388521448093253632000000, 3652556913591740055148415680512000000,
      3055624547469114582719646400512000000, 2665846160048436820658211520512000000,
      2149682700309938674721737408512000000, 1728674529886710224377727680512000000,
      1253596463584398191898868580352000000, 1007090598100399634975746424832000000,
      654250249410970748994214428672000000, 349637388757485402646904832000000000,
      1182422337930307181740032000000000, 172395438333682825625075712000000000,
      127971211364804237180534784000000000, -246030363634671393479589888000000000,
      -626871529082835534253916160000000000, -992254283529268869276578611200000000,
      -1432852063645233681479290060800000000, -1820624982499638658133938667520000000,
      -2278269908659031243862992486400000000, -3039875327468962885631842713600000000,
      -3319491276809231375769639321600000000, -3231514666594096747502999961600000000,
      -3319490644701547137551931801600000000, -3093833220745166189974813409280000000,
      -3319467612748901830652885729280000000, -2176662255482708187627682529280000000,
      -3319445799746990059894482980044800000]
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
        [1213165318716495168465272832000000000, -321871047336327414261051555840000000000,
        -495855197413509711288172806144000000000, -475728346289256202199506511462400000000,
        -573658309710986185487930307379200000000, -504880340348435279604352485949440000000,
        -595853693859529146619228072181760000000, -1964941980529623635763633586176000000000,
        -721409149297892704555515248640000000000, 5647250050984236998983680000000000,
        205767464933171836077610106880000000, 436260038235415168054984704000000000] := by rfl
    have hZeroFast1 : sumPrefix 12 (groupError prefix1 G1) +
        max 0 (5571529579762232864164996574085120000000 + sumPrefix 12 (groupSupport prefix1 G1)) = 0 := by
      change ((List.range 12).map (groupError prefix1 G1)).sum +
        max 0 (5571529579762232864164996574085120000000 + ((List.range 12).map (groupSupport prefix1 G1)).sum) = 0
      rw [hGroupErrors1, hSupport1] <;> norm_num
    have hZero1 : sumPrefix 12 (groupError (fun i => sumPrefix i D1) G1) +
        max 0 (5571529579762232864164996574085120000000 + sumPrefix 12 (groupSupport (fun i => sumPrefix i D1) G1)) = 0 := by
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
      cuts blocks results hCutData hBlockData 10 12 G0 G1 row0 row1
      (-8555001330992291971013639279738880000000) (5571529579762232864164996574085120000000) (by rfl) (by rfl) (by rfl) (by rfl)
      hWData hEach hResults hCoefficients0 hFixed0 hZero0 hCoefficients1 hFixed1 hZero1
    linarith only [hScore]
theorem longcert_runrows_arbitrary_width_bound (states : List (Option Int)) (rows : List (Nat × Nat × List Int)) : (LongCert.runRows states rows).length ≤ states.length ∧ ∀ r ∈ rows, (LongCert.runRows states rows).length ≤ r.2.2.length := by
    have hscan : ∀ (prior : List (Option Int)) (vals : List Int) (lo hi k : Nat) (best : Option Int),
        (LongCert.scan prior vals lo hi k best).length ≤ prior.length ∧
        (LongCert.scan prior vals lo hi k best).length ≤ vals.length := by
      intro prior
      induction prior with
      | nil =>
          intro vals lo hi k best
          cases vals with
          | nil => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
          | cons v vs => exact ⟨Nat.le_refl 0, Nat.zero_le _⟩
      | cons a xs ih =>
          intro vals lo hi k best
          cases vals with
          | nil => exact ⟨Nat.zero_le _, Nat.le_refl 0⟩
          | cons v vs =>
              have h := ih vs lo hi (k + 1) (LongCert.stepMax best (LongCert.cell a v lo hi k))
              exact ⟨Nat.succ_le_succ h.1, Nat.succ_le_succ h.2⟩
    have hfold : ∀ (rows : List (Nat × Nat × List Int)) (states : List (Option Int)),
        (LongCert.runRows states rows).length ≤ states.length ∧
        ∀ r ∈ rows, (LongCert.runRows states rows).length ≤ r.2.2.length := by
      intro rows
      induction rows with
      | nil =>
          intro states
          constructor
          · exact Nat.le_refl states.length
          · intro r hr
            cases hr
      | cons row rest ih =>
          intro states
          let next : List (Option Int) := LongCert.scan states row.2.2 row.1 row.2.1 0 none
          have hnext := hscan states row.2.2 row.1 row.2.1 0 none
          have hrest := ih next
          constructor
          · exact Nat.le_trans hrest.1 hnext.1
          · intro r hr
            have hm : r = row ∨ r ∈ rest := List.mem_cons.mp hr
            cases hm with
            | inl heq =>
                subst r
                exact Nat.le_trans hrest.1 hnext.2
            | inr hmem =>
                exact hrest.2 r hmem
    exact hfold rows states
end Frankl.Literature


#print axioms Frankl.Literature.long_analytical_table_g_second_trial_score_bound
#check Frankl.Literature.long_analytical_table_g_second_trial_score_bound

#print axioms Frankl.Literature.long_analytical_table_b_third_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_third_trial_compressed_score

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_second_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_second_trial_score_bound

#print axioms Frankl.Literature.long_analytic_table_a_region_zero_fifth_trial_score_bound
#check Frankl.Literature.long_analytic_table_a_region_zero_fifth_trial_score_bound

#print axioms Frankl.Literature.long_analytical_table_b_ninth_trial_compressed_score
#check Frankl.Literature.long_analytical_table_b_ninth_trial_compressed_score

#print axioms Frankl.Literature.longcert_runrows_arbitrary_width_bound
#check Frankl.Literature.longcert_runrows_arbitrary_width_bound
