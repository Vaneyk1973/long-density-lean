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
theorem long_g_scalar_profile_bounds_31_through_35 : ∀ a ∈ ([(32906, 512820480000, 1560576, 3182592),
          (100000, 384000000000, 1560576, 6266880),
          (33333, 512000640000, 1560576, 9369600),
          (21148, 531168706560, 1560576, 11489280),
          (-40884, 627975389184, 1560576, 17920000)] : List (ℤ × ℤ × ℤ × ℤ)), ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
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
    let row31 : Profile := (32906, 512820480000, [1560576, 1920000, 3182592], [5, 0], [1, 3])
    let row32 : Profile := (100000, 384000000000, [1560576, 3840000, 5760000, 6266880], [0, 0, 3], [4, 2, 1])
    let row33 : Profile := (33333, 512000640000, [1560576, 1920000, 7680000, 9369600], [5, 0, 0], [1, 3, 1])
    let row34 : Profile := (21148, 531168706560, [1560576, 1920000, 7680000, 11489280], [5, 0, 0], [1, 3, 1])
    let row35 : Profile := (-40884, 627975389184, [1560576, 1920000, 7680000, 15360000, 17920000], [5, 0, 0, 0], [1, 3, 1, 0])
    let profiles : List Profile := [row31, row32, row33, row34, row35]
    let descriptors : List Descriptor := [(32906, 512820480000, 1560576, 3182592),
        (100000, 384000000000, 1560576, 6266880),
        (33333, 512000640000, 1560576, 9369600),
        (21148, 531168706560, 1560576, 11489280),
        (-40884, 627975389184, 1560576, 17920000)]
    change ∀ a ∈ descriptors, ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
        (fun z : ℝ =>
          (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
          (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
            (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z) ((n : ℝ) / (2 : ℝ) ^ d)
    have hPiece31_0 : checked row31 0 = 0 := by
      norm_num [checked, residual, row31, xAt, nAt, abs, max_def, min_def]
    have hPiece31_1 : checked row31 1 = 0 := by
      norm_num [checked, residual, row31, xAt, nAt, abs, max_def, min_def]
    have hPiece32_0 : checked row32 0 = 0 := by
      norm_num [checked, residual, row32, xAt, nAt, abs, max_def, min_def]
    have hPiece32_1 : checked row32 1 = 0 := by
      norm_num [checked, residual, row32, xAt, nAt, abs, max_def, min_def]
    have hPiece32_2 : checked row32 2 = 0 := by
      norm_num [checked, residual, row32, xAt, nAt, abs, max_def, min_def]
    have hPiece33_0 : checked row33 0 = 0 := by
      norm_num [checked, residual, row33, xAt, nAt, abs, max_def, min_def]
    have hPiece33_1 : checked row33 1 = 0 := by
      norm_num [checked, residual, row33, xAt, nAt, abs, max_def, min_def]
    have hPiece33_2 : checked row33 2 = 0 := by
      norm_num [checked, residual, row33, xAt, nAt, abs, max_def, min_def]
    have hPiece34_0 : checked row34 0 = 0 := by
      norm_num [checked, residual, row34, xAt, nAt, abs, max_def, min_def]
    have hPiece34_1 : checked row34 1 = 0 := by
      norm_num [checked, residual, row34, xAt, nAt, abs, max_def, min_def]
    have hPiece34_2 : checked row34 2 = 0 := by
      norm_num [checked, residual, row34, xAt, nAt, abs, max_def, min_def]
    have hPiece35_0 : checked row35 0 = 0 := by
      norm_num [checked, residual, row35, xAt, nAt, abs, max_def, min_def]
    have hPiece35_1 : checked row35 1 = 0 := by
      norm_num [checked, residual, row35, xAt, nAt, abs, max_def, min_def]
    have hPiece35_2 : checked row35 2 = 0 := by
      norm_num [checked, residual, row35, xAt, nAt, abs, max_def, min_def]
    have hPiece35_3 : checked row35 3 = 0 := by
      norm_num [checked, residual, row35, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      change [checked row31 0 + (checked row31 1 + (0)),
        checked row32 0 + (checked row32 1 + (checked row32 2 + (0))),
        checked row33 0 + (checked row33 1 + (checked row33 2 + (0))),
        checked row34 0 + (checked row34 1 + (checked row34 2 + (0))),
        checked row35 0 + (checked row35 1 + (checked row35 2 + (checked row35 3 + (0))))] = List.replicate profiles.length 0
      simp only [hPiece31_0, hPiece31_1, hPiece32_0, hPiece32_1, hPiece32_2, hPiece33_0, hPiece33_1, hPiece33_2,
        hPiece34_0, hPiece34_1, hPiece34_2, hPiece35_0, hPiece35_1, hPiece35_2, hPiece35_3, add_zero]
      rfl
    have hDescriptors : profiles.map descriptor = descriptors := by rfl
    exact long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles descriptors hErrors hDescriptors
end Frankl.Literature


#print axioms Frankl.Literature.long_g_scalar_profile_bounds_31_through_35
#check Frankl.Literature.long_g_scalar_profile_bounds_31_through_35
