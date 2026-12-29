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
theorem long_g_scalar_profile_bounds_36_through_42 : ∀ a ∈ ([(361516, -393216, 0, 1560576),
          (161275, -3072000, 0, 6266880),
          (-86697, 1433832960000, 5001216, 11489280),
          (-96560, 1483160616960, 5001216, 17920000),
          (200000, 0, 0, 5038080),
          (-179955, 2764108800000, 9873408, 17920000),
          (138725, 235294464000, 706560, 5038080)] : List (ℤ × ℤ × ℤ × ℤ)), ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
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
    let row36 : Profile := (361516, -393216, [0, 1440000, 1560576], [0, 5], [4, 1])
    let row37 : Profile := (161275, -3072000, [0, 5760000, 6266880], [0, 3], [2, 1])
    let row38 : Profile := (-86697, 1433832960000, [5001216, 7680000, 11489280], [0, 0], [2, 1])
    let row39 : Profile := (-96560, 1483160616960, [5001216, 15360000, 17920000], [0, 0], [2, 0])
    let row40 : Profile := (200000, 0, [0, 5038080], [0], [2])
    let row41 : Profile := (-179955, 2764108800000, [9873408, 15360000, 17920000], [0, 0], [1, 0])
    let row42 : Profile := (138725, 235294464000, [706560, 1920000, 3840000, 5038080], [0, 0, 0], [5, 3, 2])
    let profiles : List Profile := [row36, row37, row38, row39, row40, row41, row42]
    let descriptors : List Descriptor := [(361516, -393216, 0, 1560576),
        (161275, -3072000, 0, 6266880),
        (-86697, 1433832960000, 5001216, 11489280),
        (-96560, 1483160616960, 5001216, 17920000),
        (200000, 0, 0, 5038080),
        (-179955, 2764108800000, 9873408, 17920000),
        (138725, 235294464000, 706560, 5038080)]
    change ∀ a ∈ descriptors, ∀ d n : ℕ, 3 * n ≤ 2 ^ d →
        (fun z : ℝ =>
          (a.2.2.1 : ℝ) / 61440000 ≤ z → z ≤ (a.2.2.2 : ℝ) / 61440000 →
          (a.1 : ℝ) / 100000 * z + (a.2.1 : ℝ) / 6144000000000 ≤
            (LongAudit.B d n : ℝ) / (2 : ℝ) ^ d - 2 * z) ((n : ℝ) / (2 : ℝ) ^ d)
    have hPiece36_0 : checked row36 0 = 0 := by
      norm_num [checked, residual, row36, xAt, nAt, abs, max_def, min_def]
    have hPiece36_1 : checked row36 1 = 0 := by
      norm_num [checked, residual, row36, xAt, nAt, abs, max_def, min_def]
    have hPiece37_0 : checked row37 0 = 0 := by
      norm_num [checked, residual, row37, xAt, nAt, abs, max_def, min_def]
    have hPiece37_1 : checked row37 1 = 0 := by
      norm_num [checked, residual, row37, xAt, nAt, abs, max_def, min_def]
    have hPiece38_0 : checked row38 0 = 0 := by
      norm_num [checked, residual, row38, xAt, nAt, abs, max_def, min_def]
    have hPiece38_1 : checked row38 1 = 0 := by
      norm_num [checked, residual, row38, xAt, nAt, abs, max_def, min_def]
    have hPiece39_0 : checked row39 0 = 0 := by
      norm_num [checked, residual, row39, xAt, nAt, abs, max_def, min_def]
    have hPiece39_1 : checked row39 1 = 0 := by
      norm_num [checked, residual, row39, xAt, nAt, abs, max_def, min_def]
    have hPiece40_0 : checked row40 0 = 0 := by
      norm_num [checked, residual, row40, xAt, nAt, abs, max_def, min_def]
    have hPiece41_0 : checked row41 0 = 0 := by
      norm_num [checked, residual, row41, xAt, nAt, abs, max_def, min_def]
    have hPiece41_1 : checked row41 1 = 0 := by
      norm_num [checked, residual, row41, xAt, nAt, abs, max_def, min_def]
    have hPiece42_0 : checked row42 0 = 0 := by
      norm_num [checked, residual, row42, xAt, nAt, abs, max_def, min_def]
    have hPiece42_1 : checked row42 1 = 0 := by
      norm_num [checked, residual, row42, xAt, nAt, abs, max_def, min_def]
    have hPiece42_2 : checked row42 2 = 0 := by
      norm_num [checked, residual, row42, xAt, nAt, abs, max_def, min_def]
    have hErrors : profiles.map error = List.replicate profiles.length 0 := by
      change [checked row36 0 + (checked row36 1 + (0)),
        checked row37 0 + (checked row37 1 + (0)),
        checked row38 0 + (checked row38 1 + (0)),
        checked row39 0 + (checked row39 1 + (0)),
        checked row40 0 + (0),
        checked row41 0 + (checked row41 1 + (0)),
        checked row42 0 + (checked row42 1 + (checked row42 2 + (0)))] = List.replicate profiles.length 0
      simp only [hPiece36_0, hPiece36_1, hPiece37_0, hPiece37_1, hPiece38_0, hPiece38_1, hPiece39_0, hPiece39_1,
        hPiece40_0, hPiece41_0, hPiece41_1, hPiece42_0, hPiece42_1, hPiece42_2, add_zero]
      rfl
    have hDescriptors : profiles.map descriptor = descriptors := by rfl
    exact long_simultaneous_dyadic_defect_of_signed_profile_residuals profiles descriptors hErrors hDescriptors
end Frankl.Literature


#print axioms Frankl.Literature.long_g_scalar_profile_bounds_36_through_42
#check Frankl.Literature.long_g_scalar_profile_bounds_36_through_42
