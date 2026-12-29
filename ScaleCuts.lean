import ScaleProof
open Frankl.Literature.LongAudit Finset
namespace LongReplay.Scale
abbrev Weights := List (ℕ × ℕ)
def acc (x : Weights) (f : ℕ → ℕ → ℕ) : ℕ :=
  match x with
  | [] => 0
  | (l,p)::xs => f l p + acc xs f

def total (x : Weights) := acc x (fun _ p => p)
def valid (L : ℕ) (x : Weights) :=
  x.all fun (l,_) => decide (1 ≤ l ∧ l ≤ 512) && (L / l * l == L)

noncomputable section
def raw (x : Weights) (f : ℕ → ℝ) : ℝ :=
  match x with
  | [] => 0
  | (l,p)::xs => p * f l + raw xs f
def wt (x : Weights) (l : ℕ) := raw x (fun k => if k = l then 1 else 0) / total x
def support := Icc 1 (512 : ℕ)

theorem split {x : Weights} {L l p : ℕ} (h : valid L ((l,p)::x) = true) :
    (1 ≤ l ∧ l ≤ 512) ∧ L / l * l = L ∧ valid L x = true := by
  simpa [valid, and_assoc] using h

theorem summed {x : Weights} {L : ℕ} (h : valid L x = true) (f : ℕ → ℝ) :
    ∑ l ∈ support, wt x l * f l = raw x f / total x := by
  unfold wt
  simp_rw [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  apply congrArg (fun y : ℝ => y * (total x : ℝ)⁻¹)
  induction x with
  | nil => simp [raw]
  | cons lp xs ih =>
    obtain ⟨l,p⟩ := lp
    have hl : l ∈ support := mem_Icc.mpr (split h).1
    simp only [raw, add_mul, sum_add_distrib, ih (split h).2.2]
    simp [ite_mul, mul_ite, hl]

theorem normalized {x : Weights} {L : ℕ} (h : valid L x = true) (ht : 0 < total x) :
    (∀ l ∈ support, 0 ≤ wt x l) ∧ (∑ l ∈ support, wt x l) = 1 := by
  constructor
  · intro l _
    apply div_nonneg _ (Nat.cast_nonneg _)
    clear h ht
    induction x with
    | nil => simp [raw]
    | cons lp xs ih =>
      obtain ⟨j,p⟩ := lp
      rw [raw]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by split <;> norm_num)) ih
  · have eq : raw x (fun _ => 1) = total x := by
      clear h ht
      unfold total
      induction x with
      | nil => simp [acc,raw]
      | cons lp xs ih => obtain ⟨j,p⟩ := lp; simp [acc,raw,ih]
    simpa [eq, (show (total x : ℝ) ≠ 0 by positivity)] using summed h (fun _ => 1)

def tau (x : Weights) (L j : ℕ) := acc x (fun l p => p * (L/l) * min l (2*l-j))
def cost (x : Weights) (L j : ℕ) := acc x (fun l p => p * (if l ≤ j then L else (L/l)*j))
def cum (x : Weights) (j : ℕ) := acc x (fun l p => if l ≤ j then p else 0)

theorem clip {L l j : ℕ} (hl : 1 ≤ l) (hd : L / l * l = L) :
    (↑(L/l) : ℝ) * ↑(min l (2*l-j)) =
      (L : ℝ) * min 1 (max 0 (2 - (j : ℝ) / l)) := by
  have hp : (0 : ℝ) < l := by exact_mod_cast hl
  have hd' : (↑(L/l) : ℝ) * l = L := by exact_mod_cast hd
  by_cases h : j ≤ l
  · have h1 : (j : ℝ) / l ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast h)
    rw [min_eq_left (show l ≤ 2*l-j by omega), min_eq_left (le_max_of_le_right (by linarith : (1:ℝ) ≤ 2-j/(l:ℝ))), mul_one, hd']
  by_cases h' : 2*l ≤ j
  · have h2 : (2 : ℝ) ≤ j/(l:ℝ) := (le_div_iff₀ hp).mpr (by exact_mod_cast h')
    rw [Nat.sub_eq_zero_of_le h', min_eq_right (Nat.zero_le _), Nat.cast_zero, mul_zero,
      max_eq_left (by linarith : (2:ℝ)-j/(l:ℝ) ≤ 0), min_eq_right (by norm_num : (0:ℝ) ≤ 1), mul_zero]
  · have h2 : (j : ℝ)/(l:ℝ) ≤ 2 := (div_le_iff₀ hp).mpr (by exact_mod_cast le_of_not_ge h')
    have h1 : (1 : ℝ) ≤ j/(l:ℝ) := (one_le_div hp).mpr (by exact_mod_cast le_of_not_ge h)
    rw [min_eq_right (show 2*l-j ≤ l by omega), Nat.cast_sub (by omega : j ≤ 2*l),
      max_eq_right (by linarith : (0:ℝ) ≤ 2-j/(l:ℝ)), min_eq_right (by linarith : (2:ℝ)-j/(l:ℝ) ≤ 1)]
    push_cast
    rw [← hd']
    rw [mul_assoc, mul_sub (l:ℝ), mul_div_cancel₀ _ hp.ne']
    ring
