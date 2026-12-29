import ScaleCuts
open Frankl.Literature.LongAudit Finset
namespace LongReplay.Scale

def numA (x : Weights) (L A C D j f : ℕ) : ℤ :=
  (A * total x * L * D * j : ℕ) + 6 * (f : ℤ) *
    ((total x * L * D : ℕ) - (C * tau x L j : ℕ) : ℤ) - (6 * D * j * cost x L j : ℕ)
def denA (x : Weights) (L D j : ℕ) := 3 * total x * L * D * j * j
def denE (x : Weights) (j : ℕ) := total x * j * (j+1)

theorem oneA (L A C D l j : ℕ) (hl : 1 ≤ l) (hd : L / l * l = L) (hj : 0 < j) (hD : 0 < D) :
    cutA ((A : ℝ)/3) ((C : ℝ)/D) l j * (3 * L * D * j * j : ℝ) =
      (A : ℝ) * L * D * j + 6 * F j j *
        ((L : ℝ) * D - C * (↑(L/l) * ↑(min l (2*l-j)) : ℝ)) -
      6 * D * j * (↑(if l ≤ j then L else (L/l)*j) : ℝ) := by
  have jp : (j : ℝ) ≠ 0 := by positivity
  have dp : (D : ℝ) ≠ 0 := by positivity
  have eq : 2 / (↑(max j l) : ℝ) * (L * (j : ℝ)) =
      2 * ↑(if l ≤ j then L else (L/l)*j) := by
    split
    next h =>
      rw [max_eq_left h, mul_comm (L:ℝ), ← mul_assoc, div_mul_cancel₀ _ jp]
    next h =>
      have lp : (l : ℝ) ≠ 0 := by positivity
      have hd' : (L : ℝ) = (l : ℝ) * ↑(L/l) := by exact_mod_cast (Nat.mul_comm _ _).trans hd |>.symm
      rw [max_eq_right (le_of_not_ge h), hd', Nat.cast_mul, mul_assoc (l:ℝ), ← mul_assoc, div_mul_cancel₀ _ lp]
  rw [clip hl hd]
  unfold cutA
  generalize min (1:ℝ) (max 0 (2 - (j:ℝ)/l)) = u
  rw [sub_mul, show (3 * L * D * j * j : ℝ) = (j:ℝ) * (3 * L * D * j) by ring,
      ← mul_assoc, div_mul_cancel₀ _ jp, show (j:ℝ) * (3 * L * D * j) = L * (j:ℝ) * (3 * D * j) by ring,
      ← mul_assoc (2 / _ : ℝ), eq, add_mul, show (3 * L * D * j : ℝ) = (j:ℝ) * (D * (3 * L)) by ring,
      mul_assoc (1 - _), ← mul_assoc (2 * _ / _ : ℝ), div_mul_cancel₀ _ jp,
      show 2 * (F j j:ℝ) * (D * (3 * L)) = D * ((F j j:ℝ) * (6 * L)) by ring,
      ← mul_assoc (1 - _), sub_mul, mul_right_comm ((C:ℝ)/D), div_mul_cancel₀ _ dp]
  ring

theorem rawA (x : Weights) (L A C D j : ℕ) (hx : valid L x = true) (hj : 0 < j) (hD : 0 < D) :
    raw x (fun l => cutA ((A : ℝ)/3) ((C : ℝ)/D) l j) * (3 * L * D * j * j : ℝ) =
      (numA x L A C D j (F j j) : ℝ) := by
  induction x with
  | nil => simp [raw,numA,total,cost,tau,acc]
  | cons lp xs ih =>
    obtain ⟨l,p⟩ := lp
    obtain ⟨hl,hd,hxs⟩ := split hx
    rw [raw, add_mul, ih hxs, mul_assoc, oneA L A C D l j hl.1 hd hj hD]
    simp only [numA,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,total,cost,tau,acc]
    push_cast
    ring

theorem rawE (x : Weights) (j : ℕ) (hj : 0 < j) :
    raw x (fun l => cutE l j) * ((j:ℝ) * (j+1)) = cum x j := by
  induction x with
  | nil => simp [raw,cum,acc]
  | cons lp xs ih =>
    obtain ⟨l,p⟩ := lp
    rw [raw, add_mul, ih, mul_assoc]
    simp only [cutE,cum,acc]
    split
    · rw [div_mul_cancel₀ _ (by positivity)]
      simp
    · simp

theorem scaledA (x : Weights) (L A C D j : ℕ) (hx : valid L x = true) (ht : 0 < total x)
    (hj : 0 < j) (hD : 0 < D) :
    mix support (wt x) (cutA ((A : ℝ)/3) ((C : ℝ)/D)) j * denA x L D j =
      (numA x L A C D j (F j j) : ℝ) := by
  unfold mix
  rw [summed hx (fun l => cutA ((A : ℝ)/3) ((C : ℝ)/D) l j)]
  rw [show (denA x L D j : ℝ) = (total x : ℝ) * (3*L*D*j*j) by unfold denA; push_cast; ring,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact rawA x L A C D j hx hj hD

theorem scaledE (x : Weights) (L j : ℕ) (hx : valid L x = true) (ht : 0 < total x)
    (hj : 0 < j) :
    mix support (wt x) cutE j * denE x j = (cum x j : ℝ) := by
  unfold mix
  rw [summed hx (fun l => cutE l j)]
  rw [show (denE x j : ℝ) = (total x : ℝ) * (j*(j+1)) by unfold denE; push_cast; ring,
    ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  exact rawE x j hj
