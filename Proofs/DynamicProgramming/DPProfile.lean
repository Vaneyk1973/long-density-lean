import ScaleProof
namespace LongReplay

/-- Integer numerator of the profile at z/Z with denominator Z times 2^q. -/
def profileNum (Z : ℤ) : ℕ → ℤ → ℤ
  | 0, z => min (2 * min z (Z-z)) (Z - min z (Z-z))
  | q+1, z => let u := min z (Z-z)
              u * 2^(q+1) + profileNum Z q (2*u)

theorem profileNum_spec (q Z : ℕ) (hZ : 0 < Z) (z : ℤ) :
    psi q ((z : ℝ) / Z) * 2^q = (profileNum Z q z : ℝ) / Z := by
  have hp : (0 : ℝ) < Z := by exact_mod_cast hZ
  have sub (x : ℝ) : 1 - x / Z = (Z - x) / Z := by rw [sub_div, div_self hp.ne']
  have fold (x : ℝ) : min (x / Z) (1 - x / Z) = min x (Z-x) / Z := by
    rw [sub, min_div_div_right hp.le]
  induction q generalizing z with
  | zero =>
    let x := (z : ℝ) / Z
    change min (2 * min x (1-x)) (1-min x (1-x)) * 2^0 = _
    unfold x
    rw [fold, sub, ← mul_div_assoc, min_div_div_right hp.le, profileNum]
    push_cast
    ring
  | succ q ih =>
    let u : ℤ := min z (Z-z)
    have hu : min ((z : ℝ) / Z) (1 - (z : ℝ) / Z) = (u : ℝ) / Z := by
      rw [fold]; simp [u]
    change ((min ((z : ℝ) / Z) (1 - (z : ℝ) / Z)) +
      psi q (2 * min ((z : ℝ) / Z) (1 - (z : ℝ) / Z)) / 2) * 2^(q+1) =
        ((u * 2^(q+1) + profileNum Z q (2*u) : ℤ) : ℝ) / Z
    rw [hu, ← mul_div_assoc, Int.cast_add, add_div, ← ih]
    push_cast
    rw [pow_succ]
    ring

def profileCheck (q N Z : ℕ) (zs ds : List ℕ) : Bool :=
  (List.range (N+1)).all fun i =>
    profileNum Z q (zs.getD i 0) == ((ds.getD i 0 : ℤ) + 2 * zs.getD i 0) * 2^q

theorem profile_spec (q N Z : ℕ) (zs ds : List ℕ) (hZ : 0 < Z)
    (h : profileCheck q N Z zs ds = true) :
    ∀ i ≤ N, psi q (((zs.getD i 0 : ℕ) : ℝ) / (Z : ℝ)) -
      2 * (((zs.getD i 0 : ℕ) : ℝ) / (Z : ℝ)) = ((ds.getD i 0 : ℕ) : ℝ) / (Z : ℝ) := by
  intro i hi
  have he := eq_of_beq (List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have hp := profileNum_spec q Z hZ (zs.getD i 0)
  rw [he] at hp
  push_cast at hp
  apply mul_right_cancel₀ (show (2 : ℝ)^q ≠ 0 by positivity)
  rw [sub_mul, hp]
  ring

end LongReplay
