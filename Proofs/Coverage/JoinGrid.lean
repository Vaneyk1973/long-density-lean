import JoinCoverage

namespace Frankl.Literature.LongAudit

def joinProfileQ (depth : ℕ) : ℚ → ℚ :=
  Nat.rec (fun z : ℚ => min (2 * min z (1 - z)) (1 - min z (1 - z)))
    (fun _ prev z => min z (1 - z) + prev (2 * min z (1 - z)) / 2) depth

theorem joinProfile_cast (q : ℕ) (z : ℚ) : (joinProfileQ q z : ℝ) = joinProfile q z := by
  induction q generalizing z with
  | zero => simp [joinProfileQ, joinProfile, Rat.cast_min]
  | succ q ih =>
    change ((min z (1 - z) + joinProfileQ q (2 * min z (1 - z)) / 2 : ℚ) : ℝ) = _
    simp [joinProfile, Rat.cast_min, ih]

def joinOffset (o : Fin 5) : ℚ := ([0, 1 / 3, 1 / 2, 2 / 3, 1] : List ℚ).getD o 0

theorem joinOffset_complete (t : ℝ)
    (ht : t = 0 ∨ t = 1 / 3 ∨ t = 1 / 2 ∨ t = 2 / 3 ∨ t = 1) :
    ∃ o : Fin 5, (joinOffset o : ℝ) = t := by
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by norm_num [joinOffset, List.getD_eq_getElem?_getD]⟩
  · exact ⟨1, by norm_num [joinOffset, List.getD_eq_getElem?_getD]⟩
  · exact ⟨2, by norm_num [joinOffset, List.getD_eq_getElem?_getD]⟩
  · exact ⟨3, by norm_num [joinOffset, List.getD_eq_getElem?_getD]⟩
  · exact ⟨4, by norm_num [joinOffset, List.getD_eq_getElem?_getD]⟩

def joinKnot (q i : ℕ) (o : Fin 5) : ℚ := ((i : ℚ) + joinOffset o) / (2 : ℚ) ^ q

theorem joinKnot_cast (q i : ℕ) (o : Fin 5) :
    (joinKnot q i o : ℝ) = ((i : ℝ) + (joinOffset o : ℝ)) / (2 : ℝ) ^ q := by
  have hp : (((2 : ℚ) ^ q : ℚ) : ℝ) = ((2 : ℚ) : ℝ) ^ q :=
    map_pow (Rat.castHom ℝ) (2 : ℚ) q
  simp only [joinKnot, Rat.cast_div, Rat.cast_add, Rat.cast_natCast, hp, Rat.cast_ofNat]

def JoinRatioQ (q : ℕ) (b c : ℚ) : Prop :=
  (∀ i : Fin (2 ^ q), ∀ o : Fin 5, let z := joinKnot q i o
    0 < z → z < 1 - b → c * z ≤ joinProfileQ q z) ∧
  c * (1 - b) ≤ joinProfileQ q (1 - b)

instance (q : ℕ) (b c : ℚ) : Decidable (JoinRatioQ q b c) := by
  unfold JoinRatioQ
  infer_instance

theorem joinRatio_of_check (q : ℕ) (b c : ℚ) (hc : JoinRatioQ q b c) :
    JoinRatioTests q (b : ℝ) (c : ℝ) := by
  constructor
  · intro j hj t ht hz hlim
    obtain ⟨o, ho⟩ := joinOffset_complete t ht
    have hz' : (joinKnot q j o : ℝ) = ((j : ℝ) + t) / (2 : ℝ) ^ q := by rw [joinKnot_cast, ho]
    rw [← hz'] at hz hlim ⊢
    have hp : (0 : ℚ) < joinKnot q j o := by exact_mod_cast hz
    have hl : joinKnot q j o < 1 - b := by exact_mod_cast hlim
    simpa only [Rat.cast_mul, joinProfile_cast] using
      (Rat.cast_le (K := ℝ)).mpr (hc.1 ⟨j, hj⟩ o hp hl)
  · simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, joinProfile_cast] using
      (Rat.cast_le (K := ℝ)).mpr hc.2

noncomputable def joinGrid (zs : List ℕ) (Z k : ℕ) : ℝ :=
  (zs.getD k 0 : ℝ) / (Z : ℝ)

def JoinGridQ (q N Z : ℕ) (zs : List ℕ) (h : ℚ) : Prop :=
  0 < Z ∧ zs.getD 0 0 = 0 ∧ (zs.getD N 0 : ℚ) / (Z : ℚ) = h ∧
  (∀ i : Fin N, zs.getD i 0 < zs.getD (i + 1 : ℕ) 0) ∧
  ∀ i : Fin (2 ^ q), ∀ o : Fin 5, joinKnot q i o < h →
    ∃ k : Fin (N + 1), (zs.getD k 0 : ℚ) / (Z : ℚ) = joinKnot q i o

instance (q N Z : ℕ) (zs : List ℕ) (h : ℚ) : Decidable (JoinGridQ q N Z zs h) := by
  unfold JoinGridQ
  infer_instance

def JoinGridOK (q N : ℕ) (g : ℕ → ℝ) (h : ℝ) : Prop :=
  g 0 = 0 ∧ g N = h ∧ (∀ i k, i < k → k ≤ N → g i < g k) ∧
  ∀ i < (2 : ℕ) ^ q, ∀ t : ℝ,
    (t = 0 ∨ t = 1 / 3 ∨ t = 1 / 2 ∨ t = 2 / 3 ∨ t = 1) →
    ((i : ℝ) + t) / (2 : ℝ) ^ q < h → ∃ k ≤ N, g k = ((i : ℝ) + t) / (2 : ℝ) ^ q

theorem joinGrid_of_check (q N Z : ℕ) (zs : List ℕ) (h : ℚ) (hc : JoinGridQ q N Z zs h) :
    JoinGridOK q N (joinGrid zs Z) (h : ℝ) := by
  obtain ⟨hZ, h0, hN, hAdj, hAll⟩ := hc
  refine ⟨by unfold joinGrid; rw [h0]; simp, ?_, ?_, ?_⟩
  · unfold joinGrid
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun x : ℚ => (x : ℝ)) hN
  · have step (i : ℕ) (hi : i < N) : joinGrid zs Z i < joinGrid zs Z (i + 1) := by
      apply div_lt_div_of_pos_right _ (by exact_mod_cast hZ)
      exact_mod_cast hAdj ⟨i, hi⟩
    intro i k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hik hk
      by_cases he : i = k
      · subst i
        exact step k (by omega)
      · exact (ih (by omega) (by omega)).trans (step k (by omega))
  · intro i hi t ht hlim
    obtain ⟨o, ho⟩ := joinOffset_complete t ht
    have hk : (joinKnot q i o : ℝ) = ((i : ℝ) + t) / (2 : ℝ) ^ q := by rw [joinKnot_cast, ho]
    rw [← hk] at hlim ⊢
    have hlim' : joinKnot q i o < h := by exact_mod_cast hlim
    obtain ⟨k, he⟩ := hAll ⟨i, hi⟩ o hlim'
    refine ⟨k, by have := k.isLt; omega, ?_⟩
    unfold joinGrid
    simpa only [Rat.cast_div, Rat.cast_natCast] using congrArg (fun x : ℚ => (x : ℝ)) he

end Frankl.Literature.LongAudit
