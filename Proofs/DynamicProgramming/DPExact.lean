import DPProof

namespace LongReplay
open LongCert

def prefixScore (m : Rows) : Nat → Nat → WithBot ℤ :=
  Nat.rec (fun _ : ℕ => (0 : WithBot ℤ))
    (fun i (prior : ℕ → WithBot ℤ) s =>
      ((Finset.range (s+1)).filter (fun j => low m i ≤ j ∧ j ≤ high m i)).sup
        (fun j => prior j + (val m i j : WithBot ℤ)))

private theorem step_le {a b : Option ℤ} {t : WithBot ℤ}
    (ha : asScore a ≤ t) (hb : asScore b ≤ t) : asScore (stepMax a b) ≤ t := by
  cases a with
  | none => exact hb
  | some a =>
    cases b with
    | none => exact ha
    | some b =>
      rcases le_total a b with h | h
      · rw [stepMax, max_eq_right h]; exact hb
      · rw [stepMax, max_eq_left h]; exact ha

theorem scan_le {xs : List (Option ℤ)} {vs : List ℤ} {lo hi k : ℕ}
    {best z : Option ℤ} {s : ℕ} (hz : (scan xs vs lo hi k best)[s]? = some z)
    {t : WithBot ℤ} (hb : asScore best ≤ t)
    (hc : ∀ j ≤ s, ∀ a v, xs[j]? = some a → vs[j]? = some v →
      asScore (cell a v lo hi (k+j)) ≤ t) : asScore z ≤ t := by
  induction s generalizing xs vs k best with
  | zero =>
    cases xs with
    | nil => simp [scan] at hz
    | cons a xs =>
      cases vs with
      | nil => simp [scan] at hz
      | cons v vs =>
        simp only [scan, List.getElem?_cons_zero, Option.some.injEq] at hz
        subst z
        exact step_le hb (hc 0 le_rfl a v rfl rfl)
  | succ s ih =>
    cases xs with
    | nil => simp [scan] at hz
    | cons a xs =>
      cases vs with
      | nil => simp [scan] at hz
      | cons v vs =>
        simp only [scan, List.getElem?_cons_succ] at hz
        refine ih hz (step_le hb (hc 0 (Nat.zero_le _) a v rfl rfl)) ?_
        intro j hj d u hd hu
        rw [show k+1+j = k+(j+1) by omega]
        exact hc (j+1) (Nat.succ_le_succ hj) d u hd hu

/-- Exact equality for every present entry, including represented bottom values.
No rectangularity or feasibility assumptions are required. -/
theorem prefix_exact (m : Rows) (w i s : ℕ) (z : Option ℤ) (hi : i ≤ m.length)
    (hz : (runRows (firstRow w) (m.take i))[s]? = some z) :
    prefixScore m i s = asScore z := by
  induction i generalizing s z with
  | zero =>
    simp [runRows, firstRow, List.getElem?_replicate] at hz
    rw [← hz.2]
    simp [prefixScore, asScore]
  | succ i ih =>
    have hlt : i < m.length := hi
    rw [List.take_succ_eq_append_getElem hlt, runRows, List.foldl_append,
        List.foldl_cons, List.foldl_nil] at hz
    have hr : m.getD i (0,0,[]) = m[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    have transition (j : ℕ) (a : Option ℤ) (v : ℤ)
        (ha : (runRows (firstRow w) (m.take i))[j]? = some a)
        (hv : m[i].2.2[j]? = some v) (hj : low m i ≤ j ∧ j ≤ high m i) :
        asScore (cell a v m[i].1 m[i].2.1 (0+j)) =
          prefixScore m i j + (val m i j : WithBot ℤ) := by
      simp only [low, high, hr] at hj
      have he : val m i j = v := by
        rw [val, hr, List.getD_eq_getElem?_getD, hv]; rfl
      rw [he, ih j a hlt.le ha, Nat.zero_add, cell, ite_eq_left hj]
      cases a <;> simp [asScore, WithBot.coe_add]
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      obtain ⟨hj, hbounds⟩ := Finset.mem_filter.mp hj
      obtain ⟨a,v,ha,hv,hc⟩ := (scan_bounds _ _ _ _ _ _ _ _ hz).2 j
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      exact (transition j a v ha hv hbounds).symm.le.trans hc
    · apply scan_le hz bot_le
      intro j hj a v ha hv
      by_cases h : low m i ≤ j ∧ j ≤ high m i
      · rw [transition j a v ha hv h]
        exact Finset.le_sup (f := fun k => prefixScore m i k + (val m i k : WithBot ℤ))
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), h⟩)
      · simp only [low, high, hr] at h
        simp [cell, h, asScore]

theorem dp_exact (m : Rows) (w : ℕ) (v o s a b : ℤ)
    (h : Verified m w v o s a b) : prefixScore m m.length (w-1) = ↑v :=
  prefix_exact m w m.length (w-1) (some v) le_rfl (by rw [List.take_length]; exact h.1)

#print axioms dp_exact
end LongReplay
