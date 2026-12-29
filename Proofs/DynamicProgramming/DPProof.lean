import DPScan

namespace LongReplay
open LongCert

private def score (m : Rows) : Nat → Nat → WithBot ℤ :=
  Nat.rec (fun _ : ℕ => (0 : WithBot ℤ))
    (fun i (prior : ℕ → WithBot ℤ) s =>
      ((Finset.range (s+1)).filter (fun j => low m i ≤ j ∧ j ≤ high m i)).sup
        (fun j => prior j + (val m i j : WithBot ℤ)))

private theorem rows_bound (m : Rows) (w i : Nat) (hi : i ≤ m.length)
    (s : Nat) (z : Option Int)
    (hz : (runRows (firstRow w) (m.take i))[s]? = some z) :
    score m i s ≤ asScore z := by
  induction i generalizing s z with
  | zero =>
    simp [runRows, firstRow, List.getElem?_replicate] at hz
    rw [← hz.2]
    simp [score, asScore]
  | succ i ih =>
    have hlt : i < m.length := hi
    rw [List.take_succ_eq_append_getElem hlt, runRows, List.foldl_append,
        List.foldl_cons, List.foldl_nil] at hz
    apply Finset.sup_le
    intro j hj
    obtain ⟨hj, hbounds⟩ := Finset.mem_filter.mp hj
    obtain ⟨a, v, ha, hv, hc⟩ := (scan_bounds _ _ _ _ _ _ _ _ hz).2 j
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    have hr : m.getD i (0,0,[]) = m[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    simp only [low, high, hr] at hbounds
    have he : val m i j = v := by
      rw [val, hr, List.getD_eq_getElem?_getD, hv]; rfl
    rw [he]
    refine (add_le_add_left (ih hlt.le j a ha) _).trans ?_
    rw [Nat.zero_add, cell, ite_eq_left hbounds] at hc
    cases a
    · simp [asScore]
    · simpa [asScore, WithBot.coe_add] using hc

theorem dp_sound (m : Rows) (w : Nat) (v o s a b : Int) (hw : 0 < w)
    (h : Verified m w v o s a b) : PrefixOK m w v := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  exact rows_bound m (w+1) m.length le_rfl w (some v) (by rw [List.take_length]; exact h.1)

end LongReplay
