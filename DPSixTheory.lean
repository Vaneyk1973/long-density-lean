import DPSixScore

namespace LongReplay.Six

theorem nodup (fuel n b : ℕ) : (parts fuel n b).Nodup := by
  induction fuel generalizing n b with
  | zero => simp [parts]
  | succ fuel ih =>
    rw [parts, List.nodup_cons, List.nodup_flatMap]
    refine ⟨?_, fun j _ => (ih (n-j) j).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    · simp
    · apply (List.nodup_iff_pairwise_ne.mp (List.nodup_range' 1)).imp
      intro i j hne xs h₁ h₂
      obtain ⟨ys, _, rfl⟩ := List.mem_map.mp h₁
      obtain ⟨zs, _, h⟩ := List.mem_map.mp h₂
      exact hne (List.cons.inj h).1.symm

theorem distinct_count : (tails.map (1 :: ·)).toFinset.card = 2714 := by
  have hn : tails.Nodup := nodup 20 20 1
  rw [List.toFinset_card_of_nodup (hn.map (fun _ _ h => (List.cons.inj h).2)), List.length_map, count]

/-- Characterize the minimum even when the index interval is empty. -/
theorem ratio_spec (f : ℕ → ℕ) (k : ℕ) (x : ℚ) :
    x ≤ ratio f k ↔ x ≤ 1 ∧ ∀ z, 1 ≤ z → z ≤ 64-k → x ≤ boundary f z / z := by
  have fold (l : List ℕ) :
      x ≤ l.foldr (fun z c => min (boundary f z / z) c) (1 : ℚ) ↔
        x ≤ 1 ∧ ∀ z ∈ l, x ≤ boundary f z / z := by
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.foldr_cons, le_min_iff, ih, List.forall_mem_cons]
      exact ⟨fun ⟨a,b,c⟩ => ⟨b,a,c⟩, fun ⟨a,b,c⟩ => ⟨b,a,c⟩⟩
  rw [ratio, fold]
  apply and_congr_right'
  constructor
  · intro h z hz hz'
    exact h z (List.mem_range'.mpr ⟨z-1, by omega, by omega⟩)
  · intro h z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hz
    exact h _ (by omega) (by omega)

theorem even_bound (f : ℕ → ℕ) (js : List ℕ) (l : ℕ)
    (h : rounded f js l ≤ 2/3) (t : ℤ)
    (ht : 2 * (t : ℚ) ≤ score f (ratio f js.sum) l 0 js) :
    2 * (t : ℚ) + 4/3 * js.length ≤ 2/3 := by
  have hfloor : t ≤ (score f (ratio f js.sum) l 0 js / 2).floor := by
    rw [Rat.le_floor_iff]
    linarith
  unfold rounded at h
  linarith [Rat.intCast_le_intCast.mpr hfloor]

end LongReplay.Six
