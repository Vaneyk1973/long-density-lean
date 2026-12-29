import DPExact
open Finset
namespace LongReplay

def Allowed (m : Rows) (i s : ℕ) (k : ℕ → ℕ) : Prop :=
  (∀ j < i, low m j ≤ k j ∧ k j ≤ high m j ∧ k j ≤ s) ∧
  ∀ a b, a ≤ b → b < i → k a ≤ k b

/-- Recover a maximizing sequence from any finite prefix value. -/
theorem prefix_attained (m : Rows) (i s : ℕ) (z : ℤ)
    (h : prefixScore m i s = ↑z) :
    ∃ k, Allowed m i s k ∧ ∑ j ∈ range i, val m j (k j) = z := by
  induction i generalizing s z with
  | zero =>
    have hz : (0 : ℤ) = z := WithBot.coe_eq_coe.mp h
    exact ⟨fun _ => 0, ⟨fun j hj => by omega, fun a b ha hb => by omega⟩, by simpa using hz⟩
  | succ i ih =>
    let cols := (range (s+1)).filter (fun j => low m i ≤ j ∧ j ≤ high m i)
    let f := fun j => prefixScore m i j + (val m i j : WithBot ℤ)
    change cols.sup f = ↑z at h
    have hn : cols.Nonempty := by
      by_contra he
      rw [not_nonempty_iff_eq_empty.mp he, sup_empty] at h
      exact WithBot.bot_ne_coe h
    obtain ⟨j,hj,hf⟩ := exists_mem_eq_sup cols hn f
    obtain ⟨hr,hl,hu⟩ := mem_filter.mp hj
    have hs := Nat.le_of_lt_succ (mem_range.mp hr)
    obtain ⟨v,u,hv,he,hz⟩ := WithBot.add_eq_coe.mp (hf.symm.trans h)
    have hu' : u = val m i j := WithBot.coe_eq_coe.mp he
    obtain ⟨k,⟨hk,ho⟩,hsum⟩ := ih j v hv.symm
    let k' := Function.update k i j
    have old (a : ℕ) (ha : a < i) : k' a = k a := Function.update_of_ne ha.ne _ _
    have last : k' i = j := Function.update_self _ _ _
    refine ⟨k', ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ha) with ha | rfl
      · rw [old a ha]
        obtain ⟨hl,hu,hj⟩ := hk a ha
        exact ⟨hl,hu,hj.trans hs⟩
      · rw [last]; exact ⟨hl,hu,hs⟩
    · intro a b hab hb
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb | rfl
      · rw [old a (hab.trans_lt hb), old b hb]
        exact ho a b hab hb
      · rcases lt_or_eq_of_le hab with ha | rfl
        · rw [old a ha, last]; exact (hk a ha).2.2
        · exact le_rfl
    · rw [sum_range_succ, last, ← hu', ← hz, ← hsum]
      exact congrArg (· + u) (sum_congr rfl fun a ha => by rw [old a (mem_range.mp ha)])

end LongReplay
