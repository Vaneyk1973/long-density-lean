import DPMax

namespace LongReplay.GridMax

/-- An upper bound rounded up to nine places, with a witness that decreasing
the last digit would no longer bound the ordered grid objective. -/
def Ceiling (S : Set ℝ) (c : ℤ) (cap : ℝ) : Prop :=
  (∀ x ∈ S, x ≤ (c : ℝ) / 1000000000) ∧
  (∃ x ∈ S, ((c : ℝ) - 1) / 1000000000 < x) ∧
  (c : ℝ) / 1000000000 ≤ cap

theorem ceiling_of_result {S : Set ℝ} {a b c : ℤ} {cap : ℝ} (h : Result S a b)
    (hu : a * 1000000000 ≤ c * b) (hl : (c-1) * b < a * 1000000000)
    (hc : (c : ℝ) / 1000000000 ≤ cap) : Ceiling S c cap := by
  have hb : (0 : ℝ) < b := by exact_mod_cast h.1
  refine ⟨fun x hx => (h.2.2 hx).trans ?_, ⟨_, h.2.1, ?_⟩, hc⟩
  · rw [div_le_div_iff₀ hb (by norm_num)]
    exact_mod_cast hu
  · rw [div_lt_div_iff₀ (by norm_num) hb]
    exact_mod_cast hl

#print axioms ceiling_of_result
end LongReplay.GridMax
