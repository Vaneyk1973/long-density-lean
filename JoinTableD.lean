import JoinDataD01
import JoinDataD02

namespace Frankl.Literature.LongAudit

/-- The original Table D is covered once each checked range supplies its cap. -/
theorem tableD_of_caps
    (capD01 : Cap ((1 : ℝ) / 3) ((5 : ℝ) / 16) ((15 : ℝ) / 17) ((7 : ℝ) / 1000))
    (capD02 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((10 : ℝ) / 11) ((7 : ℝ) / 1000)) :
    JoinTable ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((7 : ℝ) / 24) ((7 : ℝ) / 1000) := by
  let h (i : ℕ) : ℝ := ([((5 : ℝ) / 16), ((1 : ℝ) / 3)] : List ℝ).getD i 0
  let c (i : ℕ) : ℝ := ([((15 : ℝ) / 17), ((10 : ℝ) / 11)] : List ℝ).getD i 0
  let q (i : ℕ) : ℕ := ([5, 5] : List ℕ).getD i 0
  have step (i : ℕ) (hi : i < 1) : h i < h (i + 1) := by
    have choices : i = 0 := by omega
    rcases choices with rfl <;> norm_num [h, List.getD_eq_getElem?_getD]
  refine ⟨1, h, c, q, rfl, ?_, ?_⟩
  · intro i j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hij hj
      by_cases he : i = j
      · subst i
        exact step j (by omega)
      · exact (ih (by omega) (by omega)).trans (step j (by omega))
  · intro i hi
    have choices : i = 0 ∨ i = 1 := by omega
    rcases choices with rfl | rfl
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioD01, capD01⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioD02, capD02⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]

end Frankl.Literature.LongAudit
