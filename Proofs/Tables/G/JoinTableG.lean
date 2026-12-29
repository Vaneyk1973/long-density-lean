import JoinDataG01

namespace Frankl.Literature.LongAudit

/-- The original Table G is covered once each checked range supplies its cap. -/
theorem tableG_of_caps
    (capG01 : Cap ((4 : ℝ) / 3) ((7 : ℝ) / 24) ((101 : ℝ) / 112) ((11 : ℝ) / 400)) :
    JoinTable ((4 : ℝ) / 3) ((7 : ℝ) / 24) ((3 : ℝ) / 10) ((11 : ℝ) / 400) := by
  let h (i : ℕ) : ℝ := ([((7 : ℝ) / 24)] : List ℝ).getD i 0
  let c (i : ℕ) : ℝ := ([((101 : ℝ) / 112)] : List ℝ).getD i 0
  let q (i : ℕ) : ℕ := ([5] : List ℕ).getD i 0
  have step (i : ℕ) (hi : i < 0) : h i < h (i + 1) := by
    omega
  refine ⟨0, h, c, q, rfl, ?_, ?_⟩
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
    have choices : i = 0 := by omega
    rcases choices with rfl
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioG01, capG01⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]

end Frankl.Literature.LongAudit
