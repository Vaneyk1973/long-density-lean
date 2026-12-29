import JoinDataE01
import JoinDataE02
import JoinDataE03
import JoinDataE04
import JoinDataE05

namespace Frankl.Literature.LongAudit

/-- The original Table E is covered once each checked range supplies its cap. -/
theorem tableE_of_caps
    (capE01 : Cap ((7 : ℝ) / 3) ((3 : ℝ) / 20) ((0 : ℝ)) ((63 : ℝ) / 500))
    (capE02 : Cap ((7 : ℝ) / 3) ((9 : ℝ) / 40) ((9 : ℝ) / 17) ((63 : ℝ) / 500))
    (capE03 : Cap ((7 : ℝ) / 3) ((21 : ℝ) / 80) ((2 : ℝ) / 3) ((63 : ℝ) / 500))
    (capE04 : Cap ((7 : ℝ) / 3) ((9 : ℝ) / 32) ((43 : ℝ) / 59) ((63 : ℝ) / 500))
    (capE05 : Cap ((7 : ℝ) / 3) ((3 : ℝ) / 10) ((19 : ℝ) / 23) ((63 : ℝ) / 500)) :
    JoinTable ((7 : ℝ) / 3) ((3 : ℝ) / 10) ((0 : ℝ)) ((63 : ℝ) / 500) := by
  let h (i : ℕ) : ℝ := ([((3 : ℝ) / 20), ((9 : ℝ) / 40), ((21 : ℝ) / 80), ((9 : ℝ) / 32), ((3 : ℝ) / 10)] : List ℝ).getD i 0
  let c (i : ℕ) : ℝ := ([((0 : ℝ)), ((9 : ℝ) / 17), ((2 : ℝ) / 3), ((43 : ℝ) / 59), ((19 : ℝ) / 23)] : List ℝ).getD i 0
  let q (i : ℕ) : ℕ := ([3, 3, 3, 3, 5] : List ℕ).getD i 0
  have step (i : ℕ) (hi : i < 4) : h i < h (i + 1) := by
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases choices with rfl | rfl | rfl | rfl <;> norm_num [h, List.getD_eq_getElem?_getD]
  refine ⟨4, h, c, q, rfl, ?_, ?_⟩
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
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioE01, capE01⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioE02, capE02⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioE03, capE03⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioE04, capE04⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioE05, capE05⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]

end Frankl.Literature.LongAudit
