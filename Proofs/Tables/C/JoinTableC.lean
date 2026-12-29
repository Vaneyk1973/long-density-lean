import JoinDataC01
import JoinDataC02
import JoinDataC03
import JoinDataC04
import JoinDataC05
import JoinDataC06
import JoinDataC07
import JoinDataC08
import JoinDataC09
import JoinDataC10
import JoinDataC11
import JoinDataC12
import JoinDataC13
import JoinDataC14
import JoinDataC15

namespace Frankl.Literature.LongAudit

/-- The original Table C is covered once each checked range supplies its cap. -/
theorem tableC_of_caps
    (capC01 : Cap ((7 : ℝ) / 3) ((1 : ℝ) / 8) ((0 : ℝ)) ((139 : ℝ) / 1000))
    (capC02 : Cap ((7 : ℝ) / 3) ((3 : ℝ) / 16) ((3 : ℝ) / 7) ((139 : ℝ) / 1000))
    (capC03 : Cap ((7 : ℝ) / 3) ((5 : ℝ) / 24) ((8 : ℝ) / 13) ((139 : ℝ) / 1000))
    (capC04 : Cap ((7 : ℝ) / 3) ((11 : ℝ) / 48) ((2 : ℝ) / 3) ((139 : ℝ) / 1000))
    (capC05 : Cap ((7 : ℝ) / 3) ((1 : ℝ) / 4) ((2 : ℝ) / 3) ((139 : ℝ) / 1000))
    (capC06 : Cap ((7 : ℝ) / 3) ((13 : ℝ) / 48) ((2 : ℝ) / 3) ((139 : ℝ) / 1000))
    (capC07 : Cap ((7 : ℝ) / 3) ((7 : ℝ) / 24) ((27 : ℝ) / 35) ((139 : ℝ) / 1000))
    (capC08 : Cap ((7 : ℝ) / 3) ((5 : ℝ) / 16) ((15 : ℝ) / 17) ((139 : ℝ) / 1000))
    (capC09 : Cap ((7 : ℝ) / 3) ((31 : ℝ) / 96) ((10 : ℝ) / 11) ((139 : ℝ) / 1000))
    (capC10 : Cap ((7 : ℝ) / 3) ((21 : ℝ) / 64) ((62 : ℝ) / 65) ((139 : ℝ) / 1000))
    (capC11 : Cap ((7 : ℝ) / 3) ((127 : ℝ) / 384) ((42 : ℝ) / 43) ((139 : ℝ) / 1000))
    (capC12 : Cap ((7 : ℝ) / 3) ((85 : ℝ) / 256) ((254 : ℝ) / 257) ((139 : ℝ) / 1000))
    (capC13 : Cap ((7 : ℝ) / 3) ((511 : ℝ) / 1536) ((170 : ℝ) / 171) ((139 : ℝ) / 1000))
    (capC14 : Cap ((7 : ℝ) / 3) ((341 : ℝ) / 1024) ((1022 : ℝ) / 1025) ((139 : ℝ) / 1000))
    (capC15 : Cap ((7 : ℝ) / 3) ((1 : ℝ) / 3) ((682 : ℝ) / 683) ((139 : ℝ) / 1000)) :
    JoinTable ((7 : ℝ) / 3) ((1 : ℝ) / 3) ((0 : ℝ)) ((139 : ℝ) / 1000) := by
  let h (i : ℕ) : ℝ := ([((1 : ℝ) / 8), ((3 : ℝ) / 16), ((5 : ℝ) / 24), ((11 : ℝ) / 48), ((1 : ℝ) / 4), ((13 : ℝ) / 48), ((7 : ℝ) / 24), ((5 : ℝ) / 16), ((31 : ℝ) / 96), ((21 : ℝ) / 64), ((127 : ℝ) / 384), ((85 : ℝ) / 256), ((511 : ℝ) / 1536), ((341 : ℝ) / 1024), ((1 : ℝ) / 3)] : List ℝ).getD i 0
  let c (i : ℕ) : ℝ := ([((0 : ℝ)), ((3 : ℝ) / 7), ((8 : ℝ) / 13), ((2 : ℝ) / 3), ((2 : ℝ) / 3), ((2 : ℝ) / 3), ((27 : ℝ) / 35), ((15 : ℝ) / 17), ((10 : ℝ) / 11), ((62 : ℝ) / 65), ((42 : ℝ) / 43), ((254 : ℝ) / 257), ((170 : ℝ) / 171), ((1022 : ℝ) / 1025), ((682 : ℝ) / 683)] : List ℝ).getD i 0
  let q (i : ℕ) : ℕ := ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3] : List ℕ).getD i 0
  have step (i : ℕ) (hi : i < 14) : h i < h (i + 1) := by
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [h, List.getD_eq_getElem?_getD]
  refine ⟨14, h, c, q, rfl, ?_, ?_⟩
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
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC01, capC01⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC02, capC02⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC03, capC03⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC04, capC04⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC05, capC05⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC06, capC06⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC07, capC07⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC08, capC08⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC09, capC09⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC10, capC10⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC11, capC11⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC12, capC12⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC13, capC13⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC14, capC14⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioC15, capC15⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]

end Frankl.Literature.LongAudit
