import JoinDataA01
import JoinDataA02
import JoinDataA03
import JoinDataA04
import JoinDataA05
import JoinDataA06
import JoinDataA07
import JoinDataA08
import JoinDataA09
import JoinDataA10
import JoinDataA11
import JoinDataA12
import JoinDataA13
import JoinDataA14
import JoinDataA15
import JoinDataA16

namespace Frankl.Literature.LongAudit

/-- The original Table A is covered once each checked range supplies its cap. -/
theorem tableA_of_caps
    (capA01 : Cap ((4 : ℝ) / 3) ((1 : ℝ) / 8) ((0 : ℝ)) ((67 : ℝ) / 2000))
    (capA02 : Cap ((4 : ℝ) / 3) ((3 : ℝ) / 16) ((3 : ℝ) / 7) ((67 : ℝ) / 2000))
    (capA03 : Cap ((4 : ℝ) / 3) ((5 : ℝ) / 24) ((8 : ℝ) / 13) ((67 : ℝ) / 2000))
    (capA04 : Cap ((4 : ℝ) / 3) ((11 : ℝ) / 48) ((2 : ℝ) / 3) ((67 : ℝ) / 2000))
    (capA05 : Cap ((4 : ℝ) / 3) ((1 : ℝ) / 4) ((2 : ℝ) / 3) ((67 : ℝ) / 2000))
    (capA06 : Cap ((4 : ℝ) / 3) ((193 : ℝ) / 768) ((2 : ℝ) / 3) ((67 : ℝ) / 2000))
    (capA07 : Cap ((4 : ℝ) / 3) ((97 : ℝ) / 384) ((389 : ℝ) / 575) ((67 : ℝ) / 2000))
    (capA08 : Cap ((4 : ℝ) / 3) ((49 : ℝ) / 192) ((197 : ℝ) / 287) ((67 : ℝ) / 2000))
    (capA09 : Cap ((4 : ℝ) / 3) ((25 : ℝ) / 96) ((101 : ℝ) / 143) ((67 : ℝ) / 2000))
    (capA10 : Cap ((4 : ℝ) / 3) ((13 : ℝ) / 48) ((53 : ℝ) / 71) ((67 : ℝ) / 2000))
    (capA11 : Cap ((4 : ℝ) / 3) ((7 : ℝ) / 24) ((4 : ℝ) / 5) ((67 : ℝ) / 2000))
    (capA12 : Cap ((4 : ℝ) / 3) ((29 : ℝ) / 96) ((15 : ℝ) / 17) ((67 : ℝ) / 2000))
    (capA13 : Cap ((4 : ℝ) / 3) ((5 : ℝ) / 16) ((10 : ℝ) / 11) ((67 : ℝ) / 2000))
    (capA14 : Cap ((4 : ℝ) / 3) ((61 : ℝ) / 192) ((10 : ℝ) / 11) ((67 : ℝ) / 2000))
    (capA15 : Cap ((4 : ℝ) / 3) ((31 : ℝ) / 96) ((123 : ℝ) / 131) ((67 : ℝ) / 2000))
    (capA16 : Cap ((4 : ℝ) / 3) ((1 : ℝ) / 3) ((63 : ℝ) / 65) ((67 : ℝ) / 2000)) :
    JoinTable ((4 : ℝ) / 3) ((1 : ℝ) / 3) ((0 : ℝ)) ((67 : ℝ) / 2000) := by
  let h (i : ℕ) : ℝ := ([((1 : ℝ) / 8), ((3 : ℝ) / 16), ((5 : ℝ) / 24), ((11 : ℝ) / 48), ((1 : ℝ) / 4), ((193 : ℝ) / 768), ((97 : ℝ) / 384), ((49 : ℝ) / 192), ((25 : ℝ) / 96), ((13 : ℝ) / 48), ((7 : ℝ) / 24), ((29 : ℝ) / 96), ((5 : ℝ) / 16), ((61 : ℝ) / 192), ((31 : ℝ) / 96), ((1 : ℝ) / 3)] : List ℝ).getD i 0
  let c (i : ℕ) : ℝ := ([((0 : ℝ)), ((3 : ℝ) / 7), ((8 : ℝ) / 13), ((2 : ℝ) / 3), ((2 : ℝ) / 3), ((2 : ℝ) / 3), ((389 : ℝ) / 575), ((197 : ℝ) / 287), ((101 : ℝ) / 143), ((53 : ℝ) / 71), ((4 : ℝ) / 5), ((15 : ℝ) / 17), ((10 : ℝ) / 11), ((10 : ℝ) / 11), ((123 : ℝ) / 131), ((63 : ℝ) / 65)] : List ℝ).getD i 0
  let q (i : ℕ) : ℕ := ([3, 4, 4, 4, 5, 6, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6] : List ℕ).getD i 0
  have step (i : ℕ) (hi : i < 15) : h i < h (i + 1) := by
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [h, List.getD_eq_getElem?_getD]
  refine ⟨15, h, c, q, rfl, ?_, ?_⟩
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
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA01, capA01⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA02, capA02⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA03, capA03⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA04, capA04⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA05, capA05⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA06, capA06⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA07, capA07⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA08, capA08⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA09, capA09⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA10, capA10⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA11, capA11⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA12, capA12⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA13, capA13⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA14, capA14⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA15, capA15⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioA16, capA16⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]

end Frankl.Literature.LongAudit
