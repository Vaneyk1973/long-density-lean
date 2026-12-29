import JoinDataB01
import JoinDataB02
import JoinDataB03
import JoinDataB04
import JoinDataB05
import JoinDataB06
import JoinDataB07
import JoinDataB08
import JoinDataB09
import JoinDataB10
import JoinDataB11
import JoinDataB12
import JoinDataB13
import JoinDataB14
import JoinDataB15
import JoinDataB16
import JoinDataB17
import JoinDataB18
import JoinDataB19

namespace Frankl.Literature.LongAudit

/-- The original Table B is covered once each checked range supplies its cap. -/
theorem tableB_of_caps
    (capB01 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 16) ((0 : ℝ)) ((1 : ℝ) / 100))
    (capB02 : Cap ((1 : ℝ) / 3) ((3 : ℝ) / 32) ((4 : ℝ) / 15) ((1 : ℝ) / 100))
    (capB03 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 8) ((11 : ℝ) / 29) ((1 : ℝ) / 100))
    (capB04 : Cap ((1 : ℝ) / 3) ((9 : ℝ) / 64) ((3 : ℝ) / 7) ((1 : ℝ) / 100))
    (capB05 : Cap ((1 : ℝ) / 3) ((5 : ℝ) / 32) ((28 : ℝ) / 55) ((1 : ℝ) / 100))
    (capB06 : Cap ((1 : ℝ) / 3) ((11 : ℝ) / 64) ((5 : ℝ) / 9) ((1 : ℝ) / 100))
    (capB07 : Cap ((1 : ℝ) / 3) ((3 : ℝ) / 16) ((32 : ℝ) / 53) ((1 : ℝ) / 100))
    (capB08 : Cap ((1 : ℝ) / 3) ((19 : ℝ) / 96) ((8 : ℝ) / 13) ((1 : ℝ) / 100))
    (capB09 : Cap ((1 : ℝ) / 3) ((5 : ℝ) / 24) ((51 : ℝ) / 77) ((1 : ℝ) / 100))
    (capB10 : Cap ((1 : ℝ) / 3) ((7 : ℝ) / 32) ((2 : ℝ) / 3) ((1 : ℝ) / 100))
    (capB11 : Cap ((1 : ℝ) / 3) ((11 : ℝ) / 48) ((2 : ℝ) / 3) ((1 : ℝ) / 100))
    (capB12 : Cap ((1 : ℝ) / 3) ((23 : ℝ) / 96) ((2 : ℝ) / 3) ((1 : ℝ) / 100))
    (capB13 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 4) ((2 : ℝ) / 3) ((1 : ℝ) / 100))
    (capB14 : Cap ((1 : ℝ) / 3) ((49 : ℝ) / 192) ((2 : ℝ) / 3) ((1 : ℝ) / 100))
    (capB15 : Cap ((1 : ℝ) / 3) ((25 : ℝ) / 96) ((102 : ℝ) / 143) ((1 : ℝ) / 100))
    (capB16 : Cap ((1 : ℝ) / 3) ((13 : ℝ) / 48) ((53 : ℝ) / 71) ((1 : ℝ) / 100))
    (capB17 : Cap ((1 : ℝ) / 3) ((7 : ℝ) / 24) ((4 : ℝ) / 5) ((1 : ℝ) / 100))
    (capB18 : Cap ((1 : ℝ) / 3) ((5 : ℝ) / 16) ((15 : ℝ) / 17) ((1 : ℝ) / 100))
    (capB19 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((10 : ℝ) / 11) ((1 : ℝ) / 100)) :
    JoinTable ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((0 : ℝ)) ((1 : ℝ) / 100) := by
  let h (i : ℕ) : ℝ := ([((1 : ℝ) / 16), ((3 : ℝ) / 32), ((1 : ℝ) / 8), ((9 : ℝ) / 64), ((5 : ℝ) / 32), ((11 : ℝ) / 64), ((3 : ℝ) / 16), ((19 : ℝ) / 96), ((5 : ℝ) / 24), ((7 : ℝ) / 32), ((11 : ℝ) / 48), ((23 : ℝ) / 96), ((1 : ℝ) / 4), ((49 : ℝ) / 192), ((25 : ℝ) / 96), ((13 : ℝ) / 48), ((7 : ℝ) / 24), ((5 : ℝ) / 16), ((1 : ℝ) / 3)] : List ℝ).getD i 0
  let c (i : ℕ) : ℝ := ([((0 : ℝ)), ((4 : ℝ) / 15), ((11 : ℝ) / 29), ((3 : ℝ) / 7), ((28 : ℝ) / 55), ((5 : ℝ) / 9), ((32 : ℝ) / 53), ((8 : ℝ) / 13), ((51 : ℝ) / 77), ((2 : ℝ) / 3), ((2 : ℝ) / 3), ((2 : ℝ) / 3), ((2 : ℝ) / 3), ((2 : ℝ) / 3), ((102 : ℝ) / 143), ((53 : ℝ) / 71), ((4 : ℝ) / 5), ((15 : ℝ) / 17), ((10 : ℝ) / 11)] : List ℝ).getD i 0
  let q (i : ℕ) : ℕ := ([3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 5, 5, 4, 3] : List ℕ).getD i 0
  have step (i : ℕ) (hi : i < 18) : h i < h (i + 1) := by
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [h, List.getD_eq_getElem?_getD]
  refine ⟨18, h, c, q, rfl, ?_, ?_⟩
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
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB01, capB01⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB02, capB02⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB03, capB03⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB04, capB04⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB05, capB05⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB06, capB06⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB07, capB07⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB08, capB08⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB09, capB09⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB10, capB10⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB11, capB11⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB12, capB12⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB13, capB13⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB14, capB14⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB15, capB15⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB16, capB16⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB17, capB17⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB18, capB18⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]
    · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ratioB19, capB19⟩ <;> norm_num [h, c, List.getD_eq_getElem?_getD]

end Frankl.Literature.LongAudit
