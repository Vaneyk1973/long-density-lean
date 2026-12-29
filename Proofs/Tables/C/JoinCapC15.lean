import DPBoundsC15
import JoinDataC15
import ScaleLeafC15_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC15 : Cap ((7 : ℝ) / 3) ((1 : ℝ) / 3) ((682 : ℝ) / 683) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C15 ((7 : ℝ) / 3) ((682 : ℝ) / 683) ((1 : ℝ) / 3) ((139 : ℝ) / 1000) 3
    (joinGrid zsC15 48)
    real_C15_0000
    real_C15_0001
    real_C15_0002
    real_C15_0003
    real_C15_0004
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC15 hTree

end Frankl.Literature.LongAudit
