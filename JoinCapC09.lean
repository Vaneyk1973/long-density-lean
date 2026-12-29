import DPBoundsC09
import JoinDataC09
import ScaleLeafC09_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC09 : Cap ((7 : ℝ) / 3) ((31 : ℝ) / 96) ((10 : ℝ) / 11) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C09 ((7 : ℝ) / 3) ((10 : ℝ) / 11) ((31 : ℝ) / 96) ((139 : ℝ) / 1000) 3
    (joinGrid zsC09 96)
    real_C09_0000
    real_C09_0001
    real_C09_0002
    real_C09_0003
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC09 hTree

end Frankl.Literature.LongAudit
