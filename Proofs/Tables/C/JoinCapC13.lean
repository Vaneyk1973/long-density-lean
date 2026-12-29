import DPBoundsC13
import JoinDataC13
import ScaleLeafC13_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC13 : Cap ((7 : ℝ) / 3) ((511 : ℝ) / 1536) ((170 : ℝ) / 171) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C13 ((7 : ℝ) / 3) ((170 : ℝ) / 171) ((511 : ℝ) / 1536) ((139 : ℝ) / 1000) 3
    (joinGrid zsC13 1536)
    real_C13_0000
    real_C13_0001
    real_C13_0002
    real_C13_0003
    real_C13_0004
    real_C13_0005
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC13 hTree

end Frankl.Literature.LongAudit
