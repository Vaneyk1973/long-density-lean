import DPBoundsC14
import JoinDataC14
import ScaleLeafC14_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC14 : Cap ((7 : ℝ) / 3) ((341 : ℝ) / 1024) ((1022 : ℝ) / 1025) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C14 ((7 : ℝ) / 3) ((1022 : ℝ) / 1025) ((341 : ℝ) / 1024) ((139 : ℝ) / 1000) 3
    (joinGrid zsC14 3072)
    real_C14_0000
    real_C14_0001
    real_C14_0002
    real_C14_0003
    real_C14_0004
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC14 hTree

end Frankl.Literature.LongAudit
