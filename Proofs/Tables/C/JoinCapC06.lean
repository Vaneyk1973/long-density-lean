import DPBoundsC06
import JoinDataC06
import ScaleLeafC06_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC06 : Cap ((7 : ℝ) / 3) ((13 : ℝ) / 48) ((2 : ℝ) / 3) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C06 ((7 : ℝ) / 3) ((2 : ℝ) / 3) ((13 : ℝ) / 48) ((139 : ℝ) / 1000) 3
    (joinGrid zsC06 48)
    real_C06_0000
    real_C06_0001
    real_C06_0002
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC06 hTree

end Frankl.Literature.LongAudit
