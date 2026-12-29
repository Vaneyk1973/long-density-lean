import DPBoundsC08
import JoinDataC08
import ScaleLeafC08_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC08 : Cap ((7 : ℝ) / 3) ((5 : ℝ) / 16) ((15 : ℝ) / 17) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C08 ((7 : ℝ) / 3) ((15 : ℝ) / 17) ((5 : ℝ) / 16) ((139 : ℝ) / 1000) 3
    (joinGrid zsC08 48)
    real_C08_0000
    real_C08_0001
    real_C08_0002
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC08 hTree

end Frankl.Literature.LongAudit
