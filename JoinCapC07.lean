import DPBoundsC07
import JoinDataC07
import ScaleLeafC07_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC07 : Cap ((7 : ℝ) / 3) ((7 : ℝ) / 24) ((27 : ℝ) / 35) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C07 ((7 : ℝ) / 3) ((27 : ℝ) / 35) ((7 : ℝ) / 24) ((139 : ℝ) / 1000) 3
    (joinGrid zsC07 48)
    real_C07_0000
    real_C07_0001
    real_C07_0002
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC07 hTree

end Frankl.Literature.LongAudit
