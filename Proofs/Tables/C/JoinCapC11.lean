import DPBoundsC11
import JoinDataC11
import ScaleLeafC11_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC11 : Cap ((7 : ℝ) / 3) ((127 : ℝ) / 384) ((42 : ℝ) / 43) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C11 ((7 : ℝ) / 3) ((42 : ℝ) / 43) ((127 : ℝ) / 384) ((139 : ℝ) / 1000) 3
    (joinGrid zsC11 384)
    real_C11_0000
    real_C11_0001
    real_C11_0002
    real_C11_0003
    real_C11_0004
    real_C11_0005
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC11 hTree

end Frankl.Literature.LongAudit
