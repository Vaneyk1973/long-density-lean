import DPBoundsC10
import JoinDataC10
import ScaleLeafC10_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC10 : Cap ((7 : ℝ) / 3) ((21 : ℝ) / 64) ((62 : ℝ) / 65) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C10 ((7 : ℝ) / 3) ((62 : ℝ) / 65) ((21 : ℝ) / 64) ((139 : ℝ) / 1000) 3
    (joinGrid zsC10 192)
    real_C10_0000
    real_C10_0001
    real_C10_0002
    real_C10_0003
    real_C10_0004
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC10 hTree

end Frankl.Literature.LongAudit
