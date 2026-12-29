import DPBoundsE01
import JoinDataE01
import ScaleLeafE01_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capE01 : Cap ((7 : ℝ) / 3) ((3 : ℝ) / 20) ((0 : ℝ)) ((63 : ℝ) / 500) := by
  obtain ⟨tree, hTree⟩ := bounds_E01 ((7 : ℝ) / 3) ((0 : ℝ)) ((3 : ℝ) / 20) ((63 : ℝ) / 500) 3
    (joinGrid zsE01 240)
    real_E01_0000
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridE01 hTree

end Frankl.Literature.LongAudit
