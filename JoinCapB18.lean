import DPBoundsB18
import JoinDataB18
import ScaleLeafB18_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB18 : Cap ((1 : ℝ) / 3) ((5 : ℝ) / 16) ((15 : ℝ) / 17) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B18 ((1 : ℝ) / 3) ((15 : ℝ) / 17) ((5 : ℝ) / 16) ((1 : ℝ) / 100) 4
    (joinGrid zsB18 96)
    real_B18_0000
    real_B18_0001
    real_B18_0002
    real_B18_0003
    real_B18_0004
    real_B18_0005
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB18 hTree

end Frankl.Literature.LongAudit
