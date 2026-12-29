import DPBoundsB19
import JoinDataB19
import ScaleLeafB19_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB19 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((10 : ℝ) / 11) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B19 ((1 : ℝ) / 3) ((10 : ℝ) / 11) ((1 : ℝ) / 3) ((1 : ℝ) / 100) 3
    (joinGrid zsB19 48)
    real_B19_0000
    real_B19_0001
    real_B19_0002
    real_B19_0003
    real_B19_0004
    real_B19_0005
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB19 hTree

end Frankl.Literature.LongAudit
