import DPBoundsB03
import JoinDataB03
import ScaleLeafB03_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB03 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 8) ((11 : ℝ) / 29) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B03 ((1 : ℝ) / 3) ((11 : ℝ) / 29) ((1 : ℝ) / 8) ((1 : ℝ) / 100) 5
    (joinGrid zsB03 192)
    real_B03_0000
    real_B03_0001
    real_B03_0002
    real_B03_0003
    real_B03_0004
    real_B03_0005
    real_B03_0006
    real_B03_0007
    real_B03_0008
    real_B03_0009
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB03 hTree

end Frankl.Literature.LongAudit
