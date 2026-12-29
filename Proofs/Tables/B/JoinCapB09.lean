import DPBoundsB09
import JoinDataB09
import ScaleLeafB09_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB09 : Cap ((1 : ℝ) / 3) ((5 : ℝ) / 24) ((51 : ℝ) / 77) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B09 ((1 : ℝ) / 3) ((51 : ℝ) / 77) ((5 : ℝ) / 24) ((1 : ℝ) / 100) 5
    (joinGrid zsB09 192)
    real_B09_0000
    real_B09_0001
    real_B09_0002
    real_B09_0003
    real_B09_0004
    real_B09_0005
    real_B09_0006
    real_B09_0007
    real_B09_0008
    real_B09_0009
    real_B09_0010
    real_B09_0011
    real_B09_0012
    real_B09_0013
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB09 hTree

end Frankl.Literature.LongAudit
