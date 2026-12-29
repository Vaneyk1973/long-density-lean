import DPBoundsB07
import JoinDataB07
import ScaleLeafB07_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB07 : Cap ((1 : ℝ) / 3) ((3 : ℝ) / 16) ((32 : ℝ) / 53) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B07 ((1 : ℝ) / 3) ((32 : ℝ) / 53) ((3 : ℝ) / 16) ((1 : ℝ) / 100) 5
    (joinGrid zsB07 192)
    real_B07_0000
    real_B07_0001
    real_B07_0002
    real_B07_0003
    real_B07_0004
    real_B07_0005
    real_B07_0006
    real_B07_0007
    real_B07_0008
    real_B07_0009
    real_B07_0010
    real_B07_0011
    real_B07_0012
    real_B07_0013
    real_B07_0014
    real_B07_0015
    real_B07_0016
    real_B07_0017
    real_B07_0018
    real_B07_0019
    real_B07_0020
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB07 hTree

end Frankl.Literature.LongAudit
