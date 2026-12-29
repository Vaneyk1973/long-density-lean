import DPBoundsB08
import JoinDataB08
import ScaleLeafB08_0000
import ScaleLeafB08_0019

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB08 : Cap ((1 : ℝ) / 3) ((19 : ℝ) / 96) ((8 : ℝ) / 13) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B08 ((1 : ℝ) / 3) ((8 : ℝ) / 13) ((19 : ℝ) / 96) ((1 : ℝ) / 100) 5
    (joinGrid zsB08 192)
    real_B08_0000
    real_B08_0001
    real_B08_0002
    real_B08_0003
    real_B08_0004
    real_B08_0005
    real_B08_0006
    real_B08_0007
    real_B08_0008
    real_B08_0009
    real_B08_0010
    real_B08_0011
    real_B08_0012
    real_B08_0013
    real_B08_0014
    real_B08_0015
    real_B08_0016
    real_B08_0017
    real_B08_0018
    real_B08_0019
    real_B08_0020
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB08 hTree

end Frankl.Literature.LongAudit
