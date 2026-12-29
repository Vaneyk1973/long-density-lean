import DPBoundsD01
import JoinDataD01
import ScaleLeafD01_0000
import ScaleLeafD01_0016

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capD01 : Cap ((1 : ℝ) / 3) ((5 : ℝ) / 16) ((15 : ℝ) / 17) ((7 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_D01 ((1 : ℝ) / 3) ((15 : ℝ) / 17) ((5 : ℝ) / 16) ((7 : ℝ) / 1000) 5
    (joinGrid zsD01 192)
    real_D01_0000
    real_D01_0001
    real_D01_0002
    real_D01_0003
    real_D01_0004
    real_D01_0005
    real_D01_0006
    real_D01_0007
    real_D01_0008
    real_D01_0009
    real_D01_0010
    real_D01_0011
    real_D01_0012
    real_D01_0013
    real_D01_0014
    real_D01_0015
    real_D01_0016
    real_D01_0017
    real_D01_0018
    real_D01_0019
    real_D01_0020
    real_D01_0021
    real_D01_0022
    real_D01_0023
    real_D01_0024
    real_D01_0025
    real_D01_0026
    real_D01_0027
    real_D01_0028
    real_D01_0029
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridD01 hTree

end Frankl.Literature.LongAudit
