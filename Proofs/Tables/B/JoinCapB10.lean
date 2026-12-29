import DPBoundsB10
import JoinDataB10
import ScaleLeafB10_0000
import ScaleLeafB10_0022

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB10 : Cap ((1 : ℝ) / 3) ((7 : ℝ) / 32) ((2 : ℝ) / 3) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B10 ((1 : ℝ) / 3) ((2 : ℝ) / 3) ((7 : ℝ) / 32) ((1 : ℝ) / 100) 5
    (joinGrid zsB10 192)
    real_B10_0000
    real_B10_0001
    real_B10_0002
    real_B10_0003
    real_B10_0004
    real_B10_0005
    real_B10_0006
    real_B10_0007
    real_B10_0008
    real_B10_0009
    real_B10_0010
    real_B10_0011
    real_B10_0012
    real_B10_0013
    real_B10_0014
    real_B10_0015
    real_B10_0016
    real_B10_0017
    real_B10_0018
    real_B10_0019
    real_B10_0020
    real_B10_0021
    real_B10_0022
    real_B10_0023
    real_B10_0024
    real_B10_0025
    real_B10_0026
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB10 hTree

end Frankl.Literature.LongAudit
