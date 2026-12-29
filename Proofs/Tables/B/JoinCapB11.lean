import DPBoundsB11
import JoinDataB11
import ScaleLeafB11_0000
import ScaleLeafB11_0016

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB11 : Cap ((1 : ℝ) / 3) ((11 : ℝ) / 48) ((2 : ℝ) / 3) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B11 ((1 : ℝ) / 3) ((2 : ℝ) / 3) ((11 : ℝ) / 48) ((1 : ℝ) / 100) 5
    (joinGrid zsB11 192)
    real_B11_0000
    real_B11_0001
    real_B11_0002
    real_B11_0003
    real_B11_0004
    real_B11_0005
    real_B11_0006
    real_B11_0007
    real_B11_0008
    real_B11_0009
    real_B11_0010
    real_B11_0011
    real_B11_0012
    real_B11_0013
    real_B11_0014
    real_B11_0015
    real_B11_0016
    real_B11_0017
    real_B11_0018
    real_B11_0019
    real_B11_0020
    real_B11_0021
    real_B11_0022
    real_B11_0023
    real_B11_0024
    real_B11_0025
    real_B11_0026
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB11 hTree

end Frankl.Literature.LongAudit
