import DPBoundsA13
import JoinDataA13
import ScaleLeafA13_0000
import ScaleLeafA13_0016
import ScaleLeafA13_0032

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA13 : Cap ((4 : ℝ) / 3) ((5 : ℝ) / 16) ((10 : ℝ) / 11) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A13 ((4 : ℝ) / 3) ((10 : ℝ) / 11) ((5 : ℝ) / 16) ((67 : ℝ) / 2000) 5
    (joinGrid zsA13 192)
    real_A13_0000
    real_A13_0001
    real_A13_0002
    real_A13_0003
    real_A13_0004
    real_A13_0005
    real_A13_0006
    real_A13_0007
    real_A13_0008
    real_A13_0009
    real_A13_0010
    real_A13_0011
    real_A13_0012
    real_A13_0013
    real_A13_0014
    real_A13_0015
    real_A13_0016
    real_A13_0017
    real_A13_0018
    real_A13_0019
    real_A13_0020
    real_A13_0021
    real_A13_0022
    real_A13_0023
    real_A13_0024
    real_A13_0025
    real_A13_0026
    real_A13_0027
    real_A13_0028
    real_A13_0029
    real_A13_0030
    real_A13_0031
    real_A13_0032
    real_A13_0033
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA13 hTree

end Frankl.Literature.LongAudit
