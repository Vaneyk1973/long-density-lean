import DPBoundsA15
import JoinDataA15
import ScaleLeafA15_0000
import ScaleLeafA15_0015
import ScaleLeafA15_0030

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA15 : Cap ((4 : ℝ) / 3) ((31 : ℝ) / 96) ((123 : ℝ) / 131) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A15 ((4 : ℝ) / 3) ((123 : ℝ) / 131) ((31 : ℝ) / 96) ((67 : ℝ) / 2000) 5
    (joinGrid zsA15 192)
    real_A15_0000
    real_A15_0001
    real_A15_0002
    real_A15_0003
    real_A15_0004
    real_A15_0005
    real_A15_0006
    real_A15_0007
    real_A15_0008
    real_A15_0009
    real_A15_0010
    real_A15_0011
    real_A15_0012
    real_A15_0013
    real_A15_0014
    real_A15_0015
    real_A15_0016
    real_A15_0017
    real_A15_0018
    real_A15_0019
    real_A15_0020
    real_A15_0021
    real_A15_0022
    real_A15_0023
    real_A15_0024
    real_A15_0025
    real_A15_0026
    real_A15_0027
    real_A15_0028
    real_A15_0029
    real_A15_0030
    real_A15_0031
    real_A15_0032
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA15 hTree

end Frankl.Literature.LongAudit
