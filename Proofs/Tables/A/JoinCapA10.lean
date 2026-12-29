import DPBoundsA10
import JoinDataA10
import ScaleLeafA10_0000
import ScaleLeafA10_0018
import ScaleLeafA10_0036

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA10 : Cap ((4 : ℝ) / 3) ((13 : ℝ) / 48) ((53 : ℝ) / 71) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A10 ((4 : ℝ) / 3) ((53 : ℝ) / 71) ((13 : ℝ) / 48) ((67 : ℝ) / 2000) 5
    (joinGrid zsA10 192)
    real_A10_0000
    real_A10_0001
    real_A10_0002
    real_A10_0003
    real_A10_0004
    real_A10_0005
    real_A10_0006
    real_A10_0007
    real_A10_0008
    real_A10_0009
    real_A10_0010
    real_A10_0011
    real_A10_0012
    real_A10_0013
    real_A10_0014
    real_A10_0015
    real_A10_0016
    real_A10_0017
    real_A10_0018
    real_A10_0019
    real_A10_0020
    real_A10_0021
    real_A10_0022
    real_A10_0023
    real_A10_0024
    real_A10_0025
    real_A10_0026
    real_A10_0027
    real_A10_0028
    real_A10_0029
    real_A10_0030
    real_A10_0031
    real_A10_0032
    real_A10_0033
    real_A10_0034
    real_A10_0035
    real_A10_0036
    real_A10_0037
    real_A10_0038
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA10 hTree

end Frankl.Literature.LongAudit
