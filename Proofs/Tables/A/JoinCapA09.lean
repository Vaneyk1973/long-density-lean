import DPBoundsA09
import JoinDataA09
import ScaleLeafA09_0000
import ScaleLeafA09_0019
import ScaleLeafA09_0038
import ScaleLeafA09_0057

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA09 : Cap ((4 : ℝ) / 3) ((25 : ℝ) / 96) ((101 : ℝ) / 143) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A09 ((4 : ℝ) / 3) ((101 : ℝ) / 143) ((25 : ℝ) / 96) ((67 : ℝ) / 2000) 5
    (joinGrid zsA09 192)
    real_A09_0000
    real_A09_0001
    real_A09_0002
    real_A09_0003
    real_A09_0004
    real_A09_0005
    real_A09_0006
    real_A09_0007
    real_A09_0008
    real_A09_0009
    real_A09_0010
    real_A09_0011
    real_A09_0012
    real_A09_0013
    real_A09_0014
    real_A09_0015
    real_A09_0016
    real_A09_0017
    real_A09_0018
    real_A09_0019
    real_A09_0020
    real_A09_0021
    real_A09_0022
    real_A09_0023
    real_A09_0024
    real_A09_0025
    real_A09_0026
    real_A09_0027
    real_A09_0028
    real_A09_0029
    real_A09_0030
    real_A09_0031
    real_A09_0032
    real_A09_0033
    real_A09_0034
    real_A09_0035
    real_A09_0036
    real_A09_0037
    real_A09_0038
    real_A09_0039
    real_A09_0040
    real_A09_0041
    real_A09_0042
    real_A09_0043
    real_A09_0044
    real_A09_0045
    real_A09_0046
    real_A09_0047
    real_A09_0048
    real_A09_0049
    real_A09_0050
    real_A09_0051
    real_A09_0052
    real_A09_0053
    real_A09_0054
    real_A09_0055
    real_A09_0056
    real_A09_0057
    real_A09_0058
    real_A09_0059
    real_A09_0060
    real_A09_0061
    real_A09_0062
    real_A09_0063
    real_A09_0064
    real_A09_0065
    real_A09_0066
    real_A09_0067
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA09 hTree

end Frankl.Literature.LongAudit
