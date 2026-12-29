import DPBoundsB16
import JoinDataB16
import ScaleLeafB16_0000
import ScaleLeafB16_0018
import ScaleLeafB16_0036
import ScaleLeafB16_0054

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB16 : Cap ((1 : ℝ) / 3) ((13 : ℝ) / 48) ((53 : ℝ) / 71) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B16 ((1 : ℝ) / 3) ((53 : ℝ) / 71) ((13 : ℝ) / 48) ((1 : ℝ) / 100) 5
    (joinGrid zsB16 192)
    real_B16_0000
    real_B16_0001
    real_B16_0002
    real_B16_0003
    real_B16_0004
    real_B16_0005
    real_B16_0006
    real_B16_0007
    real_B16_0008
    real_B16_0009
    real_B16_0010
    real_B16_0011
    real_B16_0012
    real_B16_0013
    real_B16_0014
    real_B16_0015
    real_B16_0016
    real_B16_0017
    real_B16_0018
    real_B16_0019
    real_B16_0020
    real_B16_0021
    real_B16_0022
    real_B16_0023
    real_B16_0024
    real_B16_0025
    real_B16_0026
    real_B16_0027
    real_B16_0028
    real_B16_0029
    real_B16_0030
    real_B16_0031
    real_B16_0032
    real_B16_0033
    real_B16_0034
    real_B16_0035
    real_B16_0036
    real_B16_0037
    real_B16_0038
    real_B16_0039
    real_B16_0040
    real_B16_0041
    real_B16_0042
    real_B16_0043
    real_B16_0044
    real_B16_0045
    real_B16_0046
    real_B16_0047
    real_B16_0048
    real_B16_0049
    real_B16_0050
    real_B16_0051
    real_B16_0052
    real_B16_0053
    real_B16_0054
    real_B16_0055
    real_B16_0056
    real_B16_0057
    real_B16_0058
    real_B16_0059
    real_B16_0060
    real_B16_0061
    real_B16_0062
    real_B16_0063
    real_B16_0064
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB16 hTree

end Frankl.Literature.LongAudit
