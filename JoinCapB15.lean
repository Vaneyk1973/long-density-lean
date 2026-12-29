import DPBoundsB15
import JoinDataB15
import ScaleLeafB15_0000
import ScaleLeafB15_0005
import ScaleLeafB15_0010
import ScaleLeafB15_0015
import ScaleLeafB15_0020
import ScaleLeafB15_0025
import ScaleLeafB15_0030
import ScaleLeafB15_0035
import ScaleLeafB15_0040
import ScaleLeafB15_0045
import ScaleLeafB15_0050
import ScaleLeafB15_0055
import ScaleLeafB15_0060
import ScaleLeafB15_0065
import ScaleLeafB15_0070
import ScaleLeafB15_0075
import ScaleLeafB15_0080

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB15 : Cap ((1 : ℝ) / 3) ((25 : ℝ) / 96) ((102 : ℝ) / 143) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B15 ((1 : ℝ) / 3) ((102 : ℝ) / 143) ((25 : ℝ) / 96) ((1 : ℝ) / 100) 6
    (joinGrid zsB15 384)
    real_B15_0000
    real_B15_0001
    real_B15_0002
    real_B15_0003
    real_B15_0004
    real_B15_0005
    real_B15_0006
    real_B15_0007
    real_B15_0008
    real_B15_0009
    real_B15_0010
    real_B15_0011
    real_B15_0012
    real_B15_0013
    real_B15_0014
    real_B15_0015
    real_B15_0016
    real_B15_0017
    real_B15_0018
    real_B15_0019
    real_B15_0020
    real_B15_0021
    real_B15_0022
    real_B15_0023
    real_B15_0024
    real_B15_0025
    real_B15_0026
    real_B15_0027
    real_B15_0028
    real_B15_0029
    real_B15_0030
    real_B15_0031
    real_B15_0032
    real_B15_0033
    real_B15_0034
    real_B15_0035
    real_B15_0036
    real_B15_0037
    real_B15_0038
    real_B15_0039
    real_B15_0040
    real_B15_0041
    real_B15_0042
    real_B15_0043
    real_B15_0044
    real_B15_0045
    real_B15_0046
    real_B15_0047
    real_B15_0048
    real_B15_0049
    real_B15_0050
    real_B15_0051
    real_B15_0052
    real_B15_0053
    real_B15_0054
    real_B15_0055
    real_B15_0056
    real_B15_0057
    real_B15_0058
    real_B15_0059
    real_B15_0060
    real_B15_0061
    real_B15_0062
    real_B15_0063
    real_B15_0064
    real_B15_0065
    real_B15_0066
    real_B15_0067
    real_B15_0068
    real_B15_0069
    real_B15_0070
    real_B15_0071
    real_B15_0072
    real_B15_0073
    real_B15_0074
    real_B15_0075
    real_B15_0076
    real_B15_0077
    real_B15_0078
    real_B15_0079
    real_B15_0080
    real_B15_0081
    real_B15_0082
    real_B15_0083
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB15 hTree

end Frankl.Literature.LongAudit
