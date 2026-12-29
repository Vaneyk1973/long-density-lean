import DPBoundsG01
import JoinDataG01
import ScaleLeafG01_0000
import ScaleLeafG01_0013
import ScaleLeafG01_0026
import ScaleLeafG01_0039
import ScaleLeafG01_0052
import ScaleLeafG01_0065
import ScaleLeafG01_0078
import ScaleLeafG01_0091
import ScaleLeafG01_0104
import ScaleLeafG01_0117
import ScaleLeafG01_0130

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capG01 : Cap ((4 : ℝ) / 3) ((7 : ℝ) / 24) ((101 : ℝ) / 112) ((11 : ℝ) / 400) := by
  obtain ⟨tree, hTree⟩ := bounds_G01 ((4 : ℝ) / 3) ((101 : ℝ) / 112) ((7 : ℝ) / 24) ((11 : ℝ) / 400) 5
    (joinGrid zsG01 192)
    real_G01_0000
    real_G01_0001
    real_G01_0002
    real_G01_0003
    real_G01_0004
    real_G01_0005
    real_G01_0006
    real_G01_0007
    real_G01_0008
    real_G01_0009
    real_G01_0010
    real_G01_0011
    real_G01_0012
    real_G01_0013
    real_G01_0014
    real_G01_0015
    real_G01_0016
    real_G01_0017
    real_G01_0018
    real_G01_0019
    real_G01_0020
    real_G01_0021
    real_G01_0022
    real_G01_0023
    real_G01_0024
    real_G01_0025
    real_G01_0026
    real_G01_0027
    real_G01_0028
    real_G01_0029
    real_G01_0030
    real_G01_0031
    real_G01_0032
    real_G01_0033
    real_G01_0034
    real_G01_0035
    real_G01_0036
    real_G01_0037
    real_G01_0038
    real_G01_0039
    real_G01_0040
    real_G01_0041
    real_G01_0042
    real_G01_0043
    real_G01_0044
    real_G01_0045
    real_G01_0046
    real_G01_0047
    real_G01_0048
    real_G01_0049
    real_G01_0050
    real_G01_0051
    real_G01_0052
    real_G01_0053
    real_G01_0054
    real_G01_0055
    real_G01_0056
    real_G01_0057
    real_G01_0058
    real_G01_0059
    real_G01_0060
    real_G01_0061
    real_G01_0062
    real_G01_0063
    real_G01_0064
    real_G01_0065
    real_G01_0066
    real_G01_0067
    real_G01_0068
    real_G01_0069
    real_G01_0070
    real_G01_0071
    real_G01_0072
    real_G01_0073
    real_G01_0074
    real_G01_0075
    real_G01_0076
    real_G01_0077
    real_G01_0078
    real_G01_0079
    real_G01_0080
    real_G01_0081
    real_G01_0082
    real_G01_0083
    real_G01_0084
    real_G01_0085
    real_G01_0086
    real_G01_0087
    real_G01_0088
    real_G01_0089
    real_G01_0090
    real_G01_0091
    real_G01_0092
    real_G01_0093
    real_G01_0094
    real_G01_0095
    real_G01_0096
    real_G01_0097
    real_G01_0098
    real_G01_0099
    real_G01_0100
    real_G01_0101
    real_G01_0102
    real_G01_0103
    real_G01_0104
    real_G01_0105
    real_G01_0106
    real_G01_0107
    real_G01_0108
    real_G01_0109
    real_G01_0110
    real_G01_0111
    real_G01_0112
    real_G01_0113
    real_G01_0114
    real_G01_0115
    real_G01_0116
    real_G01_0117
    real_G01_0118
    real_G01_0119
    real_G01_0120
    real_G01_0121
    real_G01_0122
    real_G01_0123
    real_G01_0124
    real_G01_0125
    real_G01_0126
    real_G01_0127
    real_G01_0128
    real_G01_0129
    real_G01_0130
    real_G01_0131
    real_G01_0132
    real_G01_0133
    real_G01_0134
    real_G01_0135
    real_G01_0136
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridG01 hTree

end Frankl.Literature.LongAudit
