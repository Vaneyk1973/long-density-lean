import DPBoundsB12
import JoinDataB12
import ScaleLeafB12_0000
import ScaleLeafB12_0006
import ScaleLeafB12_0012
import ScaleLeafB12_0018
import ScaleLeafB12_0024
import ScaleLeafB12_0030
import ScaleLeafB12_0036
import ScaleLeafB12_0042
import ScaleLeafB12_0048
import ScaleLeafB12_0054
import ScaleLeafB12_0060
import ScaleLeafB12_0066
import ScaleLeafB12_0072
import ScaleLeafB12_0078
import ScaleLeafB12_0084
import ScaleLeafB12_0090
import ScaleLeafB12_0096
import ScaleLeafB12_0102
import ScaleLeafB12_0108
import ScaleLeafB12_0114
import ScaleLeafB12_0120
import ScaleLeafB12_0126
import ScaleLeafB12_0132
import ScaleLeafB12_0138
import ScaleLeafB12_0144
import ScaleLeafB12_0150
import ScaleLeafB12_0156
import ScaleLeafB12_0162

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB12 : Cap ((1 : ℝ) / 3) ((23 : ℝ) / 96) ((2 : ℝ) / 3) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B12 ((1 : ℝ) / 3) ((2 : ℝ) / 3) ((23 : ℝ) / 96) ((1 : ℝ) / 100) 6
    (joinGrid zsB12 384)
    real_B12_0000
    real_B12_0001
    real_B12_0002
    real_B12_0003
    real_B12_0004
    real_B12_0005
    real_B12_0006
    real_B12_0007
    real_B12_0008
    real_B12_0009
    real_B12_0010
    real_B12_0011
    real_B12_0012
    real_B12_0013
    real_B12_0014
    real_B12_0015
    real_B12_0016
    real_B12_0017
    real_B12_0018
    real_B12_0019
    real_B12_0020
    real_B12_0021
    real_B12_0022
    real_B12_0023
    real_B12_0024
    real_B12_0025
    real_B12_0026
    real_B12_0027
    real_B12_0028
    real_B12_0029
    real_B12_0030
    real_B12_0031
    real_B12_0032
    real_B12_0033
    real_B12_0034
    real_B12_0035
    real_B12_0036
    real_B12_0037
    real_B12_0038
    real_B12_0039
    real_B12_0040
    real_B12_0041
    real_B12_0042
    real_B12_0043
    real_B12_0044
    real_B12_0045
    real_B12_0046
    real_B12_0047
    real_B12_0048
    real_B12_0049
    real_B12_0050
    real_B12_0051
    real_B12_0052
    real_B12_0053
    real_B12_0054
    real_B12_0055
    real_B12_0056
    real_B12_0057
    real_B12_0058
    real_B12_0059
    real_B12_0060
    real_B12_0061
    real_B12_0062
    real_B12_0063
    real_B12_0064
    real_B12_0065
    real_B12_0066
    real_B12_0067
    real_B12_0068
    real_B12_0069
    real_B12_0070
    real_B12_0071
    real_B12_0072
    real_B12_0073
    real_B12_0074
    real_B12_0075
    real_B12_0076
    real_B12_0077
    real_B12_0078
    real_B12_0079
    real_B12_0080
    real_B12_0081
    real_B12_0082
    real_B12_0083
    real_B12_0084
    real_B12_0085
    real_B12_0086
    real_B12_0087
    real_B12_0088
    real_B12_0089
    real_B12_0090
    real_B12_0091
    real_B12_0092
    real_B12_0093
    real_B12_0094
    real_B12_0095
    real_B12_0096
    real_B12_0097
    real_B12_0098
    real_B12_0099
    real_B12_0100
    real_B12_0101
    real_B12_0102
    real_B12_0103
    real_B12_0104
    real_B12_0105
    real_B12_0106
    real_B12_0107
    real_B12_0108
    real_B12_0109
    real_B12_0110
    real_B12_0111
    real_B12_0112
    real_B12_0113
    real_B12_0114
    real_B12_0115
    real_B12_0116
    real_B12_0117
    real_B12_0118
    real_B12_0119
    real_B12_0120
    real_B12_0121
    real_B12_0122
    real_B12_0123
    real_B12_0124
    real_B12_0125
    real_B12_0126
    real_B12_0127
    real_B12_0128
    real_B12_0129
    real_B12_0130
    real_B12_0131
    real_B12_0132
    real_B12_0133
    real_B12_0134
    real_B12_0135
    real_B12_0136
    real_B12_0137
    real_B12_0138
    real_B12_0139
    real_B12_0140
    real_B12_0141
    real_B12_0142
    real_B12_0143
    real_B12_0144
    real_B12_0145
    real_B12_0146
    real_B12_0147
    real_B12_0148
    real_B12_0149
    real_B12_0150
    real_B12_0151
    real_B12_0152
    real_B12_0153
    real_B12_0154
    real_B12_0155
    real_B12_0156
    real_B12_0157
    real_B12_0158
    real_B12_0159
    real_B12_0160
    real_B12_0161
    real_B12_0162
    real_B12_0163
    real_B12_0164
    real_B12_0165
    real_B12_0166
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB12 hTree

end Frankl.Literature.LongAudit
