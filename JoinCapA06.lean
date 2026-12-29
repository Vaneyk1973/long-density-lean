import DPBoundsA06
import JoinDataA06
import ScaleLeafA06_0000
import ScaleLeafA06_0006
import ScaleLeafA06_0012
import ScaleLeafA06_0018
import ScaleLeafA06_0024
import ScaleLeafA06_0030
import ScaleLeafA06_0036
import ScaleLeafA06_0042
import ScaleLeafA06_0048
import ScaleLeafA06_0054
import ScaleLeafA06_0060
import ScaleLeafA06_0066
import ScaleLeafA06_0072
import ScaleLeafA06_0078
import ScaleLeafA06_0084

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA06 : Cap ((4 : ℝ) / 3) ((193 : ℝ) / 768) ((2 : ℝ) / 3) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A06 ((4 : ℝ) / 3) ((2 : ℝ) / 3) ((193 : ℝ) / 768) ((67 : ℝ) / 2000) 6
    (joinGrid zsA06 768)
    real_A06_0000
    real_A06_0001
    real_A06_0002
    real_A06_0003
    real_A06_0004
    real_A06_0005
    real_A06_0006
    real_A06_0007
    real_A06_0008
    real_A06_0009
    real_A06_0010
    real_A06_0011
    real_A06_0012
    real_A06_0013
    real_A06_0014
    real_A06_0015
    real_A06_0016
    real_A06_0017
    real_A06_0018
    real_A06_0019
    real_A06_0020
    real_A06_0021
    real_A06_0022
    real_A06_0023
    real_A06_0024
    real_A06_0025
    real_A06_0026
    real_A06_0027
    real_A06_0028
    real_A06_0029
    real_A06_0030
    real_A06_0031
    real_A06_0032
    real_A06_0033
    real_A06_0034
    real_A06_0035
    real_A06_0036
    real_A06_0037
    real_A06_0038
    real_A06_0039
    real_A06_0040
    real_A06_0041
    real_A06_0042
    real_A06_0043
    real_A06_0044
    real_A06_0045
    real_A06_0046
    real_A06_0047
    real_A06_0048
    real_A06_0049
    real_A06_0050
    real_A06_0051
    real_A06_0052
    real_A06_0053
    real_A06_0054
    real_A06_0055
    real_A06_0056
    real_A06_0057
    real_A06_0058
    real_A06_0059
    real_A06_0060
    real_A06_0061
    real_A06_0062
    real_A06_0063
    real_A06_0064
    real_A06_0065
    real_A06_0066
    real_A06_0067
    real_A06_0068
    real_A06_0069
    real_A06_0070
    real_A06_0071
    real_A06_0072
    real_A06_0073
    real_A06_0074
    real_A06_0075
    real_A06_0076
    real_A06_0077
    real_A06_0078
    real_A06_0079
    real_A06_0080
    real_A06_0081
    real_A06_0082
    real_A06_0083
    real_A06_0084
    real_A06_0085
    real_A06_0086
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA06 hTree

end Frankl.Literature.LongAudit
