import DPBoundsA05
import JoinDataA05
import ScaleLeafA05_0000
import ScaleLeafA05_0020
import ScaleLeafA05_0040
import ScaleLeafA05_0060

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA05 : Cap ((4 : ℝ) / 3) ((1 : ℝ) / 4) ((2 : ℝ) / 3) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A05 ((4 : ℝ) / 3) ((2 : ℝ) / 3) ((1 : ℝ) / 4) ((67 : ℝ) / 2000) 5
    (joinGrid zsA05 192)
    real_A05_0000
    real_A05_0001
    real_A05_0002
    real_A05_0003
    real_A05_0004
    real_A05_0005
    real_A05_0006
    real_A05_0007
    real_A05_0008
    real_A05_0009
    real_A05_0010
    real_A05_0011
    real_A05_0012
    real_A05_0013
    real_A05_0014
    real_A05_0015
    real_A05_0016
    real_A05_0017
    real_A05_0018
    real_A05_0019
    real_A05_0020
    real_A05_0021
    real_A05_0022
    real_A05_0023
    real_A05_0024
    real_A05_0025
    real_A05_0026
    real_A05_0027
    real_A05_0028
    real_A05_0029
    real_A05_0030
    real_A05_0031
    real_A05_0032
    real_A05_0033
    real_A05_0034
    real_A05_0035
    real_A05_0036
    real_A05_0037
    real_A05_0038
    real_A05_0039
    real_A05_0040
    real_A05_0041
    real_A05_0042
    real_A05_0043
    real_A05_0044
    real_A05_0045
    real_A05_0046
    real_A05_0047
    real_A05_0048
    real_A05_0049
    real_A05_0050
    real_A05_0051
    real_A05_0052
    real_A05_0053
    real_A05_0054
    real_A05_0055
    real_A05_0056
    real_A05_0057
    real_A05_0058
    real_A05_0059
    real_A05_0060
    real_A05_0061
    real_A05_0062
    real_A05_0063
    real_A05_0064
    real_A05_0065
    real_A05_0066
    real_A05_0067
    real_A05_0068
    real_A05_0069
    real_A05_0070
    real_A05_0071
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA05 hTree

end Frankl.Literature.LongAudit
