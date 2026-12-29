import DPBoundsA11
import JoinDataA11
import ScaleLeafA11_0000
import ScaleLeafA11_0017
import ScaleLeafA11_0034
import ScaleLeafA11_0051
import ScaleLeafA11_0068

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA11 : Cap ((4 : ℝ) / 3) ((7 : ℝ) / 24) ((4 : ℝ) / 5) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A11 ((4 : ℝ) / 3) ((4 : ℝ) / 5) ((7 : ℝ) / 24) ((67 : ℝ) / 2000) 5
    (joinGrid zsA11 192)
    real_A11_0000
    real_A11_0001
    real_A11_0002
    real_A11_0003
    real_A11_0004
    real_A11_0005
    real_A11_0006
    real_A11_0007
    real_A11_0008
    real_A11_0009
    real_A11_0010
    real_A11_0011
    real_A11_0012
    real_A11_0013
    real_A11_0014
    real_A11_0015
    real_A11_0016
    real_A11_0017
    real_A11_0018
    real_A11_0019
    real_A11_0020
    real_A11_0021
    real_A11_0022
    real_A11_0023
    real_A11_0024
    real_A11_0025
    real_A11_0026
    real_A11_0027
    real_A11_0028
    real_A11_0029
    real_A11_0030
    real_A11_0031
    real_A11_0032
    real_A11_0033
    real_A11_0034
    real_A11_0035
    real_A11_0036
    real_A11_0037
    real_A11_0038
    real_A11_0039
    real_A11_0040
    real_A11_0041
    real_A11_0042
    real_A11_0043
    real_A11_0044
    real_A11_0045
    real_A11_0046
    real_A11_0047
    real_A11_0048
    real_A11_0049
    real_A11_0050
    real_A11_0051
    real_A11_0052
    real_A11_0053
    real_A11_0054
    real_A11_0055
    real_A11_0056
    real_A11_0057
    real_A11_0058
    real_A11_0059
    real_A11_0060
    real_A11_0061
    real_A11_0062
    real_A11_0063
    real_A11_0064
    real_A11_0065
    real_A11_0066
    real_A11_0067
    real_A11_0068
    real_A11_0069
    real_A11_0070
    real_A11_0071
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA11 hTree

end Frankl.Literature.LongAudit
