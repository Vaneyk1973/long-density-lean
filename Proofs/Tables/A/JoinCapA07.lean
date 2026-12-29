import DPBoundsA07
import JoinDataA07
import ScaleLeafA07_0000
import ScaleLeafA07_0019
import ScaleLeafA07_0038
import ScaleLeafA07_0057

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA07 : Cap ((4 : ℝ) / 3) ((97 : ℝ) / 384) ((389 : ℝ) / 575) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A07 ((4 : ℝ) / 3) ((389 : ℝ) / 575) ((97 : ℝ) / 384) ((67 : ℝ) / 2000) 5
    (joinGrid zsA07 384)
    real_A07_0000
    real_A07_0001
    real_A07_0002
    real_A07_0003
    real_A07_0004
    real_A07_0005
    real_A07_0006
    real_A07_0007
    real_A07_0008
    real_A07_0009
    real_A07_0010
    real_A07_0011
    real_A07_0012
    real_A07_0013
    real_A07_0014
    real_A07_0015
    real_A07_0016
    real_A07_0017
    real_A07_0018
    real_A07_0019
    real_A07_0020
    real_A07_0021
    real_A07_0022
    real_A07_0023
    real_A07_0024
    real_A07_0025
    real_A07_0026
    real_A07_0027
    real_A07_0028
    real_A07_0029
    real_A07_0030
    real_A07_0031
    real_A07_0032
    real_A07_0033
    real_A07_0034
    real_A07_0035
    real_A07_0036
    real_A07_0037
    real_A07_0038
    real_A07_0039
    real_A07_0040
    real_A07_0041
    real_A07_0042
    real_A07_0043
    real_A07_0044
    real_A07_0045
    real_A07_0046
    real_A07_0047
    real_A07_0048
    real_A07_0049
    real_A07_0050
    real_A07_0051
    real_A07_0052
    real_A07_0053
    real_A07_0054
    real_A07_0055
    real_A07_0056
    real_A07_0057
    real_A07_0058
    real_A07_0059
    real_A07_0060
    real_A07_0061
    real_A07_0062
    real_A07_0063
    real_A07_0064
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA07 hTree

end Frankl.Literature.LongAudit
