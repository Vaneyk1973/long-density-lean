import DPBoundsA08
import JoinDataA08
import ScaleLeafA08_0000
import ScaleLeafA08_0019
import ScaleLeafA08_0038
import ScaleLeafA08_0057

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA08 : Cap ((4 : ℝ) / 3) ((49 : ℝ) / 192) ((197 : ℝ) / 287) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A08 ((4 : ℝ) / 3) ((197 : ℝ) / 287) ((49 : ℝ) / 192) ((67 : ℝ) / 2000) 5
    (joinGrid zsA08 192)
    real_A08_0000
    real_A08_0001
    real_A08_0002
    real_A08_0003
    real_A08_0004
    real_A08_0005
    real_A08_0006
    real_A08_0007
    real_A08_0008
    real_A08_0009
    real_A08_0010
    real_A08_0011
    real_A08_0012
    real_A08_0013
    real_A08_0014
    real_A08_0015
    real_A08_0016
    real_A08_0017
    real_A08_0018
    real_A08_0019
    real_A08_0020
    real_A08_0021
    real_A08_0022
    real_A08_0023
    real_A08_0024
    real_A08_0025
    real_A08_0026
    real_A08_0027
    real_A08_0028
    real_A08_0029
    real_A08_0030
    real_A08_0031
    real_A08_0032
    real_A08_0033
    real_A08_0034
    real_A08_0035
    real_A08_0036
    real_A08_0037
    real_A08_0038
    real_A08_0039
    real_A08_0040
    real_A08_0041
    real_A08_0042
    real_A08_0043
    real_A08_0044
    real_A08_0045
    real_A08_0046
    real_A08_0047
    real_A08_0048
    real_A08_0049
    real_A08_0050
    real_A08_0051
    real_A08_0052
    real_A08_0053
    real_A08_0054
    real_A08_0055
    real_A08_0056
    real_A08_0057
    real_A08_0058
    real_A08_0059
    real_A08_0060
    real_A08_0061
    real_A08_0062
    real_A08_0063
    real_A08_0064
    real_A08_0065
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA08 hTree

end Frankl.Literature.LongAudit
