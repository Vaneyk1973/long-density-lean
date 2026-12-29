import DPBoundsA14
import JoinDataA14
import ScaleLeafA14_0000
import ScaleLeafA14_0015
import ScaleLeafA14_0030
import ScaleLeafA14_0045

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA14 : Cap ((4 : ℝ) / 3) ((61 : ℝ) / 192) ((10 : ℝ) / 11) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A14 ((4 : ℝ) / 3) ((10 : ℝ) / 11) ((61 : ℝ) / 192) ((67 : ℝ) / 2000) 5
    (joinGrid zsA14 192)
    real_A14_0000
    real_A14_0001
    real_A14_0002
    real_A14_0003
    real_A14_0004
    real_A14_0005
    real_A14_0006
    real_A14_0007
    real_A14_0008
    real_A14_0009
    real_A14_0010
    real_A14_0011
    real_A14_0012
    real_A14_0013
    real_A14_0014
    real_A14_0015
    real_A14_0016
    real_A14_0017
    real_A14_0018
    real_A14_0019
    real_A14_0020
    real_A14_0021
    real_A14_0022
    real_A14_0023
    real_A14_0024
    real_A14_0025
    real_A14_0026
    real_A14_0027
    real_A14_0028
    real_A14_0029
    real_A14_0030
    real_A14_0031
    real_A14_0032
    real_A14_0033
    real_A14_0034
    real_A14_0035
    real_A14_0036
    real_A14_0037
    real_A14_0038
    real_A14_0039
    real_A14_0040
    real_A14_0041
    real_A14_0042
    real_A14_0043
    real_A14_0044
    real_A14_0045
    real_A14_0046
    real_A14_0047
    real_A14_0048
    real_A14_0049
    real_A14_0050
    real_A14_0051
    real_A14_0052
    real_A14_0053
    real_A14_0054
    real_A14_0055
    real_A14_0056
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA14 hTree

end Frankl.Literature.LongAudit
