import DPBoundsA16
import JoinDataA16
import ScaleLeafA16_0000
import ScaleLeafA16_0004
import ScaleLeafA16_0008
import ScaleLeafA16_0012
import ScaleLeafA16_0016
import ScaleLeafA16_0020
import ScaleLeafA16_0024
import ScaleLeafA16_0028
import ScaleLeafA16_0032

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA16 : Cap ((4 : ℝ) / 3) ((1 : ℝ) / 3) ((63 : ℝ) / 65) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A16 ((4 : ℝ) / 3) ((63 : ℝ) / 65) ((1 : ℝ) / 3) ((67 : ℝ) / 2000) 6
    (joinGrid zsA16 384)
    real_A16_0000
    real_A16_0001
    real_A16_0002
    real_A16_0003
    real_A16_0004
    real_A16_0005
    real_A16_0006
    real_A16_0007
    real_A16_0008
    real_A16_0009
    real_A16_0010
    real_A16_0011
    real_A16_0012
    real_A16_0013
    real_A16_0014
    real_A16_0015
    real_A16_0016
    real_A16_0017
    real_A16_0018
    real_A16_0019
    real_A16_0020
    real_A16_0021
    real_A16_0022
    real_A16_0023
    real_A16_0024
    real_A16_0025
    real_A16_0026
    real_A16_0027
    real_A16_0028
    real_A16_0029
    real_A16_0030
    real_A16_0031
    real_A16_0032
    real_A16_0033
    real_A16_0034
    real_A16_0035
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA16 hTree

end Frankl.Literature.LongAudit
