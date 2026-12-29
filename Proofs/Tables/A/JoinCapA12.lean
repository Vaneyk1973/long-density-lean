import DPBoundsA12
import JoinDataA12
import ScaleLeafA12_0000
import ScaleLeafA12_0016

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA12 : Cap ((4 : ℝ) / 3) ((29 : ℝ) / 96) ((15 : ℝ) / 17) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A12 ((4 : ℝ) / 3) ((15 : ℝ) / 17) ((29 : ℝ) / 96) ((67 : ℝ) / 2000) 5
    (joinGrid zsA12 192)
    real_A12_0000
    real_A12_0001
    real_A12_0002
    real_A12_0003
    real_A12_0004
    real_A12_0005
    real_A12_0006
    real_A12_0007
    real_A12_0008
    real_A12_0009
    real_A12_0010
    real_A12_0011
    real_A12_0012
    real_A12_0013
    real_A12_0014
    real_A12_0015
    real_A12_0016
    real_A12_0017
    real_A12_0018
    real_A12_0019
    real_A12_0020
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA12 hTree

end Frankl.Literature.LongAudit
