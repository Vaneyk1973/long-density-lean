import DPBoundsB17
import JoinDataB17
import ScaleLeafB17_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB17 : Cap ((1 : ℝ) / 3) ((7 : ℝ) / 24) ((4 : ℝ) / 5) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B17 ((1 : ℝ) / 3) ((4 : ℝ) / 5) ((7 : ℝ) / 24) ((1 : ℝ) / 100) 5
    (joinGrid zsB17 192)
    real_B17_0000
    real_B17_0001
    real_B17_0002
    real_B17_0003
    real_B17_0004
    real_B17_0005
    real_B17_0006
    real_B17_0007
    real_B17_0008
    real_B17_0009
    real_B17_0010
    real_B17_0011
    real_B17_0012
    real_B17_0013
    real_B17_0014
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB17 hTree

end Frankl.Literature.LongAudit
