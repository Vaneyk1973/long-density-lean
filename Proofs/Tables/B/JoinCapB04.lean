import DPBoundsB04
import JoinDataB04
import ScaleLeafB04_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB04 : Cap ((1 : ℝ) / 3) ((9 : ℝ) / 64) ((3 : ℝ) / 7) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B04 ((1 : ℝ) / 3) ((3 : ℝ) / 7) ((9 : ℝ) / 64) ((1 : ℝ) / 100) 5
    (joinGrid zsB04 192)
    real_B04_0000
    real_B04_0001
    real_B04_0002
    real_B04_0003
    real_B04_0004
    real_B04_0005
    real_B04_0006
    real_B04_0007
    real_B04_0008
    real_B04_0009
    real_B04_0010
    real_B04_0011
    real_B04_0012
    real_B04_0013
    real_B04_0014
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB04 hTree

end Frankl.Literature.LongAudit
