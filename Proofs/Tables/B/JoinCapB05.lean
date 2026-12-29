import DPBoundsB05
import JoinDataB05
import ScaleLeafB05_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB05 : Cap ((1 : ℝ) / 3) ((5 : ℝ) / 32) ((28 : ℝ) / 55) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B05 ((1 : ℝ) / 3) ((28 : ℝ) / 55) ((5 : ℝ) / 32) ((1 : ℝ) / 100) 5
    (joinGrid zsB05 192)
    real_B05_0000
    real_B05_0001
    real_B05_0002
    real_B05_0003
    real_B05_0004
    real_B05_0005
    real_B05_0006
    real_B05_0007
    real_B05_0008
    real_B05_0009
    real_B05_0010
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB05 hTree

end Frankl.Literature.LongAudit
