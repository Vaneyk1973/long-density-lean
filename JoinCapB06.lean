import DPBoundsB06
import JoinDataB06
import ScaleLeafB06_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB06 : Cap ((1 : ℝ) / 3) ((11 : ℝ) / 64) ((5 : ℝ) / 9) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B06 ((1 : ℝ) / 3) ((5 : ℝ) / 9) ((11 : ℝ) / 64) ((1 : ℝ) / 100) 5
    (joinGrid zsB06 192)
    real_B06_0000
    real_B06_0001
    real_B06_0002
    real_B06_0003
    real_B06_0004
    real_B06_0005
    real_B06_0006
    real_B06_0007
    real_B06_0008
    real_B06_0009
    real_B06_0010
    real_B06_0011
    real_B06_0012
    real_B06_0013
    real_B06_0014
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB06 hTree

end Frankl.Literature.LongAudit
