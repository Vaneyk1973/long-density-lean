import DPBoundsB01
import JoinDataB01
import ScaleLeafB01_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB01 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 16) ((0 : ℝ)) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B01 ((1 : ℝ) / 3) ((0 : ℝ)) ((1 : ℝ) / 16) ((1 : ℝ) / 100) 3
    (joinGrid zsB01 48)
    real_B01_0000
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB01 hTree

end Frankl.Literature.LongAudit
