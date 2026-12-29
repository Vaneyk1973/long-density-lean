import DPBoundsB02
import JoinDataB02
import ScaleLeafB02_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capB02 : Cap ((1 : ℝ) / 3) ((3 : ℝ) / 32) ((4 : ℝ) / 15) ((1 : ℝ) / 100) := by
  obtain ⟨tree, hTree⟩ := bounds_B02 ((1 : ℝ) / 3) ((4 : ℝ) / 15) ((3 : ℝ) / 32) ((1 : ℝ) / 100) 4
    (joinGrid zsB02 96)
    real_B02_0000
    real_B02_0001
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridB02 hTree

end Frankl.Literature.LongAudit
