import DPBoundsA02
import JoinDataA02
import ScaleLeafA02_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA02 : Cap ((4 : ℝ) / 3) ((3 : ℝ) / 16) ((3 : ℝ) / 7) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A02 ((4 : ℝ) / 3) ((3 : ℝ) / 7) ((3 : ℝ) / 16) ((67 : ℝ) / 2000) 4
    (joinGrid zsA02 96)
    real_A02_0000
    real_A02_0001
    real_A02_0002
    real_A02_0003
    real_A02_0004
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA02 hTree

end Frankl.Literature.LongAudit
