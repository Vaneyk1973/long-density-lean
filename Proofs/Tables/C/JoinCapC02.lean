import DPBoundsC02
import JoinDataC02
import ScaleLeafC02_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC02 : Cap ((7 : ℝ) / 3) ((3 : ℝ) / 16) ((3 : ℝ) / 7) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C02 ((7 : ℝ) / 3) ((3 : ℝ) / 7) ((3 : ℝ) / 16) ((139 : ℝ) / 1000) 3
    (joinGrid zsC02 48)
    real_C02_0000
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC02 hTree

end Frankl.Literature.LongAudit
