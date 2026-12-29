import DPBoundsC05
import JoinDataC05
import ScaleLeafC05_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC05 : Cap ((7 : ℝ) / 3) ((1 : ℝ) / 4) ((2 : ℝ) / 3) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C05 ((7 : ℝ) / 3) ((2 : ℝ) / 3) ((1 : ℝ) / 4) ((139 : ℝ) / 1000) 3
    (joinGrid zsC05 48)
    real_C05_0000
    real_C05_0001
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC05 hTree

end Frankl.Literature.LongAudit
