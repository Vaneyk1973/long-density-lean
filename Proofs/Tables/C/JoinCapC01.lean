import DPBoundsC01
import JoinDataC01
import ScaleLeafC01_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC01 : Cap ((7 : ℝ) / 3) ((1 : ℝ) / 8) ((0 : ℝ)) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C01 ((7 : ℝ) / 3) ((0 : ℝ)) ((1 : ℝ) / 8) ((139 : ℝ) / 1000) 3
    (joinGrid zsC01 48)
    real_C01_0000
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC01 hTree

end Frankl.Literature.LongAudit
