import DPBoundsC03
import JoinDataC03
import ScaleLeafC03_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC03 : Cap ((7 : ℝ) / 3) ((5 : ℝ) / 24) ((8 : ℝ) / 13) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C03 ((7 : ℝ) / 3) ((8 : ℝ) / 13) ((5 : ℝ) / 24) ((139 : ℝ) / 1000) 3
    (joinGrid zsC03 48)
    real_C03_0000
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC03 hTree

end Frankl.Literature.LongAudit
