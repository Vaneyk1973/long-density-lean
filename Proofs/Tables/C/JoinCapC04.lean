import DPBoundsC04
import JoinDataC04
import ScaleLeafC04_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC04 : Cap ((7 : ℝ) / 3) ((11 : ℝ) / 48) ((2 : ℝ) / 3) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C04 ((7 : ℝ) / 3) ((2 : ℝ) / 3) ((11 : ℝ) / 48) ((139 : ℝ) / 1000) 3
    (joinGrid zsC04 48)
    real_C04_0000
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC04 hTree

end Frankl.Literature.LongAudit
