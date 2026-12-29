import DPBoundsA01
import JoinDataA01
import ScaleLeafA01_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA01 : Cap ((4 : ℝ) / 3) ((1 : ℝ) / 8) ((0 : ℝ)) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A01 ((4 : ℝ) / 3) ((0 : ℝ)) ((1 : ℝ) / 8) ((67 : ℝ) / 2000) 3
    (joinGrid zsA01 48)
    real_A01_0000
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA01 hTree

end Frankl.Literature.LongAudit
