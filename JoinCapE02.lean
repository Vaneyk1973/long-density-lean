import DPBoundsE02
import JoinDataE02
import ScaleLeafE02_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capE02 : Cap ((7 : ℝ) / 3) ((9 : ℝ) / 40) ((9 : ℝ) / 17) ((63 : ℝ) / 500) := by
  obtain ⟨tree, hTree⟩ := bounds_E02 ((7 : ℝ) / 3) ((9 : ℝ) / 17) ((9 : ℝ) / 40) ((63 : ℝ) / 500) 3
    (joinGrid zsE02 240)
    real_E02_0000
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridE02 hTree

end Frankl.Literature.LongAudit
