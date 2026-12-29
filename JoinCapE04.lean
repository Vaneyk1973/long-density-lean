import DPBoundsE04
import JoinDataE04
import ScaleLeafE04_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capE04 : Cap ((7 : ℝ) / 3) ((9 : ℝ) / 32) ((43 : ℝ) / 59) ((63 : ℝ) / 500) := by
  obtain ⟨tree, hTree⟩ := bounds_E04 ((7 : ℝ) / 3) ((43 : ℝ) / 59) ((9 : ℝ) / 32) ((63 : ℝ) / 500) 3
    (joinGrid zsE04 96)
    real_E04_0000
    real_E04_0001
    real_E04_0002
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridE04 hTree

end Frankl.Literature.LongAudit
