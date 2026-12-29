import DPBoundsE03
import JoinDataE03
import ScaleLeafE03_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capE03 : Cap ((7 : ℝ) / 3) ((21 : ℝ) / 80) ((2 : ℝ) / 3) ((63 : ℝ) / 500) := by
  obtain ⟨tree, hTree⟩ := bounds_E03 ((7 : ℝ) / 3) ((2 : ℝ) / 3) ((21 : ℝ) / 80) ((63 : ℝ) / 500) 3
    (joinGrid zsE03 240)
    real_E03_0000
    real_E03_0001
    real_E03_0002
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridE03 hTree

end Frankl.Literature.LongAudit
