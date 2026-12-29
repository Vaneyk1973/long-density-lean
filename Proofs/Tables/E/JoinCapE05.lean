import DPBoundsE05
import JoinDataE05
import ScaleLeafE05_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capE05 : Cap ((7 : ℝ) / 3) ((3 : ℝ) / 10) ((19 : ℝ) / 23) ((63 : ℝ) / 500) := by
  obtain ⟨tree, hTree⟩ := bounds_E05 ((7 : ℝ) / 3) ((19 : ℝ) / 23) ((3 : ℝ) / 10) ((63 : ℝ) / 500) 5
    (joinGrid zsE05 960)
    real_E05_0000
    real_E05_0001
    real_E05_0002
    real_E05_0003
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridE05 hTree

end Frankl.Literature.LongAudit
