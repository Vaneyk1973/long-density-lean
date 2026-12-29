import DPBoundsA03
import JoinDataA03
import ScaleLeafA03_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA03 : Cap ((4 : ℝ) / 3) ((5 : ℝ) / 24) ((8 : ℝ) / 13) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A03 ((4 : ℝ) / 3) ((8 : ℝ) / 13) ((5 : ℝ) / 24) ((67 : ℝ) / 2000) 4
    (joinGrid zsA03 96)
    real_A03_0000
    real_A03_0001
    real_A03_0002
    real_A03_0003
    real_A03_0004
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA03 hTree

end Frankl.Literature.LongAudit
