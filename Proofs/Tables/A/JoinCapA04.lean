import DPBoundsA04
import JoinDataA04
import ScaleLeafA04_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capA04 : Cap ((4 : ℝ) / 3) ((11 : ℝ) / 48) ((2 : ℝ) / 3) ((67 : ℝ) / 2000) := by
  obtain ⟨tree, hTree⟩ := bounds_A04 ((4 : ℝ) / 3) ((2 : ℝ) / 3) ((11 : ℝ) / 48) ((67 : ℝ) / 2000) 4
    (joinGrid zsA04 96)
    real_A04_0000
    real_A04_0001
    real_A04_0002
    real_A04_0003
    real_A04_0004
    real_A04_0005
    real_A04_0006
    real_A04_0007
    real_A04_0008
    real_A04_0009
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridA04 hTree

end Frankl.Literature.LongAudit
