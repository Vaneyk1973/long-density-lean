import DPBoundsC12
import JoinDataC12
import ScaleLeafC12_0000

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capC12 : Cap ((7 : ℝ) / 3) ((85 : ℝ) / 256) ((254 : ℝ) / 257) ((139 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_C12 ((7 : ℝ) / 3) ((254 : ℝ) / 257) ((85 : ℝ) / 256) ((139 : ℝ) / 1000) 3
    (joinGrid zsC12 768)
    real_C12_0000
    real_C12_0001
    real_C12_0002
    real_C12_0003
    real_C12_0004
    real_C12_0005
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridC12 hTree

end Frankl.Literature.LongAudit
