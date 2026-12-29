import DPBoundsD02
import JoinDataD02
import ScaleLeafD02_0000
import ScaleLeafD02_0015

open LongReplay

namespace Frankl.Literature.LongAudit

theorem capD02 : Cap ((1 : ℝ) / 3) ((1 : ℝ) / 3) ((10 : ℝ) / 11) ((7 : ℝ) / 1000) := by
  obtain ⟨tree, hTree⟩ := bounds_D02 ((1 : ℝ) / 3) ((10 : ℝ) / 11) ((1 : ℝ) / 3) ((7 : ℝ) / 1000) 5
    (joinGrid zsD02 192)
    real_D02_0000
    real_D02_0001
    real_D02_0002
    real_D02_0003
    real_D02_0004
    real_D02_0005
    real_D02_0006
    real_D02_0007
    real_D02_0008
    real_D02_0009
    real_D02_0010
    real_D02_0011
    real_D02_0012
    real_D02_0013
    real_D02_0014
    real_D02_0015
    real_D02_0016
    real_D02_0017
  exact joinCap_of_tree (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) gridD02 hTree

end Frankl.Literature.LongAudit
