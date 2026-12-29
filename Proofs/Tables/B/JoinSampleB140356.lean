import JoinRange
import JoinDataB14
import ScaleLeafB14_0354

open LongReplay

namespace Frankl.Literature.LongAudit

def sampleLowerB14_0356 : ℕ → ℕ := (Tree.rightLo (Tree.rightLo (Tree.rightLo (fun _ => 0) 4 1) 3 1) 8 5)
def sampleUpperB14_0356 : ℕ → ℕ := (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (Tree.leftHi (fun _ => 65) 0 5) 1 5) 3 8) 4 6) 5 5) 7 15) 8 14) 9 13) 10 12) 11 15) 12 11) 1 1) 15 27) 16 26) 17 24) 3 3) 18 24) 19 23) 20 22) 21 22) 22 21) 23 25) 24 24) 25 20) 26 20) 7 7) 27 20) 28 20) 31 42) 32 42) 33 42) 34 42) 35 42)

/-- The selected leaf, with matrix bounds checked against every split on its original path. -/
theorem sampleB14_0356 : JoinLeafAt ((1 : ℝ) / 3) ((2 : ℝ) / 3) ((49 : ℝ) / 192) ((1 : ℝ) / 100) 64 6 65
    (joinGrid zsB14 384) 356 sampleLowerB14_0356 sampleUpperB14_0356 :=
  joinLeafAt_of_check real_B14_0356 (by decide +kernel)

end Frankl.Literature.LongAudit
