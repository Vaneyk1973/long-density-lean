import ScaleLink
import JoinDataA07
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsA07 : Points := [(0, 0), (4, 20), (6, 24), (8, 32), (12, 36), (16, 48), (18, 48), (20, 52), (24, 48), (28, 60), (30, 60), (32, 64), (36, 60), (40, 64), (42, 60), (44, 60), (48, 48), (52, 60), (54, 60), (56, 64), (60, 60), (64, 64), (66, 60), (68, 60), (72, 48), (76, 52), (78, 48), (80, 48), (84, 36), (88, 32), (90, 24), (92, 20), (96, 0), (97, 3)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsA07_ok : PointsOK 5 33 384 zsA07 ptsA07 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
