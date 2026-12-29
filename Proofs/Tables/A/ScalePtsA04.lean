import ScaleLink
import JoinDataA04
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsA04 : Points := [(0, 0), (2, 8), (3, 9), (4, 12), (6, 12), (8, 16), (9, 15), (10, 16), (12, 12), (14, 16), (15, 15), (16, 16), (18, 12), (20, 12), (21, 9), (22, 8)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsA04_ok : PointsOK 4 15 96 zsA04 ptsA04 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
