import ScaleLink
import JoinDataB19
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsB19 : Points := [(0, 0), (2, 6), (3, 6), (4, 8), (6, 6), (8, 8), (9, 6), (10, 6), (12, 0), (14, 2), (15, 0), (16, 0)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsB19_ok : PointsOK 3 11 48 zsB19 ptsB19 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
