import ScaleLink
import JoinDataA03
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsA03 : Points := [(0, 0), (2, 8), (3, 9), (4, 12), (6, 12), (8, 16), (9, 15), (10, 16), (12, 12), (14, 16), (15, 15), (16, 16), (18, 12), (20, 12)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsA03_ok : PointsOK 4 13 96 zsA03 ptsA03 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
