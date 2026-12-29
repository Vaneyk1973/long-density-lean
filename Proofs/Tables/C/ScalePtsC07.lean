import ScaleLink
import JoinDataC07
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC07 : Points := [(0, 0), (2, 6), (3, 6), (4, 8), (6, 6), (8, 8), (9, 6), (10, 6), (12, 0), (14, 2)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC07_ok : PointsOK 3 9 48 zsC07 ptsC07 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
