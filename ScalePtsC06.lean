import ScaleLink
import JoinDataC06
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC06 : Points := [(0, 0), (2, 6), (3, 6), (4, 8), (6, 6), (8, 8), (9, 6), (10, 6), (12, 0), (13, 1)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC06_ok : PointsOK 3 9 48 zsC06 ptsC06 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
