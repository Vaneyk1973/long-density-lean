import ScaleLink
import JoinDataC08
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC08 : Points := [(0, 0), (2, 6), (3, 6), (4, 8), (6, 6), (8, 8), (9, 6), (10, 6), (12, 0), (14, 2), (15, 0)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC08_ok : PointsOK 3 10 48 zsC08 ptsC08 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
