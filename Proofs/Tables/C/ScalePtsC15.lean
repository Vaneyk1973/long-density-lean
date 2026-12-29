import ScaleLink
import JoinDataC15
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC15 : Points := [(0, 0), (2, 6), (3, 6), (4, 8), (6, 6), (8, 8), (9, 6), (10, 6), (12, 0), (14, 2), (15, 0), (16, 0)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC15_ok : PointsOK 3 11 48 zsC15 ptsC15 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
