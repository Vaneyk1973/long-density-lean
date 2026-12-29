import ScaleLink
import JoinDataC02
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC02 : Points := [(0, 0), (2, 6), (3, 6), (4, 8), (6, 6), (8, 8), (9, 6)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC02_ok : PointsOK 3 6 48 zsC02 ptsC02 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
