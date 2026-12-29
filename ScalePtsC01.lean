import ScaleLink
import JoinDataC01
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC01 : Points := [(0, 0), (2, 6), (3, 6), (4, 8), (6, 6)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC01_ok : PointsOK 3 4 48 zsC01 ptsC01 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
