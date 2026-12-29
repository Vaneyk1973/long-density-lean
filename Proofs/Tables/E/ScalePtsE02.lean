import ScaleLink
import JoinDataE02
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsE02 : Points := [(0, 0), (10, 30), (15, 30), (20, 40), (30, 30), (40, 40), (45, 30), (50, 30), (54, 18)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsE02_ok : PointsOK 3 8 240 zsE02 ptsE02 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
