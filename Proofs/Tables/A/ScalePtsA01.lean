import ScaleLink
import JoinDataA01
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsA01 : Points := [(0, 0), (2, 6), (3, 6), (4, 8), (6, 6)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsA01_ok : PointsOK 3 4 48 zsA01 ptsA01 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
