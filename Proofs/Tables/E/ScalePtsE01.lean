import ScaleLink
import JoinDataE01
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsE01 : Points := [(0, 0), (10, 30), (15, 30), (20, 40), (30, 30), (36, 36)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsE01_ok : PointsOK 3 5 240 zsE01 ptsE01 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
