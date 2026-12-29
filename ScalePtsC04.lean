import ScaleLink
import JoinDataC04
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC04 : Points := [(0, 0), (2, 6), (3, 6), (4, 8), (6, 6), (8, 8), (9, 6), (10, 6), (11, 3)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC04_ok : PointsOK 3 8 48 zsC04 ptsC04 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
