import ScaleLink
import JoinDataC10
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC10 : Points := [(0, 0), (8, 24), (12, 24), (16, 32), (24, 24), (32, 32), (36, 24), (40, 24), (48, 0), (56, 8), (60, 0), (63, 0)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC10_ok : PointsOK 3 11 192 zsC10 ptsC10 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
