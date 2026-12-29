import ScaleLink
import JoinDataC11
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC11 : Points := [(0, 0), (16, 48), (24, 48), (32, 64), (48, 48), (64, 64), (72, 48), (80, 48), (96, 0), (112, 16), (120, 0), (127, 0)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC11_ok : PointsOK 3 11 384 zsC11 ptsC11 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
