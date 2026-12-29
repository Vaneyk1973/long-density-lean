import ScaleLink
import JoinDataC13
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC13 : Points := [(0, 0), (64, 192), (96, 192), (128, 256), (192, 192), (256, 256), (288, 192), (320, 192), (384, 0), (448, 64), (480, 0), (511, 0)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC13_ok : PointsOK 3 11 1536 zsC13 ptsC13 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
