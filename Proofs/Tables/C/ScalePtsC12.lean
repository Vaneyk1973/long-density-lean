import ScaleLink
import JoinDataC12
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC12 : Points := [(0, 0), (32, 96), (48, 96), (64, 128), (96, 96), (128, 128), (144, 96), (160, 96), (192, 0), (224, 32), (240, 0), (255, 0)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC12_ok : PointsOK 3 11 768 zsC12 ptsC12 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
