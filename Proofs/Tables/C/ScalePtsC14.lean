import ScaleLink
import JoinDataC14
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC14 : Points := [(0, 0), (128, 384), (192, 384), (256, 512), (384, 384), (512, 512), (576, 384), (640, 384), (768, 0), (896, 128), (960, 0), (1023, 0)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC14_ok : PointsOK 3 11 3072 zsC14 ptsC14 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
