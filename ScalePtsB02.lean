import ScaleLink
import JoinDataB02
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsB02 : Points := [(0, 0), (2, 8), (3, 9), (4, 12), (6, 12), (8, 16), (9, 15)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsB02_ok : PointsOK 4 6 96 zsB02 ptsB02 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
