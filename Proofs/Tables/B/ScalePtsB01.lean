import ScaleLink
import JoinDataB01
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsB01 : Points := [(0, 0), (2, 6), (3, 6)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsB01_ok : PointsOK 3 2 48 zsB01 ptsB01 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
