import ScaleLink
import JoinDataE04
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsE04 : Points := [(0, 0), (4, 12), (6, 12), (8, 16), (12, 12), (16, 16), (18, 12), (20, 12), (24, 0), (27, 3)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsE04_ok : PointsOK 3 9 96 zsE04 ptsE04 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
