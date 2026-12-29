import ScaleLink
import JoinDataE03
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsE03 : Points := [(0, 0), (10, 30), (15, 30), (20, 40), (30, 30), (40, 40), (45, 30), (50, 30), (60, 0), (63, 3)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsE03_ok : PointsOK 3 9 240 zsE03 ptsE03 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
