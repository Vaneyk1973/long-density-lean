import ScaleLink
import JoinDataB03
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsB03 : Points := [(0, 0), (2, 10), (3, 12), (4, 16), (6, 18), (8, 24), (9, 24), (10, 26), (12, 24), (14, 30), (15, 30), (16, 32), (18, 30), (20, 32), (21, 30), (22, 30), (24, 24)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsB03_ok : PointsOK 5 16 192 zsB03 ptsB03 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
