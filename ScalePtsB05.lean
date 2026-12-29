import ScaleLink
import JoinDataB05
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsB05 : Points := [(0, 0), (2, 10), (3, 12), (4, 16), (6, 18), (8, 24), (9, 24), (10, 26), (12, 24), (14, 30), (15, 30), (16, 32), (18, 30), (20, 32), (21, 30), (22, 30), (24, 24), (26, 30), (27, 30), (28, 32), (30, 30)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsB05_ok : PointsOK 5 20 192 zsB05 ptsB05 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
