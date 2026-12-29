import ScaleLink
import JoinDataB18
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsB18 : Points := [(0, 0), (2, 8), (3, 9), (4, 12), (6, 12), (8, 16), (9, 15), (10, 16), (12, 12), (14, 16), (15, 15), (16, 16), (18, 12), (20, 12), (21, 9), (22, 8), (24, 0), (26, 4), (27, 3), (28, 4), (30, 0)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsB18_ok : PointsOK 4 20 96 zsB18 ptsB18 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
