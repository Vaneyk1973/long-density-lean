import ScaleLink
import JoinDataC09
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsC09 : Points := [(0, 0), (4, 12), (6, 12), (8, 16), (12, 12), (16, 16), (18, 12), (20, 12), (24, 0), (28, 4), (30, 0), (31, 0)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsC09_ok : PointsOK 3 11 96 zsC09 ptsC09 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
