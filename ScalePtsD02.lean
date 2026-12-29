import ScaleLink
import JoinDataD02
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsD02 : Points := [(0, 0), (2, 10), (3, 12), (4, 16), (6, 18), (8, 24), (9, 24), (10, 26), (12, 24), (14, 30), (15, 30), (16, 32), (18, 30), (20, 32), (21, 30), (22, 30), (24, 24), (26, 30), (27, 30), (28, 32), (30, 30), (32, 32), (33, 30), (34, 30), (36, 24), (38, 26), (39, 24), (40, 24), (42, 18), (44, 16), (45, 12), (46, 10), (48, 0), (50, 6), (51, 6), (52, 8), (54, 6), (56, 8), (57, 6), (58, 6), (60, 0), (62, 2), (63, 0), (64, 0)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsD02_ok : PointsOK 5 43 192 zsD02 ptsD02 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
