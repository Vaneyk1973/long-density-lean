import ScaleLink
import JoinDataE05
open Frankl.Literature.LongAudit
namespace LongReplay.Scale
def ptsE05 : Points := [(0, 0), (10, 50), (15, 60), (20, 80), (30, 90), (40, 120), (45, 120), (50, 130), (60, 120), (70, 150), (75, 150), (80, 160), (90, 150), (100, 160), (105, 150), (110, 150), (120, 120), (130, 150), (135, 150), (140, 160), (150, 150), (160, 160), (165, 150), (170, 150), (180, 120), (190, 130), (195, 120), (200, 120), (210, 90), (220, 80), (225, 60), (230, 50), (240, 0), (250, 30), (255, 30), (260, 40), (270, 30), (280, 40), (285, 30), (288, 30)]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ptsE05_ok : PointsOK 5 39 960 zsE05 ptsE05 :=
  ⟨by decide, by rfl, by rfl, by decide +kernel⟩
end LongReplay.Scale
