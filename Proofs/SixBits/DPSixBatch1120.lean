import DPSixChunks
namespace LongReplay.Six
set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem batch1120 : ((tails.drop 1120).take 160).all check = true := by decide +kernel
end LongReplay.Six
