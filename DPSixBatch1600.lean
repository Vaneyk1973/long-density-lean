import DPSixChunks
namespace LongReplay.Six
set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem batch1600 : ((tails.drop 1600).take 160).all check = true := by decide +kernel
end LongReplay.Six
