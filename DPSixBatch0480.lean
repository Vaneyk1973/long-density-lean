import DPSixChunks
namespace LongReplay.Six
set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem batch0480 : ((tails.drop 480).take 160).all check = true := by decide +kernel
end LongReplay.Six
