import DPSixChunks
namespace LongReplay.Six
set_option maxRecDepth 8192 in
set_option maxHeartbeats 32000000 in
theorem batch2560 : ((tails.drop 2560).take 154).all check = true := by decide +kernel
end LongReplay.Six
