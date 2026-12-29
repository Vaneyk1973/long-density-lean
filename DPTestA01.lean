import DPProof
import BlockA01_0000
namespace LongReplay
theorem prefix_A01_0000 : PrefixOK m_A01_0000 5 (370440) :=
  dp_sound _ _ _ _ _ _ _ (by decide) leaf_A01_0000
#print axioms dp_sound
#print axioms prefix_A01_0000
end LongReplay
