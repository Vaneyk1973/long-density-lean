import ScaleWeights
import ScaleLeafB13_0152
import ScaleLeafB13_0156
import ScaleLeafB13_0160
import ScaleLeafB13_0164
import ScaleLeafB13_0168
import ScaleLeafB13_0172
import ScaleLeafB13_0176
import ScaleLeafB13_0180
import ScaleLeafB13_0184
import ScaleLeafB13_0188
import ScaleLeafB13_0192
import ScaleLeafB13_0196
import ScaleLeafB13_0200
import ScaleLeafB13_0204
import ScaleLeafB13_0208
import ScaleLeafB13_0212
import ScaleLeafB13_0216
import ScaleLeafB13_0220
import ScaleLeafB13_0224
import ScaleLeafB13_0228
import ScaleLeafB13_0232
import ScaleLeafB13_0236
import ScaleLeafB13_0240
import ScaleLeafB13_0244
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B13_0152 :
((((((p_B13_0152.Original ∧
(p_B13_0153.Original ∧
p_B13_0154.Original)) ∧
(p_B13_0155.Original ∧
(p_B13_0156.Original ∧
p_B13_0157.Original))) ∧
((p_B13_0158.Original ∧
(p_B13_0159.Original ∧
p_B13_0160.Original)) ∧
(p_B13_0161.Original ∧
(p_B13_0162.Original ∧
p_B13_0163.Original)))) ∧
(((p_B13_0164.Original ∧
(p_B13_0165.Original ∧
p_B13_0166.Original)) ∧
(p_B13_0167.Original ∧
(p_B13_0168.Original ∧
p_B13_0169.Original))) ∧
((p_B13_0170.Original ∧
(p_B13_0171.Original ∧
p_B13_0172.Original)) ∧
(p_B13_0173.Original ∧
(p_B13_0174.Original ∧
p_B13_0175.Original))))) ∧
((((p_B13_0176.Original ∧
(p_B13_0177.Original ∧
p_B13_0178.Original)) ∧
(p_B13_0179.Original ∧
(p_B13_0180.Original ∧
p_B13_0181.Original))) ∧
((p_B13_0182.Original ∧
(p_B13_0183.Original ∧
p_B13_0184.Original)) ∧
(p_B13_0185.Original ∧
(p_B13_0186.Original ∧
p_B13_0187.Original)))) ∧
(((p_B13_0188.Original ∧
(p_B13_0189.Original ∧
p_B13_0190.Original)) ∧
(p_B13_0191.Original ∧
(p_B13_0192.Original ∧
p_B13_0193.Original))) ∧
((p_B13_0194.Original ∧
(p_B13_0195.Original ∧
p_B13_0196.Original)) ∧
(p_B13_0197.Original ∧
(p_B13_0198.Original ∧
p_B13_0199.Original)))))) ∧
(((((p_B13_0200.Original ∧
(p_B13_0201.Original ∧
p_B13_0202.Original)) ∧
(p_B13_0203.Original ∧
(p_B13_0204.Original ∧
p_B13_0205.Original))) ∧
((p_B13_0206.Original ∧
(p_B13_0207.Original ∧
p_B13_0208.Original)) ∧
(p_B13_0209.Original ∧
(p_B13_0210.Original ∧
p_B13_0211.Original)))) ∧
(((p_B13_0212.Original ∧
(p_B13_0213.Original ∧
p_B13_0214.Original)) ∧
(p_B13_0215.Original ∧
(p_B13_0216.Original ∧
p_B13_0217.Original))) ∧
((p_B13_0218.Original ∧
(p_B13_0219.Original ∧
p_B13_0220.Original)) ∧
(p_B13_0221.Original ∧
(p_B13_0222.Original ∧
p_B13_0223.Original))))) ∧
((((p_B13_0224.Original ∧
(p_B13_0225.Original ∧
p_B13_0226.Original)) ∧
(p_B13_0227.Original ∧
(p_B13_0228.Original ∧
p_B13_0229.Original))) ∧
((p_B13_0230.Original ∧
(p_B13_0231.Original ∧
p_B13_0232.Original)) ∧
(p_B13_0233.Original ∧
(p_B13_0234.Original ∧
p_B13_0235.Original)))) ∧
(((p_B13_0236.Original ∧
(p_B13_0237.Original ∧
p_B13_0238.Original)) ∧
(p_B13_0239.Original ∧
(p_B13_0240.Original ∧
p_B13_0241.Original))) ∧
((p_B13_0242.Original ∧
(p_B13_0243.Original ∧
p_B13_0244.Original)) ∧
(p_B13_0245.Original ∧
(p_B13_0246.Original ∧
p_B13_0247.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B13_0152.original (by decide +kernel),
⟨ok_B13_0153.original (by decide +kernel),
ok_B13_0154.original (by decide +kernel)⟩⟩,
⟨ok_B13_0155.original (by decide +kernel),
⟨ok_B13_0156.original (by decide +kernel),
ok_B13_0157.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0158.original (by decide +kernel),
⟨ok_B13_0159.original (by decide +kernel),
ok_B13_0160.original (by decide +kernel)⟩⟩,
⟨ok_B13_0161.original (by decide +kernel),
⟨ok_B13_0162.original (by decide +kernel),
ok_B13_0163.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0164.original (by decide +kernel),
⟨ok_B13_0165.original (by decide +kernel),
ok_B13_0166.original (by decide +kernel)⟩⟩,
⟨ok_B13_0167.original (by decide +kernel),
⟨ok_B13_0168.original (by decide +kernel),
ok_B13_0169.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0170.original (by decide +kernel),
⟨ok_B13_0171.original (by decide +kernel),
ok_B13_0172.original (by decide +kernel)⟩⟩,
⟨ok_B13_0173.original (by decide +kernel),
⟨ok_B13_0174.original (by decide +kernel),
ok_B13_0175.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B13_0176.original (by decide +kernel),
⟨ok_B13_0177.original (by decide +kernel),
ok_B13_0178.original (by decide +kernel)⟩⟩,
⟨ok_B13_0179.original (by decide +kernel),
⟨ok_B13_0180.original (by decide +kernel),
ok_B13_0181.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0182.original (by decide +kernel),
⟨ok_B13_0183.original (by decide +kernel),
ok_B13_0184.original (by decide +kernel)⟩⟩,
⟨ok_B13_0185.original (by decide +kernel),
⟨ok_B13_0186.original (by decide +kernel),
ok_B13_0187.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0188.original (by decide +kernel),
⟨ok_B13_0189.original (by decide +kernel),
ok_B13_0190.original (by decide +kernel)⟩⟩,
⟨ok_B13_0191.original (by decide +kernel),
⟨ok_B13_0192.original (by decide +kernel),
ok_B13_0193.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0194.original (by decide +kernel),
⟨ok_B13_0195.original (by decide +kernel),
ok_B13_0196.original (by decide +kernel)⟩⟩,
⟨ok_B13_0197.original (by decide +kernel),
⟨ok_B13_0198.original (by decide +kernel),
ok_B13_0199.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B13_0200.original (by decide +kernel),
⟨ok_B13_0201.original (by decide +kernel),
ok_B13_0202.original (by decide +kernel)⟩⟩,
⟨ok_B13_0203.original (by decide +kernel),
⟨ok_B13_0204.original (by decide +kernel),
ok_B13_0205.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0206.original (by decide +kernel),
⟨ok_B13_0207.original (by decide +kernel),
ok_B13_0208.original (by decide +kernel)⟩⟩,
⟨ok_B13_0209.original (by decide +kernel),
⟨ok_B13_0210.original (by decide +kernel),
ok_B13_0211.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0212.original (by decide +kernel),
⟨ok_B13_0213.original (by decide +kernel),
ok_B13_0214.original (by decide +kernel)⟩⟩,
⟨ok_B13_0215.original (by decide +kernel),
⟨ok_B13_0216.original (by decide +kernel),
ok_B13_0217.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0218.original (by decide +kernel),
⟨ok_B13_0219.original (by decide +kernel),
ok_B13_0220.original (by decide +kernel)⟩⟩,
⟨ok_B13_0221.original (by decide +kernel),
⟨ok_B13_0222.original (by decide +kernel),
ok_B13_0223.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B13_0224.original (by decide +kernel),
⟨ok_B13_0225.original (by decide +kernel),
ok_B13_0226.original (by decide +kernel)⟩⟩,
⟨ok_B13_0227.original (by decide +kernel),
⟨ok_B13_0228.original (by decide +kernel),
ok_B13_0229.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0230.original (by decide +kernel),
⟨ok_B13_0231.original (by decide +kernel),
ok_B13_0232.original (by decide +kernel)⟩⟩,
⟨ok_B13_0233.original (by decide +kernel),
⟨ok_B13_0234.original (by decide +kernel),
ok_B13_0235.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B13_0236.original (by decide +kernel),
⟨ok_B13_0237.original (by decide +kernel),
ok_B13_0238.original (by decide +kernel)⟩⟩,
⟨ok_B13_0239.original (by decide +kernel),
⟨ok_B13_0240.original (by decide +kernel),
ok_B13_0241.original (by decide +kernel)⟩⟩⟩,
⟨⟨ok_B13_0242.original (by decide +kernel),
⟨ok_B13_0243.original (by decide +kernel),
ok_B13_0244.original (by decide +kernel)⟩⟩,
⟨ok_B13_0245.original (by decide +kernel),
⟨ok_B13_0246.original (by decide +kernel),
ok_B13_0247.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
