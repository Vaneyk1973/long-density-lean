import ScaleWeights
import ScaleLeafB14_0147
import ScaleLeafB14_0150
import ScaleLeafB14_0153
import ScaleLeafB14_0156
import ScaleLeafB14_0159
import ScaleLeafB14_0162
import ScaleLeafB14_0165
import ScaleLeafB14_0168
import ScaleLeafB14_0171
import ScaleLeafB14_0174
import ScaleLeafB14_0177
import ScaleLeafB14_0180
import ScaleLeafB14_0183
import ScaleLeafB14_0186
import ScaleLeafB14_0189
import ScaleLeafB14_0192
import ScaleLeafB14_0195
import ScaleLeafB14_0198
import ScaleLeafB14_0201
import ScaleLeafB14_0204
import ScaleLeafB14_0207
import ScaleLeafB14_0210
import ScaleLeafB14_0213
import ScaleLeafB14_0216
namespace LongReplay
open Scale
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem original_B14_0147 :
((((((p_B14_0147.Original ∧
p_B14_0148.Original) ∧
(p_B14_0149.Original ∧
p_B14_0150.Original)) ∧
((p_B14_0151.Original ∧
p_B14_0152.Original) ∧
(p_B14_0153.Original ∧
(p_B14_0154.Original ∧
p_B14_0155.Original)))) ∧
(((p_B14_0156.Original ∧
p_B14_0157.Original) ∧
(p_B14_0158.Original ∧
p_B14_0159.Original)) ∧
((p_B14_0160.Original ∧
p_B14_0161.Original) ∧
(p_B14_0162.Original ∧
(p_B14_0163.Original ∧
p_B14_0164.Original))))) ∧
((((p_B14_0165.Original ∧
p_B14_0166.Original) ∧
(p_B14_0167.Original ∧
p_B14_0168.Original)) ∧
((p_B14_0169.Original ∧
p_B14_0170.Original) ∧
(p_B14_0171.Original ∧
(p_B14_0172.Original ∧
p_B14_0173.Original)))) ∧
(((p_B14_0174.Original ∧
p_B14_0175.Original) ∧
(p_B14_0176.Original ∧
p_B14_0177.Original)) ∧
((p_B14_0178.Original ∧
p_B14_0179.Original) ∧
(p_B14_0180.Original ∧
(p_B14_0181.Original ∧
p_B14_0182.Original)))))) ∧
(((((p_B14_0183.Original ∧
p_B14_0184.Original) ∧
(p_B14_0185.Original ∧
p_B14_0186.Original)) ∧
((p_B14_0187.Original ∧
p_B14_0188.Original) ∧
(p_B14_0189.Original ∧
(p_B14_0190.Original ∧
p_B14_0191.Original)))) ∧
(((p_B14_0192.Original ∧
p_B14_0193.Original) ∧
(p_B14_0194.Original ∧
p_B14_0195.Original)) ∧
((p_B14_0196.Original ∧
p_B14_0197.Original) ∧
(p_B14_0198.Original ∧
(p_B14_0199.Original ∧
p_B14_0200.Original))))) ∧
((((p_B14_0201.Original ∧
p_B14_0202.Original) ∧
(p_B14_0203.Original ∧
p_B14_0204.Original)) ∧
((p_B14_0205.Original ∧
p_B14_0206.Original) ∧
(p_B14_0207.Original ∧
(p_B14_0208.Original ∧
p_B14_0209.Original)))) ∧
(((p_B14_0210.Original ∧
p_B14_0211.Original) ∧
(p_B14_0212.Original ∧
p_B14_0213.Original)) ∧
((p_B14_0214.Original ∧
p_B14_0215.Original) ∧
(p_B14_0216.Original ∧
(p_B14_0217.Original ∧
p_B14_0218.Original))))))) :=
⟨⟨⟨⟨⟨⟨ok_B14_0147.original (by decide +kernel),
ok_B14_0148.original (by decide +kernel)⟩,
⟨ok_B14_0149.original (by decide +kernel),
ok_B14_0150.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0151.original (by decide +kernel),
ok_B14_0152.original (by decide +kernel)⟩,
⟨ok_B14_0153.original (by decide +kernel),
⟨ok_B14_0154.original (by decide +kernel),
ok_B14_0155.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0156.original (by decide +kernel),
ok_B14_0157.original (by decide +kernel)⟩,
⟨ok_B14_0158.original (by decide +kernel),
ok_B14_0159.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0160.original (by decide +kernel),
ok_B14_0161.original (by decide +kernel)⟩,
⟨ok_B14_0162.original (by decide +kernel),
⟨ok_B14_0163.original (by decide +kernel),
ok_B14_0164.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0165.original (by decide +kernel),
ok_B14_0166.original (by decide +kernel)⟩,
⟨ok_B14_0167.original (by decide +kernel),
ok_B14_0168.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0169.original (by decide +kernel),
ok_B14_0170.original (by decide +kernel)⟩,
⟨ok_B14_0171.original (by decide +kernel),
⟨ok_B14_0172.original (by decide +kernel),
ok_B14_0173.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0174.original (by decide +kernel),
ok_B14_0175.original (by decide +kernel)⟩,
⟨ok_B14_0176.original (by decide +kernel),
ok_B14_0177.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0178.original (by decide +kernel),
ok_B14_0179.original (by decide +kernel)⟩,
⟨ok_B14_0180.original (by decide +kernel),
⟨ok_B14_0181.original (by decide +kernel),
ok_B14_0182.original (by decide +kernel)⟩⟩⟩⟩⟩⟩,
⟨⟨⟨⟨⟨ok_B14_0183.original (by decide +kernel),
ok_B14_0184.original (by decide +kernel)⟩,
⟨ok_B14_0185.original (by decide +kernel),
ok_B14_0186.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0187.original (by decide +kernel),
ok_B14_0188.original (by decide +kernel)⟩,
⟨ok_B14_0189.original (by decide +kernel),
⟨ok_B14_0190.original (by decide +kernel),
ok_B14_0191.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0192.original (by decide +kernel),
ok_B14_0193.original (by decide +kernel)⟩,
⟨ok_B14_0194.original (by decide +kernel),
ok_B14_0195.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0196.original (by decide +kernel),
ok_B14_0197.original (by decide +kernel)⟩,
⟨ok_B14_0198.original (by decide +kernel),
⟨ok_B14_0199.original (by decide +kernel),
ok_B14_0200.original (by decide +kernel)⟩⟩⟩⟩⟩,
⟨⟨⟨⟨ok_B14_0201.original (by decide +kernel),
ok_B14_0202.original (by decide +kernel)⟩,
⟨ok_B14_0203.original (by decide +kernel),
ok_B14_0204.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0205.original (by decide +kernel),
ok_B14_0206.original (by decide +kernel)⟩,
⟨ok_B14_0207.original (by decide +kernel),
⟨ok_B14_0208.original (by decide +kernel),
ok_B14_0209.original (by decide +kernel)⟩⟩⟩⟩,
⟨⟨⟨ok_B14_0210.original (by decide +kernel),
ok_B14_0211.original (by decide +kernel)⟩,
⟨ok_B14_0212.original (by decide +kernel),
ok_B14_0213.original (by decide +kernel)⟩⟩,
⟨⟨ok_B14_0214.original (by decide +kernel),
ok_B14_0215.original (by decide +kernel)⟩,
⟨ok_B14_0216.original (by decide +kernel),
⟨ok_B14_0217.original (by decide +kernel),
ok_B14_0218.original (by decide +kernel)⟩⟩⟩⟩⟩⟩⟩
end LongReplay
