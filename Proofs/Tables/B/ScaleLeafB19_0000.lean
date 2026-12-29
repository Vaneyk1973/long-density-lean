import ScalePtsB19
import DPProof
import BlockB19_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_B19_0000 : Params := ⟨[(1, 410256), (2, 188034), (4, 247922), (8, 479586), (28, 3492963), (56, 1352862), (64, 382948), (72, 889062), (128, 1966964), (160, 589403)], 40320, 1, 10, 11, 10, 23284800000000, 691195637727, [(3977861915412, 477636445440), (2544949756692, 232184383200), (1638323611092, 116092191600), (1500118091892, 98519385888), (1023230965428, 65679590592), (907842932052, 46913993280), (786532309812, 35185494960), (796407970932, 42876307320), (604009851172, 34301045856), (539757133524, 28064492064)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_B19_0000 : p_B19_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_B19_0000 : (p_B19_0000).Matrix ptsB19 m_B19_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_B19_0000 : Leaf (1/3) (10/11) (1/3) (1/100) 10 3 11 (joinGrid zsB19 48) m_B19_0000 := by
  have hh := Params.leaf (h := (1/3)) leaf_B19_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_B19_0000)
    ok_B19_0000 ptsB19_ok (by rfl) mat_B19_0000 (by rfl) (by rfl)
  rw [show p_B19_0000.a = (1/3) by norm_num [Params.a,p_B19_0000],
      show p_B19_0000.c = (10/11) by norm_num [Params.c,p_B19_0000],
      show ((1:ℤ):ℝ) / ((100:ℤ):ℝ) = (1/100) by norm_num] at hh
  exact hh
def p_B19_0001 : Params := ⟨[(1, 410256), (2, 188034), (4, 281048), (8, 1985882), (28, 3893036), (56, 827459), (64, 2414285)], 448, 1, 10, 11, 10, 69854400000000, 2910600000000, [(9114045511725, 1432909336320), (4815309035565, 696553149600), (2095430598765, 348276574800), (1680814041165, 307128141936), (294328965357, 204752094624), (-16540839315, 146251496160), (-352400408595, 109688622120), (-293580143955, 277983644400), (-199623055555, 222386915520), (175785752205, 181952930880)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_B19_0001 : p_B19_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_B19_0001 : (p_B19_0001).Matrix ptsB19 m_B19_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_B19_0001 : Leaf (1/3) (10/11) (1/3) (1/100) 10 3 11 (joinGrid zsB19 48) m_B19_0001 := by
  have hh := Params.leaf (h := (1/3)) leaf_B19_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_B19_0001)
    ok_B19_0001 ptsB19_ok (by rfl) mat_B19_0001 (by rfl) (by rfl)
  rw [show p_B19_0001.a = (1/3) by norm_num [Params.a,p_B19_0001],
      show p_B19_0001.c = (10/11) by norm_num [Params.c,p_B19_0001],
      show ((1:ℤ):ℝ) / ((100:ℤ):ℝ) = (1/100) by norm_num] at hh
  exact hh
def p_B19_0002 : Params := ⟨[(1, 410256), (2, 188034), (4, 320058), (6, 1219044), (28, 3703884), (56, 1536027), (64, 331043), (72, 1108557), (112, 1183095)], 4032, 1, 10, 11, 10, 9979198004160, 360291501495, [(1373859791865, 204701333760), (759754822905, 99507592800), (371200881465, 49753796400), (311969990025, 45821891808), (121332618009, 30547927872), (82860304185, 50784433920), (165241205145, 38088325440), (292532489145, 29624253120), (250835179225, 23699402496), (268439186457, 19390420224)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_B19_0002 : p_B19_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_B19_0002 : (p_B19_0002).Matrix ptsB19 m_B19_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_B19_0002 : Leaf (1/3) (10/11) (1/3) (1/100) 10 3 11 (joinGrid zsB19 48) m_B19_0002 := by
  have hh := Params.leaf (h := (1/3)) leaf_B19_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_B19_0002)
    ok_B19_0002 ptsB19_ok (by rfl) mat_B19_0002 (by rfl) (by rfl)
  rw [show p_B19_0002.a = (1/3) by norm_num [Params.a,p_B19_0002],
      show p_B19_0002.c = (10/11) by norm_num [Params.c,p_B19_0002],
      show ((1:ℤ):ℝ) / ((100:ℤ):ℝ) = (1/100) by norm_num] at hh
  exact hh
def p_B19_0003 : Params := ⟨[(1, 410256), (2, 188034), (4, 476353), (5, 1814019), (10, 52811), (28, 3900482), (56, 910754), (64, 2247290)], 2240, 1, 10, 11, 10, 34927196507280, 1472814526185, [(3384725453109, 716454668160), (1235357638389, 348276574800), (-124581368331, 174138287400), (-331889567751, 187671354948), (-894904204131, 336309584688), (-75913793739, 240221131920), (538977303261, 180165848940), (1330350128541, 140128993620), (1276213952461, 112103194896), (1481689559133, 93397650696)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_B19_0003 : p_B19_0003.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_B19_0003 : (p_B19_0003).Matrix ptsB19 m_B19_0003 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_B19_0003 : Leaf (1/3) (10/11) (1/3) (1/100) 10 3 11 (joinGrid zsB19 48) m_B19_0003 := by
  have hh := Params.leaf (h := (1/3)) leaf_B19_0003
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_B19_0003)
    ok_B19_0003 ptsB19_ok (by rfl) mat_B19_0003 (by rfl) (by rfl)
  rw [show p_B19_0003.a = (1/3) by norm_num [Params.a,p_B19_0003],
      show p_B19_0003.c = (10/11) by norm_num [Params.c,p_B19_0003],
      show ((1:ℤ):ℝ) / ((100:ℤ):ℝ) = (1/100) by norm_num] at hh
  exact hh
def p_B19_0004 : Params := ⟨[(1, 410256), (2, 275172), (3, 71741), (4, 3601874), (7, 1079225), (28, 4561732)], 84, 1, 10, 11, 10, 2910600000000, 202950000000, [(-71397891180, 59704555680), (-250511911020, 33250112280), (-350262336060, 18365134095), (-350262384570, 63437152779), (-219290650992, 42291435186), (-79672003740, 30208167990), (24888666240, 28265397930), (177770076750, 21984198390), (142564996280, 17587358712), (147725202744, 14389657128)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_B19_0004 : p_B19_0004.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_B19_0004 : (p_B19_0004).Matrix ptsB19 m_B19_0004 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_B19_0004 : Leaf (1/3) (10/11) (1/3) (1/100) 10 3 11 (joinGrid zsB19 48) m_B19_0004 := by
  have hh := Params.leaf (h := (1/3)) leaf_B19_0004
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_B19_0004)
    ok_B19_0004 ptsB19_ok (by rfl) mat_B19_0004 (by rfl) (by rfl)
  rw [show p_B19_0004.a = (1/3) by norm_num [Params.a,p_B19_0004],
      show p_B19_0004.c = (10/11) by norm_num [Params.c,p_B19_0004],
      show ((1:ℤ):ℝ) / ((100:ℤ):ℝ) = (1/100) by norm_num] at hh
  exact hh
def p_B19_0005 : Params := ⟨[(1, 833333), (2, 8555556), (8, 611111)], 8, 1, 10, 11, 10, 2494800000000, 363825000000, [(-1756754937630, 103949958420), (-1756755058590, 390390004620), (-706475022750, 195195002310), (176715005670, 117117001386), (133749005922, 78078000924), (236005007490, 55770000660), (276987865410, 41827500495), (363825009450, 34650000000), (299872229300, 27720000000), (301455005670, 22680000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_B19_0005 : p_B19_0005.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_B19_0005 : (p_B19_0005).Matrix ptsB19 m_B19_0005 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_B19_0005 : Leaf (1/3) (10/11) (1/3) (1/100) 10 3 11 (joinGrid zsB19 48) m_B19_0005 := by
  have hh := Params.leaf (h := (1/3)) leaf_B19_0005
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_B19_0005)
    ok_B19_0005 ptsB19_ok (by rfl) mat_B19_0005 (by rfl) (by rfl)
  rw [show p_B19_0005.a = (1/3) by norm_num [Params.a,p_B19_0005],
      show p_B19_0005.c = (10/11) by norm_num [Params.c,p_B19_0005],
      show ((1:ℤ):ℝ) / ((100:ℤ):ℝ) = (1/100) by norm_num] at hh
  exact hh
end LongReplay
