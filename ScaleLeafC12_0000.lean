import ScalePtsC12
import DPProof
import BlockC12_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C12_0000 : Params := ⟨[(1, 3876976), (2, 2351460), (4, 3453976), (8, 317587)], 8, 7, 254, 257, 10, 49369592263040280, 15096353107982580, [(56387654532850410, 9570237173703360), (27676942954110450, 5124922941766320), (20194216977245850, 2562461470883160), (19989557432085780, 2390083901822232), (17598559050683226, 1593389267881488), (18193084377271650, 1138135191343920), (18425720777756490, 853601393507940), (19989559045722420, 685688781431115), (17240302578568300, 548551025144892), (16107868116020142, 448814475118548)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C12_0000 : p_C12_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C12_0000 : (p_C12_0000).Matrix ptsC12 m_C12_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C12_0000 : Leaf (7/3) (254/257) (85/256) (139/1000) 10 3 11 (joinGrid zsC12 768) m_C12_0000 := by
  have hh := Params.leaf (h := (85/256)) leaf_C12_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C12_0000)
    ok_C12_0000 ptsC12_ok (by rfl) mat_C12_0000 (by rfl) (by rfl)
  rw [show p_C12_0000.a = (7/3) by norm_num [Params.a,p_C12_0000],
      show p_C12_0000.c = (254/257) by norm_num [Params.c,p_C12_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C12_0001 : Params := ⟨[(1, 3876976), (2, 3015111), (3, 3107912)], 6, 7, 254, 257, 10, 5485510251448920, 1707610629238920, [(5755577124712800, 1063359685967040), (2565498060408360, 630110294550660), (1935387754592600, 457125854287410), (2638231803652830, 274275512572446), (2335245113465880, 182850341714964), (2438004556199520, 130607386939260), (2276300172369960, 97955540204445), (2285629271437050, 76187642381235), (1963948114716280, 60950113904988), (1828503417149640, 49868275013172)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C12_0001 : p_C12_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C12_0001 : (p_C12_0001).Matrix ptsC12 m_C12_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C12_0001 : Leaf (7/3) (254/257) (85/256) (139/1000) 10 3 11 (joinGrid zsC12 768) m_C12_0001 := by
  have hh := Params.leaf (h := (85/256)) leaf_C12_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C12_0001)
    ok_C12_0001 ptsC12_ok (by rfl) mat_C12_0001 (by rfl) (by rfl)
  rw [show p_C12_0001.a = (7/3) by norm_num [Params.a,p_C12_0001],
      show p_C12_0001.c = (254/257) by norm_num [Params.c,p_C12_0001],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C12_0002 : Params := ⟨[(1, 10000000)], 1, 7, 254, 257, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C12_0002 : p_C12_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C12_0002 : (p_C12_0002).Matrix ptsC12 m_C12_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C12_0002 : Leaf (7/3) (254/257) (85/256) (139/1000) 10 3 11 (joinGrid zsC12 768) m_C12_0002 := by
  have hh := Params.leaf (h := (85/256)) leaf_C12_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C12_0002)
    ok_C12_0002 ptsC12_ok (by rfl) mat_C12_0002 (by rfl) (by rfl)
  rw [show p_C12_0002.a = (7/3) by norm_num [Params.a,p_C12_0002],
      show p_C12_0002.c = (254/257) by norm_num [Params.c,p_C12_0002],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C12_0003 : Params := ⟨[(1, 3876976), (2, 6123024)], 2, 7, 254, 257, 10, 154279991250000, 48026553750000, [(145892672664354, 29906991167823), (56171681071506, 25713331875000), (64963707837336, 12856665937500), (89996661562500, 7713999562500), (71997329250000, 5142666375000), (68568885000000, 3673333125000), (64020948750000, 2754999843750), (64283329687500, 2142777656250), (55236046250000, 1714222125000), (51426663750000, 1402545375000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C12_0003 : p_C12_0003.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C12_0003 : (p_C12_0003).Matrix ptsC12 m_C12_0003 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C12_0003 : Leaf (7/3) (254/257) (85/256) (139/1000) 10 3 11 (joinGrid zsC12 768) m_C12_0003 := by
  have hh := Params.leaf (h := (85/256)) leaf_C12_0003
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C12_0003)
    ok_C12_0003 ptsC12_ok (by rfl) mat_C12_0003 (by rfl) (by rfl)
  rw [show p_C12_0003.a = (7/3) by norm_num [Params.a,p_C12_0003],
      show p_C12_0003.c = (254/257) by norm_num [Params.c,p_C12_0003],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C12_0004 : Params := ⟨[(1, 8313648), (2, 1686352)], 2, 7, 254, 257, 10, 154279991250000, 48026553750000, [(77443700930442, 64131477034779), (89996659321338, 25713331875000), (79997031503928, 12856665937500), (89996661562500, 7713999562500), (71997329250000, 5142666375000), (68568885000000, 3673333125000), (64020948750000, 2754999843750), (64283329687500, 2142777656250), (55236046250000, 1714222125000), (51426663750000, 1402545375000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C12_0004 : p_C12_0004.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C12_0004 : (p_C12_0004).Matrix ptsC12 m_C12_0004 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C12_0004 : Leaf (7/3) (254/257) (85/256) (139/1000) 10 3 11 (joinGrid zsC12 768) m_C12_0004 := by
  have hh := Params.leaf (h := (85/256)) leaf_C12_0004
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C12_0004)
    ok_C12_0004 ptsC12_ok (by rfl) mat_C12_0004 (by rfl) (by rfl)
  rw [show p_C12_0004.a = (7/3) by norm_num [Params.a,p_C12_0004],
      show p_C12_0004.c = (254/257) by norm_num [Params.c,p_C12_0004],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C12_0005 : Params := ⟨[(1, 10000000)], 1, 7, 254, 257, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C12_0005 : p_C12_0005.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C12_0005 : (p_C12_0005).Matrix ptsC12 m_C12_0005 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C12_0005 : Leaf (7/3) (254/257) (85/256) (139/1000) 10 3 11 (joinGrid zsC12 768) m_C12_0005 := by
  have hh := Params.leaf (h := (85/256)) leaf_C12_0005
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C12_0005)
    ok_C12_0005 ptsC12_ok (by rfl) mat_C12_0005 (by rfl) (by rfl)
  rw [show p_C12_0005.a = (7/3) by norm_num [Params.a,p_C12_0005],
      show p_C12_0005.c = (254/257) by norm_num [Params.c,p_C12_0005],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
