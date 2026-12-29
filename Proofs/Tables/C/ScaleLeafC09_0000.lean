import ScalePtsC09
import DPProof
import BlockC09_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C09_0000 : Params := ⟨[(1, 3794872), (2, 2479923), (4, 3680176), (8, 45030)], 8, 7, 10, 11, 10, 2113095811309560, 656276511184560, [(2411532986926140, 400946366288160), (1208693779205220, 220987361756700), (883602123479460, 110493680878350), (877212749376810, 105179027091138), (771990469780068, 70119351394092), (799118138802060, 50085250995780), (809100148766580, 37563938246835), (877212746175150, 29348552934855), (754110931537040, 23478842347884), (702418965314220, 19209961920996)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C09_0000 : p_C09_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C09_0000 : (p_C09_0000).Matrix ptsC09 m_C09_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C09_0000 : Leaf (7/3) (10/11) (31/96) (139/1000) 10 3 11 (joinGrid zsC09 96) m_C09_0000 := by
  have hh := Params.leaf (h := (31/96)) leaf_C09_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C09_0000)
    ok_C09_0000 ptsC09_ok (by rfl) mat_C09_0000 (by rfl) (by rfl)
  rw [show p_C09_0000.a = (7/3) by norm_num [Params.a,p_C09_0000],
      show p_C09_0000.c = (10/11) by norm_num [Params.c,p_C09_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C09_0001 : Params := ⟨[(1, 3794872), (2, 3181701), (3, 3023427)], 6, 7, 10, 11, 10, 9604980000000, 2989980000000, [(10129671562626, 1822483483128), (4662221695362, 1116830735559), (3545391187800, 800415000000), (4722906337380, 480249000000), (4130324534952, 320166000000), (4268880000000, 228690000000), (3985740000000, 171517500000), (4002075000000, 133402500000), (3438820000000, 106722000000), (3201660000000, 87318000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C09_0001 : p_C09_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C09_0001 : (p_C09_0001).Matrix ptsC09 m_C09_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C09_0001 : Leaf (7/3) (10/11) (31/96) (139/1000) 10 3 11 (joinGrid zsC09 96) m_C09_0001 := by
  have hh := Params.leaf (h := (31/96)) leaf_C09_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C09_0001)
    ok_C09_0001 ptsC09_ok (by rfl) mat_C09_0001 (by rfl) (by rfl)
  rw [show p_C09_0001.a = (7/3) by norm_num [Params.a,p_C09_0001],
      show p_C09_0001.c = (10/11) by norm_num [Params.c,p_C09_0001],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C09_0002 : Params := ⟨[(1, 3794872), (2, 6205128)], 2, 7, 10, 11, 10, 1200622500000, 373747500000, [(1145209129218, 227810435391), (461777895810, 200103750000), (516507120360, 100051875000), (700363125000, 60031125000), (560290500000, 40020750000), (533610000000, 28586250000), (498217500000, 21439687500), (500259375000, 16675312500), (429852500000, 13340250000), (400207500000, 10914750000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C09_0002 : p_C09_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C09_0002 : (p_C09_0002).Matrix ptsC09 m_C09_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C09_0002 : Leaf (7/3) (10/11) (31/96) (139/1000) 10 3 11 (joinGrid zsC09 96) m_C09_0002 := by
  have hh := Params.leaf (h := (31/96)) leaf_C09_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C09_0002)
    ok_C09_0002 ptsC09_ok (by rfl) mat_C09_0002 (by rfl) (by rfl)
  rw [show p_C09_0002.a = (7/3) by norm_num [Params.a,p_C09_0002],
      show p_C09_0002.c = (10/11) by norm_num [Params.c,p_C09_0002],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C09_0003 : Params := ⟨[(1, 9711286), (2, 288714)], 2, 7, 10, 11, 10, 4802490000000, 1494990000000, [(1739484609786, 2331917695107), (3138635177370, 800415000000), (2640038967720, 400207500000), (2801452500000, 240124500000), (2241162000000, 160083000000), (2134440000000, 114345000000), (1992870000000, 85758750000), (2001037500000, 66701250000), (1719410000000, 53361000000), (1600830000000, 43659000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C09_0003 : p_C09_0003.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C09_0003 : (p_C09_0003).Matrix ptsC09 m_C09_0003 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C09_0003 : Leaf (7/3) (10/11) (31/96) (139/1000) 10 3 11 (joinGrid zsC09 96) m_C09_0003 := by
  have hh := Params.leaf (h := (31/96)) leaf_C09_0003
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C09_0003)
    ok_C09_0003 ptsC09_ok (by rfl) mat_C09_0003 (by rfl) (by rfl)
  rw [show p_C09_0003.a = (7/3) by norm_num [Params.a,p_C09_0003],
      show p_C09_0003.c = (10/11) by norm_num [Params.c,p_C09_0003],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
