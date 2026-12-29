import ScalePtsC10
import DPProof
import BlockC10_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C10_0000 : Params := ⟨[(1, 3841516), (2, 2406179), (4, 3550074), (8, 202231)], 8, 7, 62, 65, 10, 12486474000000000, 3844674089984700, [(14257714778757450, 2398349482729200), (7062666573896010, 1300194686290500), (5157849042125010, 650097343145250), (5112374805395550, 611697939382530), (4500094116828618, 407798626255020), (4654768833909810, 291284733039300), (4713696860759370, 218463549779475), (5112374750967330, 173423250000000), (4402816862864420, 138738600000000), (4107964350580398, 113513400000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C10_0000 : p_C10_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C10_0000 : (p_C10_0000).Matrix ptsC10 m_C10_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C10_0000 : Leaf (7/3) (62/65) (21/64) (139/1000) 10 3 11 (joinGrid zsC10 192) m_C10_0000 := by
  have hh := Params.leaf (h := (21/64)) leaf_C10_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C10_0000)
    ok_C10_0000 ptsC10_ok (by rfl) mat_C10_0000 (by rfl) (by rfl)
  rw [show p_C10_0000.a = (7/3) by norm_num [Params.a,p_C10_0000],
      show p_C10_0000.c = (62/65) by norm_num [Params.c,p_C10_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C10_0001 : Params := ⟨[(1, 3841516), (2, 3086299), (3, 1321380), (4, 1750805)], 12, 7, 62, 65, 10, 1248647400000000, 388697400000000, [(1349498132392410, 239834948272920), (629993311906266, 144173303123850), (485820001845486, 85836132407025), (571656120858900, 62432370000000), (499161114052524, 41621580000000), (514408077767430, 29729700000000), (498996041977620, 22297275000000), (520269750000000, 17342325000000), (447046600000000, 13873860000000), (416215800000000, 11351340000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C10_0001 : p_C10_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C10_0001 : (p_C10_0001).Matrix ptsC10 m_C10_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C10_0001 : Leaf (7/3) (62/65) (21/64) (139/1000) 10 3 11 (joinGrid zsC10 192) m_C10_0001 := by
  have hh := Params.leaf (h := (21/64)) leaf_C10_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C10_0001)
    ok_C10_0001 ptsC10_ok (by rfl) mat_C10_0001 (by rfl) (by rfl)
  rw [show p_C10_0001.a = (7/3) by norm_num [Params.a,p_C10_0001],
      show p_C10_0001.c = (62/65) by norm_num [Params.c,p_C10_0001],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C10_0002 : Params := ⟨[(1, 3841516), (2, 6158484)], 2, 7, 62, 65, 10, 156080925000000, 48587175000000, [(148149162931770, 29979368534115), (58211060371002, 26013487500000), (66337007387112, 13006743750000), (91047206250000, 7804046250000), (72837765000000, 5202697500000), (69369300000000, 3716212500000), (64768275000000, 2787159375000), (65033718750000, 2167790625000), (55880825000000, 1734232500000), (52026975000000, 1418917500000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C10_0002 : p_C10_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C10_0002 : (p_C10_0002).Matrix ptsC10 m_C10_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C10_0002 : Leaf (7/3) (62/65) (21/64) (139/1000) 10 3 11 (joinGrid zsC10 192) m_C10_0002 := by
  have hh := Params.leaf (h := (21/64)) leaf_C10_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C10_0002)
    ok_C10_0002 ptsC10_ok (by rfl) mat_C10_0002 (by rfl) (by rfl)
  rw [show p_C10_0002.a = (7/3) by norm_num [Params.a,p_C10_0002],
      show p_C10_0002.c = (62/65) by norm_num [Params.c,p_C10_0002],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C10_0003 : Params := ⟨[(1, 8252688), (2, 1747312)], 2, 7, 62, 65, 10, 39020231250000, 12146793750000, [(19824795580590, 16101089709705), (22761801242334, 6503371875000), (20232712357704, 3251685937500), (22761801562500, 1951011562500), (18209441250000, 1300674375000), (17342325000000, 929053125000), (16192068750000, 696789843750), (16258429687500, 541947656250), (13970206250000, 433558125000), (13006743750000, 354729375000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C10_0003 : p_C10_0003.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C10_0003 : (p_C10_0003).Matrix ptsC10 m_C10_0003 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C10_0003 : Leaf (7/3) (62/65) (21/64) (139/1000) 10 3 11 (joinGrid zsC10 192) m_C10_0003 := by
  have hh := Params.leaf (h := (21/64)) leaf_C10_0003
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C10_0003)
    ok_C10_0003 ptsC10_ok (by rfl) mat_C10_0003 (by rfl) (by rfl)
  rw [show p_C10_0003.a = (7/3) by norm_num [Params.a,p_C10_0003],
      show p_C10_0003.c = (62/65) by norm_num [Params.c,p_C10_0003],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C10_0004 : Params := ⟨[(1, 10000000)], 1, 7, 62, 65, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C10_0004 : p_C10_0004.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C10_0004 : (p_C10_0004).Matrix ptsC10 m_C10_0004 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C10_0004 : Leaf (7/3) (62/65) (21/64) (139/1000) 10 3 11 (joinGrid zsC10 192) m_C10_0004 := by
  have hh := Params.leaf (h := (21/64)) leaf_C10_0004
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C10_0004)
    ok_C10_0004 ptsC10_ok (by rfl) mat_C10_0004 (by rfl) (by rfl)
  rw [show p_C10_0004.a = (7/3) by norm_num [Params.a,p_C10_0004],
      show p_C10_0004.c = (62/65) by norm_num [Params.c,p_C10_0004],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
