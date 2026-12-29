import ScalePtsC11
import DPProof
import BlockC11_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C11_0000 : Params := ⟨[(1, 3865110), (2, 2369644), (4, 3485869), (8, 279377)], 8, 7, 42, 43, 10, 8260282800000000, 2531796950925900, [(9433813398963030, 1596345082655400), (4644777542681430, 858347187140520), (3390081250712310, 429173593570260), (3357256899642030, 401475474860922), (2955513151606554, 267650316573948), (3055942032530310, 191178797552820), (3094888506964650, 143384098164615), (3357257069330010, 114726150000000), (2894076589374740, 91780920000000), (2702711141598006, 75093480000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C11_0000 : p_C11_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C11_0000 : (p_C11_0000).Matrix ptsC11 m_C11_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C11_0000 : Leaf (7/3) (42/43) (127/384) (139/1000) 10 3 11 (joinGrid zsC11 384) m_C11_0000 := by
  have hh := Params.leaf (h := (127/384)) leaf_C11_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C11_0000)
    ok_C11_0000 ptsC11_ok (by rfl) mat_C11_0000 (by rfl) (by rfl)
  rw [show p_C11_0000.a = (7/3) by norm_num [Params.a,p_C11_0000],
      show p_C11_0000.c = (42/43) by norm_num [Params.c,p_C11_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C11_0001 : Params := ⟨[(1, 3865110), (2, 3038805), (3, 1308208), (4, 1787876)], 12, 7, 42, 43, 10, 917809108219080, 285709171429080, [(991071422584320, 177371675850600), (458956433452440, 105607945050300), (353348491603800, 62809683674430), (416158170653610, 45890455410954), (364591047838248, 30593636940636), (376750227804720, 21852597814740), (366140264866200, 16389448361055), (382420461757950, 12747348725265), (328598322695720, 10197878980212), (305936369406360, 8343719165628)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C11_0001 : p_C11_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C11_0001 : (p_C11_0001).Matrix ptsC11 m_C11_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C11_0001 : Leaf (7/3) (42/43) (127/384) (139/1000) 10 3 11 (joinGrid zsC11 384) m_C11_0001 := by
  have hh := Params.leaf (h := (127/384)) leaf_C11_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C11_0001)
    ok_C11_0001 ptsC11_ok (by rfl) mat_C11_0001 (by rfl) (by rfl)
  rw [show p_C11_0001.a = (7/3) by norm_num [Params.a,p_C11_0001],
      show p_C11_0001.c = (42/43) by norm_num [Params.c,p_C11_0001],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C11_0002 : Params := ⟨[(1, 10000000)], 1, 7, 42, 43, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C11_0002 : p_C11_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C11_0002 : (p_C11_0002).Matrix ptsC11 m_C11_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C11_0002 : Leaf (7/3) (42/43) (127/384) (139/1000) 10 3 11 (joinGrid zsC11 384) m_C11_0002 := by
  have hh := Params.leaf (h := (127/384)) leaf_C11_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C11_0002)
    ok_C11_0002 ptsC11_ok (by rfl) mat_C11_0002 (by rfl) (by rfl)
  rw [show p_C11_0002.a = (7/3) by norm_num [Params.a,p_C11_0002],
      show p_C11_0002.c = (42/43) by norm_num [Params.c,p_C11_0002],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C11_0003 : Params := ⟨[(1, 3865110), (2, 6134890)], 2, 7, 42, 43, 10, 41301414000000, 12856914000000, [(39105101173446, 7981725413277), (15159921892038, 6883569000000), (17445517063128, 3441784500000), (24092491500000, 2065070700000), (19273993200000, 1376713800000), (18356184000000, 983367000000), (17138682000000, 737525250000), (17208922500000, 573630750000), (14786926000000, 458904600000), (13767138000000, 375467400000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C11_0003 : p_C11_0003.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C11_0003 : (p_C11_0003).Matrix ptsC11 m_C11_0003 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C11_0003 : Leaf (7/3) (42/43) (127/384) (139/1000) 10 3 11 (joinGrid zsC11 384) m_C11_0003 := by
  have hh := Params.leaf (h := (127/384)) leaf_C11_0003
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C11_0003)
    ok_C11_0003 ptsC11_ok (by rfl) mat_C11_0003 (by rfl) (by rfl)
  rw [show p_C11_0003.a = (7/3) by norm_num [Params.a,p_C11_0003],
      show p_C11_0003.c = (42/43) by norm_num [Params.c,p_C11_0003],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C11_0004 : Params := ⟨[(1, 8293651), (2, 1706349)], 2, 7, 42, 43, 10, 413014140000000, 128569140000000, [(208146006477486, 171269756761257), (240924919162158, 68835690000000), (214155481849848, 34417845000000), (240924915000000, 20650707000000), (192739932000000, 13767138000000), (183561840000000, 9833670000000), (171386820000000, 7375252500000), (172089225000000, 5736307500000), (147869260000000, 4589046000000), (137671380000000, 3754674000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C11_0004 : p_C11_0004.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C11_0004 : (p_C11_0004).Matrix ptsC11 m_C11_0004 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C11_0004 : Leaf (7/3) (42/43) (127/384) (139/1000) 10 3 11 (joinGrid zsC11 384) m_C11_0004 := by
  have hh := Params.leaf (h := (127/384)) leaf_C11_0004
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C11_0004)
    ok_C11_0004 ptsC11_ok (by rfl) mat_C11_0004 (by rfl) (by rfl)
  rw [show p_C11_0004.a = (7/3) by norm_num [Params.a,p_C11_0004],
      show p_C11_0004.c = (42/43) by norm_num [Params.c,p_C11_0004],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C11_0005 : Params := ⟨[(1, 10000000)], 1, 7, 42, 43, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C11_0005 : p_C11_0005.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C11_0005 : (p_C11_0005).Matrix ptsC11 m_C11_0005 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C11_0005 : Leaf (7/3) (42/43) (127/384) (139/1000) 10 3 11 (joinGrid zsC11 384) m_C11_0005 := by
  have hh := Params.leaf (h := (127/384)) leaf_C11_0005
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C11_0005)
    ok_C11_0005 ptsC11_ok (by rfl) mat_C11_0005 (by rfl) (by rfl)
  rw [show p_C11_0005.a = (7/3) by norm_num [Params.a,p_C11_0005],
      show p_C11_0005.c = (42/43) by norm_num [Params.c,p_C11_0005],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
