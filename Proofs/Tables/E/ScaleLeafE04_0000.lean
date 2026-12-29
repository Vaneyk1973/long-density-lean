import ScalePtsE04
import DPProof
import BlockE04_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_E04_0000 : Params := ⟨[(1, 3599606), (2, 2154844), (3, 877085), (4, 3368466)], 12, 7, 43, 59, 10, 1030352503035240, 320743341165240, [(1206575975127600, 185443134057720), (650246607590580, 98818522803000), (452609589247200, 56940150024450), (452609588034450, 51517625151762), (396164435835168, 34345083434508), (408749755809780, 24532202453220), (404331155941680, 18399151839915), (429313542931350, 14310451431045), (368891636889160, 11448361144836), (343450834345080, 9366840936684)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_E04_0000 : p_E04_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_E04_0000 : (p_E04_0000).Matrix ptsE04 m_E04_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_E04_0000 : Leaf (7/3) (43/59) (9/32) (63/500) 10 3 9 (joinGrid zsE04 96) m_E04_0000 := by
  have hh := Params.leaf (h := (9/32)) leaf_E04_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_E04_0000)
    ok_E04_0000 ptsE04_ok (by rfl) mat_E04_0000 (by rfl) (by rfl)
  rw [show p_E04_0000.a = (7/3) by norm_num [Params.a,p_E04_0000],
      show p_E04_0000.c = (43/59) by norm_num [Params.c,p_E04_0000],
      show ((63:ℤ):ℝ) / ((500:ℤ):ℝ) = (63/500) by norm_num] at hh
  exact hh
def p_E04_0001 : Params := ⟨[(1, 3599606), (2, 6400394)], 2, 7, 43, 59, 10, 283346910000000, 88204410000000, [(275802156268254, 50996861865873), (122811609410721, 47224485000000), (128043247515876, 23612242500000), (165285697500000, 14167345500000), (132228558000000, 9444897000000), (125931960000000, 6746355000000), (117579330000000, 5059766250000), (118061212500000, 3935373750000), (101445190000000, 3148299000000), (94448970000000, 2575881000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_E04_0001 : p_E04_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_E04_0001 : (p_E04_0001).Matrix ptsE04 m_E04_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_E04_0001 : Leaf (7/3) (43/59) (9/32) (63/500) 10 3 9 (joinGrid zsE04 96) m_E04_0001 := by
  have hh := Params.leaf (h := (9/32)) leaf_E04_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_E04_0001)
    ok_E04_0001 ptsE04_ok (by rfl) mat_E04_0001 (by rfl) (by rfl)
  rw [show p_E04_0001.a = (7/3) by norm_num [Params.a,p_E04_0001],
      show p_E04_0001.c = (43/59) by norm_num [Params.c,p_E04_0001],
      show ((63:ℤ):ℝ) / ((500:ℤ):ℝ) = (63/500) by norm_num] at hh
  exact hh
def p_E04_0002 : Params := ⟨[(1, 10000000)], 1, 7, 43, 59, 10, 19209960, 5979960, [(6403320, 9604980), (12806640, 3201660), (10672200, 1600830), (11205810, 960498), (8964648, 640332), (8537760, 457380), (7971480, 343035), (8004150, 266805), (6877640, 213444), (6403320, 174636)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_E04_0002 : p_E04_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_E04_0002 : (p_E04_0002).Matrix ptsE04 m_E04_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_E04_0002 : Leaf (7/3) (43/59) (9/32) (63/500) 10 3 9 (joinGrid zsE04 96) m_E04_0002 := by
  have hh := Params.leaf (h := (9/32)) leaf_E04_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_E04_0002)
    ok_E04_0002 ptsE04_ok (by rfl) mat_E04_0002 (by rfl) (by rfl)
  rw [show p_E04_0002.a = (7/3) by norm_num [Params.a,p_E04_0002],
      show p_E04_0002.c = (43/59) by norm_num [Params.c,p_E04_0002],
      show ((63:ℤ):ℝ) / ((500:ℤ):ℝ) = (63/500) by norm_num] at hh
  exact hh
end LongReplay
