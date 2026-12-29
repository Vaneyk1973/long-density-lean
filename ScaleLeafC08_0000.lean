import ScalePtsC08
import DPProof
import BlockC08_0000
open Frankl.Literature.LongAudit
namespace LongReplay
open Scale
def p_C08_0000 : Params := ⟨[(1, 3766667), (2, 2998820), (4, 3234513)], 4, 7, 15, 17, 10, 326569320000000, 101659320000000, [(365232607461414, 61503894042822), (180720957349548, 36823341484314), (138406630866966, 18411670742157), (143897620987890, 16328466000000), (124438326592734, 10885644000000), (127019250939735, 7775460000000), (126955765283490, 5831595000000), (136070550000000, 4535685000000), (116919880000000, 3628548000000), (108856440000000, 2968812000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C08_0000 : p_C08_0000.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C08_0000 : (p_C08_0000).Matrix ptsC08 m_C08_0000 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C08_0000 : Leaf (7/3) (15/17) (5/16) (139/1000) 10 3 10 (joinGrid zsC08 48) m_C08_0000 := by
  have hh := Params.leaf (h := (5/16)) leaf_C08_0000
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C08_0000)
    ok_C08_0000 ptsC08_ok (by rfl) mat_C08_0000 (by rfl) (by rfl)
  rw [show p_C08_0000.a = (7/3) by norm_num [Params.a,p_C08_0000],
      show p_C08_0000.c = (15/17) by norm_num [Params.c,p_C08_0000],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C08_0001 : Params := ⟨[(1, 3766667), (2, 6233333)], 2, 7, 15, 17, 10, 163284660000000, 50829660000000, [(156208985957178, 30751947021411), (63953160901245, 27214110000000), (70756687067220, 13607055000000), (95249385000000, 8164233000000), (76199508000000, 5442822000000), (72570960000000, 3887730000000), (67757580000000, 2915797500000), (68035275000000, 2267842500000), (58459940000000, 1814274000000), (54428220000000, 1484406000000)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C08_0001 : p_C08_0001.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C08_0001 : (p_C08_0001).Matrix ptsC08 m_C08_0001 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C08_0001 : Leaf (7/3) (15/17) (5/16) (139/1000) 10 3 10 (joinGrid zsC08 48) m_C08_0001 := by
  have hh := Params.leaf (h := (5/16)) leaf_C08_0001
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C08_0001)
    ok_C08_0001 ptsC08_ok (by rfl) mat_C08_0001 (by rfl) (by rfl)
  rw [show p_C08_0001.a = (7/3) by norm_num [Params.a,p_C08_0001],
      show p_C08_0001.c = (15/17) by norm_num [Params.c,p_C08_0001],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
def p_C08_0002 : Params := ⟨[(1, 9707904), (2, 292096)], 2, 7, 15, 17, 10, 5102645625000, 1588426875000, [(1849928112648, 2476799693676), (3336008056920, 850440937500), (2805578372520, 425220468750), (2976543281250, 255132281250), (2381234625000, 170088187500), (2267842500000, 121491562500), (2117424375000, 91118671875), (2126102343750, 70870078125), (1826873125000, 56696062500), (1700881875000, 46387687500)]⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok_C08_0002 : p_C08_0002.Ok :=
  ⟨by rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem mat_C08_0002 : (p_C08_0002).Matrix ptsC08 m_C08_0002 := by rfl

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem real_C08_0002 : Leaf (7/3) (15/17) (5/16) (139/1000) 10 3 10 (joinGrid zsC08 48) m_C08_0002 := by
  have hh := Params.leaf (h := (5/16)) leaf_C08_0002
    (dp_sound _ _ _ _ _ _ _ (by decide) leaf_C08_0002)
    ok_C08_0002 ptsC08_ok (by rfl) mat_C08_0002 (by rfl) (by rfl)
  rw [show p_C08_0002.a = (7/3) by norm_num [Params.a,p_C08_0002],
      show p_C08_0002.c = (15/17) by norm_num [Params.c,p_C08_0002],
      show ((139:ℤ):ℝ) / ((1000:ℤ):ℝ) = (139/1000) by norm_num] at hh
  exact hh
end LongReplay
