import ScaleGrid

open Frankl.Literature Frankl.Literature.LongAudit Finset
namespace LongReplay.Scale

/-- All positive real arguments up to the inherited endpoint, including off-grid ones. -/
theorem profile_ratio_bound {q : ℕ} {b c : ℝ} (tests : JoinRatioTests q b c)
    (hb : 0 ≤ b) (x : ℝ) (hx : 0 < x) (hxb : x ≤ 1 - b) :
    c ≤ psi q x / x := by
  classical
  apply (le_div_iff₀ hx).mpr
  let offsets : Finset ℝ := {0, 1/3, 1/2, 2/3, 1}
  let site (i : ℕ) (t : ℝ) := ((i : ℝ)+t) / (2:ℝ)^q
  let grid := ((range (2^q)).product offsets).image (fun p => site p.1 p.2)
  let ends := insert (1-b) (insert 0 (grid.filter (fun z => 0 < z ∧ z < 1-b)))
  have h0 : (0 : ℝ) ∈ ends := mem_insert_of_mem (mem_insert_self _ _)
  have he : 1-b ∈ ends := mem_insert_self _ _
  have bound (z : ℝ) (hz : z ∈ ends) : 0 ≤ z ∧ z ≤ 1-b ∧ c*z ≤ psi q z := by
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨hx.le.trans hxb, le_rfl, tests.2⟩
    rcases mem_insert.mp hz with rfl | hz
    · have h := (long_folded_profile_minorizes_dyadic_boundary F B
        (fun _ _ => rfl) (fun _ _ => rfl)).2 q 0 le_rfl (by norm_num)
      rw [mul_zero] at h
      rw [mul_zero]
      exact ⟨le_rfl, hx.le.trans hxb, h⟩
    obtain ⟨hg,pos,lt⟩ := mem_filter.mp hz
    obtain ⟨⟨i,t⟩,hp,rfl⟩ := mem_image.mp hg
    obtain ⟨hi,ht⟩ := mem_product.mp hp
    simp only [offsets,mem_insert,mem_singleton] at ht
    exact ⟨pos.le,lt.le,tests.1 i (mem_range.mp hi) t ht pos lt⟩
  let lo := ends.filter (fun z => z ≤ x)
  let hi := ends.filter (fun z => x ≤ z)
  have plo : lo.Nonempty := ⟨0,mem_filter.mpr ⟨h0,hx.le⟩⟩
  have phi : hi.Nonempty := ⟨1-b,mem_filter.mpr ⟨he,hxb⟩⟩
  let l := lo.max' plo
  let r := hi.min' phi
  have hl : l ∈ ends ∧ l ≤ x := mem_filter.mp (max'_mem lo plo)
  have hr : r ∈ ends ∧ x ≤ r := mem_filter.mp (min'_mem hi phi)
  obtain ⟨hl0,_,cl⟩ := bound _ hl.1
  obtain ⟨_,hrb,cr⟩ := bound _ hr.1
  rcases (hl.2.trans hr.2).eq_or_lt with heq|hne
  · rw [show x=l from le_antisymm (hr.2.trans heq.ge) hl.2]
    exact cl
  have no (i : ℕ) (hi' : i < 2 ^ q) (t : ℝ)
      (ht : t=0 ∨ t=1/3 ∨ t=1/2 ∨ t=2/3 ∨ t=1) :
      ¬ (l < site i t ∧ site i t < r) := by
    rintro ⟨h1,h2⟩
    have hg : site i t ∈ grid := mem_image.mpr
      ⟨(i,t),mem_product.mpr ⟨mem_range.mpr hi',by simpa only [offsets,mem_insert,mem_singleton] using ht⟩,rfl⟩
    have hm : site i t ∈ ends := mem_insert_of_mem (mem_insert_of_mem
      (mem_filter.mpr ⟨hg,hl0.trans_lt h1,h2.trans_le hrb⟩))
    rcases le_total (site i t) x with h|h
    · exact h1.not_ge (le_max' lo _ (mem_filter.mpr ⟨hm,h⟩))
    · exact h2.not_ge (min'_le hi _ (mem_filter.mpr ⟨hm,h⟩))
  have chord : (r-l)*psi q x = (r-x)*psi q l + (x-l)*psi q r :=
    (long_folded_profile_chord_on_exact_knot_grid q l x r hl0 hl.2 hr.2 (by linarith) no).1
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hne)).mp
  rw [chord, show (r-l)*(c*x) = (r-x)*(c*l)+(x-l)*(c*r) by ring]
  exact add_le_add (mul_le_mul_of_nonneg_left cl (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left cr (sub_nonneg.mpr hl.2))

def RatioMin (q : ℕ) (b c : ℝ) : Prop :=
  c ≤ 1 ∧ (∀ x : ℝ, 0 < x → x ≤ 1-b → c ≤ psi q x / x) ∧
  ∃ x : ℝ, 0 < x ∧ x ≤ 1-b ∧ c = psi q x / x

theorem ratio_min {q : ℕ} {b c : ℝ} (tests : JoinRatioTests q b c)
    (hb : 0 ≤ b) (hc : c ≤ 1) (u : ℚ) (hu : 0 < (u:ℝ)) (hb' : (u:ℝ) ≤ 1-b)
    (hc' : c * (u:ℝ) = (joinProfileQ q u : ℝ)) : RatioMin q b c := by
  rw [joinProfile_cast] at hc'
  exact ⟨hc,profile_ratio_bound tests hb,u,hu,hb',(eq_div_iff hu.ne').mpr hc'⟩
