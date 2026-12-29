import LongSolution

namespace Frankl.Literature.LongTargets
open Finset
open LongAudit

-- Sufficient targets for this route. Any other proof of Covered can be used directly.
abbrev A_tail : Prop := Tail (4/3) (5/24) (1/3) (67/2000)
abbrev B_tail : Prop := Tail (1/3) (5/24) (1/3) (1/100)
abbrev D_left : Prop := Cap (1/3) (5/16) (15/17) (7/1000)
abbrev D_right : Prop := Cap (1/3) (1/3) (10/11) (7/1000)
abbrev G_cap : Prop := Cap (4/3) (7/24) (101/112) (11/400)

theorem tail_of_cover (a h M : ℝ) (c : Covered a h 0 M) (hh : h ≤ 1/3) (l : ℝ) (hl : 0 ≤ l) :
    Tail a l h M := by
  intro u hlo hhi
  have hn := hl.trans hlo.le
  obtain ⟨v, t, _, hv, huv, ht, ht', hratio, cap⟩ :=
    c u u hn hhi le_rfl (hhi.trans hh) hn
  exact ⟨v,t,huv,hv,ht,ht',hratio,cap⟩

theorem coverA (suffix : A_tail) : Covered (4/3) (1/3) 0 (67/2000) := by
  have early : Cap (4/3) (1/6) 0 (67/2000) :=
    (long_analytic_early_unit_cut_caps_for_tables_a_b_c_e F B
      (fun _ _ => rfl) (fun _ _ => rfl)).2.1
  have mid := (long_analytic_table_a_cap_and_tail_through_five_twentyfourths F B
    (fun _ _ => rfl) (fun _ _ => rfl) Cap (fun _ _ _ _ => Iff.rfl)
    Tail (fun _ _ _ _ => Iff.rfl)).2
  intro u β _ hu hub _ _
  by_cases small : u ≤ 1/6
  · exact ⟨1/6,0,by norm_num, by norm_num,small,le_rfl,by norm_num,
      fun d m _ => by simp, early⟩
  have hpos : 0 < u := by linarith
  have h : ∃ v t : ℝ, u ≤ v ∧ v ≤ 1/3 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      (∀ d m : ℕ, (m : ℝ) ≤ (1-u)*2^d → t*m ≤ (B d m : ℝ)) ∧ Cap (4/3) v t (67/2000) := by
    rcases le_or_gt u (5/24) with hm | hm
    · exact mid u (lt_of_not_ge small) hm
    · exact suffix u hm hu
  obtain ⟨v,t,huv,hv,ht,ht',hratio,cap⟩ := h
  exact ⟨v,t,hpos.trans_le huv,hv,huv,ht,ht',
    fun d m hm => hratio d m (hm.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))),cap⟩

theorem coverB (suffix : B_tail) : Covered (1/3) (1/3) 0 (1/100) := by
  have early : Covered (1/3) (5/24) 0 (1/100) :=
    (long_analytic_table_b_caps_and_covered_through_five_twentyfourths F B
      (fun _ _ => rfl) (fun _ _ => rfl)).2.2.2
  intro u β h0 hu hub hβ hb
  rcases le_or_gt u (5/24) with hm | hm
  · exact early u β h0 hm hub hβ hb
  obtain ⟨v,t,huv,hv,ht,ht',hratio,cap⟩ := suffix u hm hu
  exact ⟨v,t,by linarith,hv,huv,ht,ht',
    fun d m h => hratio d m (h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))),cap⟩

theorem coverD (p : D_left) (q : D_right) : Covered (1/3) (1/3) (7/24) (7/1000) := by
  have ratios := long_dyadic_boundary_coefficient_ratios F B (fun _ _ => rfl) (fun _ _ => rfl)
  intro u β _ hu hub _ hb
  rcases le_or_gt u (5/16) with hm | hm
  · exact ⟨5/16,15/17,by norm_num,by norm_num,hm,by norm_num,by norm_num,
      fun d m h => (ratios d m).2.1 (h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))),p⟩
  · exact ⟨1/3,10/11,by norm_num,le_rfl,hu,by norm_num,by norm_num,
      fun d m h => (ratios d m).2.2.2 (h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))),q⟩

theorem coverG (p : G_cap) : Covered (4/3) (7/24) (3/10) (11/400) := by
  have ratios := long_dyadic_boundary_coefficient_ratios F B (fun _ _ => rfl) (fun _ _ => rfl)
  intro u β _ hu _ _ hb
  exact ⟨7/24,101/112,by norm_num,by norm_num,hu,by norm_num,by norm_num,
    fun d m h => (ratios d m).2.2.1 (h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))),p⟩

theorem main_of_five {α : Type} [DecidableEq α]
    (a : A_tail) (b : B_tail) (dl : D_left) (dr : D_right) (g : G_cap)
     (F : Finset (Finset α)) (hc : Frankl.UC F) (hpos : 1 ≤ (F.biUnion id).card) : ((3 * 2 ^ (F.biUnion id).card ≤ 50 * (F ∪ ({∅} : Finset (Finset α))).card) → ((∃ x ∈ (F.biUnion id), F.card < 2 * (F.filter (fun A => x ∈ A)).card) ∨ (∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))))) ∧ (∀ V : Finset α → ℝ, (∀ A ∈ F, 0 < V A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → V A ≤ V B) → V (F.biUnion id) = 1 → ((3 * (2 : ℝ) ^ (F.biUnion id).card ≤ 50 * (∑ A ∈ F, V A)) → ((∃ x ∈ (F.biUnion id), (∑ A ∈ F, V A) < 2 * (∑ A ∈ F.filter (fun A => x ∈ A), V A)) ∨ ((∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))) ∧ (∀ A ∈ F, ∀ B ∈ F, V A = V B))))) := by
  exact longMain (coverA a) (coverB b) (coverD dl dr) (coverG g) F hc hpos

theorem margin_of_five {α : Type} [DecidableEq α]
    (a : A_tail) (b : B_tail) (dl : D_left) (dr : D_right) (g : G_cap)
    (F : Finset (Finset α)) (n m : ℕ) : UC F → (∀ x, x ∈ F.biUnion id → 2 * freq F x < F.card) → (F.biUnion id).card = n → 9 ≤ n → m = (F ∪ {∅}).card → (((m : ℚ) ≤ (5759 : ℚ) / 96000 * (2 : ℚ) ^ n - (4 * (n : ℚ) + (4 : ℚ) / 3 - 20 + Finset.sum (Finset.Icc 5 (n - 2)) (fun t : ℕ => (((4 : ℚ) / 3 + (t : ℚ) - 5) * ((2 ^ (n - t) % 3 : ℕ) : ℚ)))) / (3 * ((4 : ℚ) / 3)) - (((if m % 2 = 1 then (1 : ℚ) else 2) - 1) * ((n : ℚ) - 1)) / ((4 : ℚ) / 3)) ∧ ((n = 16 → m % 2 = 1 → m ≤ 3897) ∧ (n = 16 → m % 2 = 0 → m ≤ 3886))) := by
  exact longMargin (coverA a) (coverB b) (coverD dl dr) (coverG g) F n m

theorem padding_of_five {α : Type} [DecidableEq α]
    (a : A_tail) (b : B_tail) (dl : D_left) (dr : D_right) (g : G_cap)
    (F : Finset (Finset α)) (s d : ℕ) (hUC : Frankl.UC F) (hGround : (F.biUnion id).Nonempty)
    (hs : s = F.card) (hMax : ∀ i ∈ F.biUnion id, Frankl.freq F i ≤ d)
    (hAttained : ∃ i ∈ F.biUnion id, Frankl.freq F i = d)
    (hStrict : ∀ i ∈ F.biUnion id, 2 * Frankl.freq F i < s) :
      192000 * (s - d) < 5759 * 2 ^ (F.biUnion id).card := by
  exact longPadding (coverA a) (coverB b) (coverD dl dr) (coverG g) F s d hUC hGround hs hMax hAttained hStrict

end Frankl.Literature.LongTargets
#print axioms Frankl.Literature.LongTargets.tail_of_cover
#print axioms Frankl.Literature.LongTargets.coverA
#print axioms Frankl.Literature.LongTargets.coverB
#print axioms Frankl.Literature.LongTargets.coverD
#print axioms Frankl.Literature.LongTargets.coverG
#print axioms Frankl.Literature.LongTargets.main_of_five
#print axioms Frankl.Literature.LongTargets.margin_of_five
#print axioms Frankl.Literature.LongTargets.padding_of_five

