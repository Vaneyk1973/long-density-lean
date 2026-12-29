import CertificateConsequences
import JoinCoverage

open Finset
namespace Frankl.Literature.Original
theorem longMain {α : Type} [DecidableEq α]
    (six : LongAudit.SixCovered)
     (F : Finset (Finset α)) (hc : Frankl.UC F) (hpos : 1 ≤ (F.biUnion id).card) : ((3 * 2 ^ (F.biUnion id).card ≤ 50 * (F ∪ ({∅} : Finset (Finset α))).card) → ((∃ x ∈ (F.biUnion id), F.card < 2 * (F.filter (fun A => x ∈ A)).card) ∨ (∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))))) ∧ (∀ V : Finset α → ℝ, (∀ A ∈ F, 0 < V A) → (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → V A ≤ V B) → V (F.biUnion id) = 1 → ((3 * (2 : ℝ) ^ (F.biUnion id).card ≤ 50 * (∑ A ∈ F, V A)) → ((∃ x ∈ (F.biUnion id), (∑ A ∈ F, V A) < 2 * (∑ A ∈ F.filter (fun A => x ∈ A), V A)) ∨ ((∃ P : Finset (Finset α), (∀ B ∈ P, B.Nonempty) ∧ (∀ B ∈ P, ∀ C ∈ P, B ≠ C → B ∩ C = ∅) ∧ P.biUnion id = (F.biUnion id) ∧ (∀ A : Finset α, A ∈ F ↔ (∃ S : Finset (Finset α), S ⊆ P ∧ A = S.biUnion id))) ∧ (∀ A ∈ F, ∀ B ∈ F, V A = V B))))) := by
  exact long_both_strict_clauses_from_covered LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl)
    LongAudit.Cap LongAudit.Covered (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    six.1 six.2.1 six.2.2.1 six.2.2.2.1 six.2.2.2.2.1 six.2.2.2.2.2 F hc hpos
theorem longMargin {α : Type} [DecidableEq α]
    (six : LongAudit.SixCovered)
    (F : Finset (Finset α)) (n m : ℕ) : UC F → (∀ x, x ∈ F.biUnion id → 2 * freq F x < F.card) → (F.biUnion id).card = n → 9 ≤ n → m = (F ∪ {∅}).card → (((m : ℚ) ≤ (5759 : ℚ) / 96000 * (2 : ℚ) ^ n - (4 * (n : ℚ) + (4 : ℚ) / 3 - 20 + Finset.sum (Finset.Icc 5 (n - 2)) (fun t : ℕ => (((4 : ℚ) / 3 + (t : ℚ) - 5) * ((2 ^ (n - t) % 3 : ℕ) : ℚ)))) / (3 * ((4 : ℚ) / 3)) - (((if m % 2 = 1 then (1 : ℚ) else 2) - 1) * ((n : ℚ) - 1)) / ((4 : ℚ) / 3)) ∧ ((n = 16 → m % 2 = 1 → m ≤ 3897) ∧ (n = 16 → m % 2 = 0 → m ≤ 3886))) := by
  intro hUC hStrict hn hge hm
  exact long_quantitative_conclusion_from_same_covered LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl)
    LongAudit.Cap LongAudit.Covered (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    six.1 six.2.1 six.2.2.1 six.2.2.2.1 six.2.2.2.2.1 six.2.2.2.2.2 F n m hUC hStrict hn hge hm
theorem longPadding {α : Type} [DecidableEq α]
    (six : LongAudit.SixCovered)
    (F : Finset (Finset α)) (s d : ℕ) (hUC : Frankl.UC F) (hGround : (F.biUnion id).Nonempty)
    (hs : s = F.card) (hMax : ∀ i ∈ F.biUnion id, Frankl.freq F i ≤ d)
    (hAttained : ∃ i ∈ F.biUnion id, Frankl.freq F i = d)
    (hStrict : ∀ i ∈ F.biUnion id, 2 * Frankl.freq F i < s) :
      192000 * (s - d) < 5759 * 2 ^ (F.biUnion id).card := by
  exact long_padding_from_covered LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl)
    LongAudit.Cap LongAudit.Covered (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    six.1 six.2.1 six.2.2.1 six.2.2.2.1 six.2.2.2.2.1 six.2.2.2.2.2 F s d hUC hGround hs hMax hAttained hStrict
end Frankl.Literature.Original


open Finset
namespace Frankl.Literature.Original
open LongAudit
theorem weighted_seven_of_rows
    (six : SixCovered)
    {α : Type} [DecidableEq α] (I : Finset α) (D : Finset (Finset α))
    (K : Finset α → α → Finset (Finset α))
    (hD : ∀ X ∈ D, X ⊆ I) (hMeet : ∀ X ∈ D, ∀ Y ∈ D, X ∩ Y ∈ D)
    (hK : ∀ A k y, y ∈ K A k ↔ y ⊆ (I \ A).erase k ∧ ∃ X ∈ D, k ∉ X ∧ A ∪ y ⊆ X)
    (A R : Finset α) (i j : α) (E : Finset (Finset α)) (W : Finset α → ℝ)
    (S : ℝ → ℝ) (u v : ℝ)
    (hAI : A ⊆ I) (hR : R = (I \ A).erase i)
    (hi : i ∈ I \ A ∧ 3 * (K A i).card < 2 ^ ((I \ A).erase i).card ∧
        ∀ x ∈ I \ A, (K A i).card ≤ (K A x).card)
    (hNext : R.Nonempty → j ∈ R ∧
      (j ∈ I \ insert i A ∧ 3 * (K (insert i A) j).card < 2 ^ ((I \ insert i A).erase j).card ∧
        ∀ x ∈ I \ insert i A, (K (insert i A) j).card ≤ (K (insert i A) x).card))
    (hE : ∀ Y, Y ∈ E ↔ Y ⊆ R ∧ A ∪ Y ∈ D)
    (hp : ∀ X ∈ E, 0 < W X) (hw : ∀ X ∈ E, W X ≤ 1)
    (hd : ∀ X ∈ E, ∀ Y ∈ E, Y ⊆ X → W X ≤ W Y)
    (hs : ∀ a : ℝ, S a = (∑ X ∈ E, W X * (2 * (X.card : ℝ) - (R.card : ℝ) + a)) / (2 : ℝ) ^ R.card)
    (hu : u = ((K A i).card : ℝ) / (2 : ℝ) ^ R.card)
    (hv : v = ((K (insert i A) j).card : ℝ) / (2 : ℝ) ^ (R.erase j).card) :
    S (4 / 3) ≤ 67 / 2000 ∧ S (1 / 3) ≤ 1 / 100 ∧ S (7 / 3) ≤ 139 / 1000 ∧
      (7 / 24 ≤ v → S (1 / 3) ≤ 7 / 1000) ∧ (u ≤ 3 / 10 → S (7 / 3) ≤ 63 / 500) ∧
      (u ≤ 7 / 24 → 3 / 10 ≤ v → S (4 / 3) ≤ 11 / 400)
 := by
  by_cases ne : E.Nonempty
  · have step := long_six_covered_ranges_imply_local_score_law I D K hD hMeet hK
        LongAudit.F LongAudit.B (fun _ _ => rfl) (fun _ _ => rfl)
        LongAudit.Cap LongAudit.Covered (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
        six.1 six.2.1 six.2.2.1 six.2.2.2.1 six.2.2.2.2.1 six.2.2.2.2.2
    have kai : (K A i).Nonempty := by
      obtain ⟨Y,hy⟩ := ne
      obtain ⟨ys,hyD⟩ := (hE Y).mp hy
      have im : i ∉ Y := fun h => (Finset.mem_erase.mp (hR ▸ ys h)).1 rfl
      exact ⟨∅, (hK A i ∅).mpr ⟨Finset.empty_subset _, A ∪ Y, hyD,
        fun h => (Finset.mem_union.mp h).elim (Finset.mem_sdiff.mp hi.1).2 im,
        Finset.union_subset_union (Finset.Subset.refl _) (Finset.empty_subset _)⟩⟩
    have pos := Finset.card_pos.mpr kai
    have rne : R.Nonempty := by
      by_contra hn
      have h := hi.2.1
      rw [← hR, Finset.not_nonempty_iff_eq_empty.mp hn] at h
      simp only [Finset.card_empty, pow_zero] at h
      omega
    obtain ⟨hj,hmin⟩ := hNext rne
    have emp : (∅ : Finset α) ∈ E := by
      obtain ⟨Y,hY,small⟩ := Finset.exists_min_image E Finset.card ne
      obtain ⟨ys,hyD⟩ := (hE Y).mp hY
      suffices Y = ∅ by rwa [← this]
      by_contra bad
      obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr bad
      have xr := ys hx
      rw [hR] at xr
      have xa := (Finset.mem_erase.mp xr).2
      have xk := hi.2.2 x xa
      obtain ⟨y,hy⟩ := Finset.card_pos.mp (lt_of_lt_of_le pos xk)
      obtain ⟨_,Z,hZ,hxz,sub⟩ := (hK A x y).mp hy
      have az : A ⊆ Z := fun _ h => sub (Finset.mem_union_left _ h)
      have eq : A ∪ (Y ∩ Z) = (A ∪ Y) ∩ Z := by
        ext t
        simp only [Finset.mem_inter,Finset.mem_union]
        exact ⟨fun h => h.elim (fun a => ⟨Or.inl a,az a⟩) (fun b => ⟨Or.inr b.1,b.2⟩),
          fun h => h.1.elim Or.inl (fun b => Or.inr ⟨b,h.2⟩)⟩
      have yz : Y ∩ Z ∈ E := (hE _).mpr ⟨(Finset.inter_subset_left).trans ys, by rw [eq]; exact hMeet _ hyD _ hZ⟩
      exact (not_lt_of_ge (small _ yz)) (Finset.card_lt_card ⟨Finset.inter_subset_left,
          fun h => hxz (Finset.mem_inter.mp (h hx)).2⟩)
    let score := fun (H : Finset (Finset α)) (a : ℝ) =>
        (a * (H.card : ℝ) + ∑ k ∈ R, ∑ X ∈ H, if k ∈ X then (1:ℝ) else -1) / (2:ℝ)^R.card
    have w (a M : ℝ) (hM : 0 ≤ M) (small : ∀ H : Finset (Finset α), H.Nonempty → H ⊆ E →
        (∀ X ∈ H, ∀ Y ∈ E, Y ⊆ X → Y ∈ H) → score H a ≤ M) : S a ≤ M := by
      rw [hs,div_le_iff₀ (by positivity)]
      let g := fun X : Finset α => 2 * (X.card : ℝ) - (R.card : ℝ) + a
      have bound := long_weighted_row_sum_bound_of_relative_ideals E W g 1 (M * 2^R.card)
        (by norm_num) (by positivity) hp hw (fun X x Y y h => hd Y y X x h) (by
          intro H sub neH down
          have t := (div_le_iff₀ (by positivity : (0:ℝ)<2^R.card)).mp (small H neH sub down)
          have id := (long_finite_threshold_score_lift_and_mass_sign_bridge (α:=α)).2 R H a
            (fun X h => ((hE X).mp (sub h)).1)
          exact id.trans_le t)
      simpa only [one_mul] using bound
    have raw := fun H h1 h2 h3 => step A R i j E H (score H) u v hAI hR hi hj hmin hE emp h1 h2 h3 (fun _ => rfl) hu hv
    exact ⟨w _ _ (by norm_num) (fun H a b c => (raw H a b c).1),
      w _ _ (by norm_num) (fun H a b c => (raw H a b c).2.1),
      w _ _ (by norm_num) (fun H a b c => (raw H a b c).2.2.1),
      fun h => w _ _ (by norm_num) (fun H a b c => (raw H a b c).2.2.2.1 h),
      fun h => w _ _ (by norm_num) (fun H a b c => (raw H a b c).2.2.2.2.1 h),
      fun h k => w _ _ (by norm_num) (fun H a b c => (raw H a b c).2.2.2.2.2 h k)⟩
  · have zero (a : ℝ) : S a = 0 := by rw [hs,Finset.not_nonempty_iff_eq_empty.mp ne]; simp
    simp only [zero]
    norm_num

end Frankl.Literature.Original


#print axioms Frankl.Literature.Original.weighted_seven_of_rows
#check Frankl.Literature.Original.weighted_seven_of_rows
