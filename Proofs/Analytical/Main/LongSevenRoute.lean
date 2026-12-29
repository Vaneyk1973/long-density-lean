import LongTargets
open Finset
namespace Frankl.Literature.V3
open LongTargets LongAudit
theorem weighted_seven_of_rows
    (ha : Covered (4/3) (1/3) 0 (67/2000))
    (hb : Covered (1/3) (1/3) 0 (1/100))
    (hdrow : Covered (1/3) (1/3) (7/24) (7/1000))
    (hg : Covered (4/3) (7/24) (3/10) (11/400))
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
        ha hb LongAudit.C hdrow LongAudit.E hg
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

end Frankl.Literature.V3


#print axioms Frankl.Literature.V3.weighted_seven_of_rows
#check Frankl.Literature.V3.weighted_seven_of_rows
