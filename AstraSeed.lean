import Definitions
open Finset
namespace Frankl
variable {α : Type} [DecidableEq α]

theorem singleton_abundant (F : Finset (Finset α)) (hc : UC F) (x : α) (hx : ({x} : Finset α) ∈ F) : Abundant F x := by
    have hle : (F.filter fun A => x ∉ A).card ≤ (F.filter fun A => x ∈ A).card := by
      apply Finset.card_le_card_of_injOn (fun A : Finset α => A ∪ {x})
      · intro A hA
        exact Finset.mem_filter.mpr ⟨hc A (Finset.mem_filter.mp hA).1 {x} hx, by simp⟩
      · intro A hA B hB h
        have ha : x ∉ A := (Finset.mem_filter.mp hA).2
        have hb : x ∉ B := (Finset.mem_filter.mp hB).2
        change A ∪ {x} = B ∪ {x} at h
        ext y
        by_cases hy : y = x
        · subst y
          simp [ha, hb]
        · have he : y ∈ A ∪ {x} ↔ y ∈ B ∪ {x} := by rw [h]
          simpa [hy] using he
    have hsum : (F.filter fun A => x ∈ A).card + (F.filter fun A => x ∉ A).card = F.card := by
      rw [Finset.card_filter_add_card_filter_not]
    unfold Abundant freq
    omega

theorem pair_abundant (F : Finset (Finset α)) (hc : UC F) (x y : α) (hne : x ≠ y) (hxy : ({x,y} : Finset α) ∈ F) : Abundant F x ∨ Abundant F y := by
    have hinj : ((F.filter fun A => x ∉ A).filter fun A => y ∉ A).card ≤
        ((F.filter fun A => y ∈ A).filter fun A => x ∈ A).card := by
      apply Finset.card_le_card_of_injOn (fun A => A ∪ ({x,y} : Finset α))
      · intro A hA
        obtain ⟨hA, hay⟩ := mem_filter.mp hA
        obtain ⟨ha, hax⟩ := mem_filter.mp hA
        apply mem_filter.mpr
        refine ⟨mem_filter.mpr ⟨hc A ha _ hxy, ?_⟩, ?_⟩
        · simp
        · simp
      · intro A hA B hB hab
        obtain ⟨hA, hay⟩ := mem_filter.mp hA
        obtain ⟨ha, hax⟩ := mem_filter.mp hA
        obtain ⟨hB, hby⟩ := mem_filter.mp hB
        obtain ⟨hb, hbx⟩ := mem_filter.mp hB
        change A ∪ ({x,y} : Finset α) = B ∪ ({x,y} : Finset α) at hab
        ext z
        by_cases hzx : z = x
        · subst z
          simp [hax, hbx]
        by_cases hzy : z = y
        · subst z
          simp [hay, hby]
        have hz : z ∈ A ∪ ({x,y} : Finset α) ↔ z ∈ B ∪ ({x,y} : Finset α) := by
          rw [hab]
        simpa [hzx, hzy] using hz
    have hx : (F.filter fun A => x ∈ A).card +
        (F.filter fun A => x ∉ A).card = F.card := by
      apply Finset.card_filter_add_card_filter_not
    have hm : ((F.filter fun A => x ∉ A).filter fun A => y ∈ A).card +
        ((F.filter fun A => x ∉ A).filter fun A => y ∉ A).card =
        (F.filter fun A => x ∉ A).card := by
      apply Finset.card_filter_add_card_filter_not
    have hy : ((F.filter fun A => y ∈ A).filter fun A => x ∈ A).card +
        ((F.filter fun A => y ∈ A).filter fun A => x ∉ A).card =
        (F.filter fun A => y ∈ A).card := by
      apply Finset.card_filter_add_card_filter_not
    have heq : ((F.filter fun A => x ∉ A).filter fun A => y ∈ A) =
        ((F.filter fun A => y ∈ A).filter fun A => x ∉ A) := by
      ext A
      simp [and_assoc, and_comm, and_left_comm]
    rw [heq] at hm
    unfold Abundant freq
    omega

theorem triple_missing_pair_bound (F : Finset (Finset α)) (hc : UC F) (x y z : α) (ht : ({x,y,z} : Finset α) ∈ F) : (F.filter fun A => x ∉ A ∧ y ∉ A ∧ (insert z A ∈ F → z ∈ A)).card ≤ (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∈ A).card := by
    apply Finset.card_le_card_of_injOn (fun A => A ∪ ({x,y,z} : Finset α))
    · intro A hA
      obtain ⟨hAF, _⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨hc A hAF _ ht, by simp⟩
    · intro A hA B hB heq
      change A ∪ ({x,y,z} : Finset α) = B ∪ ({x,y,z} : Finset α) at heq
      obtain ⟨hAF, hAx, hAy, hAz⟩ := mem_filter.mp hA
      obtain ⟨hBF, hBx, hBy, hBz⟩ := mem_filter.mp hB
      have hi : insert z A = insert z B := by
        ext u
        by_cases hx : u = x
        · subst u
          simp [hAx, hBx]
        by_cases hy : u = y
        · subst u
          simp [hAy, hBy]
        have hu : u ∈ A ∪ ({x,y,z} : Finset α) ↔ u ∈ B ∪ ({x,y,z} : Finset α) := by
          rw [heq]
        simpa [hx, hy, or_comm] using hu
      have hz : z ∈ A ↔ z ∈ B := by
        constructor
        · intro hza
          apply hBz
          rw [← hi, insert_eq_of_mem hza]
          exact hAF
        · intro hzb
          apply hAz
          rw [hi, insert_eq_of_mem hzb]
          exact hBF
      ext u
      by_cases hu : u = z
      · subst u
        exact hz
      · have hm : u ∈ insert z A ↔ u ∈ insert z B := by
          rw [hi]
        simpa [hu] using hm

theorem triple_no_z_twins_abundant (F : Finset (Finset α)) (hc : UC F) (x y z : α) (ht : ({x,y,z} : Finset α) ∈ F) (hn : ∀ A ∈ F, x ∉ A → y ∉ A → z ∉ A → insert z A ∉ F) : Abundant F x ∨ Abundant F y := by
    have hb : (F.filter fun A => x ∉ A ∧ y ∉ A).card ≤
        (F.filter fun A => x ∈ A ∧ y ∈ A).card := by
      refine le_trans (card_le_card ?_) (le_trans (triple_missing_pair_bound F hc x y z ht) (card_le_card ?_))
      · intro A hA
        obtain ⟨ha, hx, hy⟩ := mem_filter.mp hA
        refine mem_filter.mpr ⟨ha, hx, hy, ?_⟩
        intro hz
        by_contra hnz
        exact hn A ha hx hy hnz hz
      · intro A hA
        obtain ⟨ha, hx, hy, hz⟩ := mem_filter.mp hA
        exact mem_filter.mpr ⟨ha, hx, hy⟩
    have h1 : ((F.filter fun A => y ∈ A).filter fun A => x ∈ A).card +
        ((F.filter fun A => y ∈ A).filter fun A => x ∉ A).card =
        (F.filter fun A => y ∈ A).card :=
      card_filter_add_card_filter_not (fun A : Finset α => x ∈ A)
    have h2 : ((F.filter fun A => x ∉ A).filter fun A => y ∈ A).card +
        ((F.filter fun A => x ∉ A).filter fun A => y ∉ A).card =
        (F.filter fun A => x ∉ A).card :=
      card_filter_add_card_filter_not (fun A : Finset α => y ∈ A)
    have h3 : (F.filter fun A => x ∈ A).card +
        (F.filter fun A => x ∉ A).card = F.card :=
      card_filter_add_card_filter_not (fun A : Finset α => x ∈ A)
    simp only [filter_filter, and_comm] at h1 h2 hb
    unfold Abundant freq
    omega

theorem triple_completed_twins_winner (F : Finset (Finset α)) (hc : UC F) (x y z : α) (hzx : z ≠ x) (hzy : z ≠ y) (ht : ({x,y,z} : Finset α) ∈ F) (hm : ∀ A ∈ F, x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∈ F) : Winner F := by
    let D := F.filter fun A => x ∉ A ∧ y ∉ A
    let P := F.filter fun A => x ∈ A ∧ y ∈ A
    have hgood : (D.filter fun A => insert z A ∈ F → z ∈ A).card ≤ (P.filter fun A => z ∈ A).card := by
      simpa only [D, P, Finset.filter_filter, and_assoc] using triple_missing_pair_bound F hc x y z ht
    have hbad : (D.filter fun A => ¬ (insert z A ∈ F → z ∈ A)).card ≤ (P.filter fun A => z ∉ A).card := by
      apply Finset.card_le_card_of_injOn (fun A => A ∪ ({x,y} : Finset α))
      · intro A hA
        obtain ⟨hD, hn⟩ := Finset.mem_filter.mp hA
        obtain ⟨ha, hax, hay⟩ := Finset.mem_filter.mp hD
        have haz : z ∉ A := fun hz => hn (fun _ => hz)
        have he : insert z A ∈ F := by
          by_contra hne
          exact hn (fun h => (hne h).elim)
        apply Finset.mem_filter.mpr
        constructor
        · apply Finset.mem_filter.mpr
          exact ⟨hm A ha hax hay haz he, by simp, by simp⟩
        · simp [haz, hzx, hzy]
      · intro A hA B hB heq
        obtain ⟨hDA, _⟩ := Finset.mem_filter.mp hA
        obtain ⟨hDB, _⟩ := Finset.mem_filter.mp hB
        obtain ⟨_, hax, hay⟩ := Finset.mem_filter.mp hDA
        obtain ⟨_, hbx, hby⟩ := Finset.mem_filter.mp hDB
        change A ∪ ({x,y} : Finset α) = B ∪ ({x,y} : Finset α) at heq
        ext a
        by_cases hx : a = x
        · subst a
          simp [hax, hbx]
        by_cases hy : a = y
        · subst a
          simp [hay, hby]
        have hi : a ∈ A ∪ ({x,y} : Finset α) ↔ a ∈ B ∪ ({x,y} : Finset α) := by
          rw [heq]
        simpa [hx, hy] using hi
    have hd : (D.filter fun A => insert z A ∈ F → z ∈ A).card + (D.filter fun A => ¬ (insert z A ∈ F → z ∈ A)).card = D.card := by
      rw [Finset.card_filter_add_card_filter_not]
    have hp : (P.filter fun A => z ∈ A).card + (P.filter fun A => z ∉ A).card = P.card := by
      rw [Finset.card_filter_add_card_filter_not]
    have hdp : D.card ≤ P.card := by omega
    let M := F.filter fun A => y ∈ A ∧ x ∉ A
    have hy : P.card + M.card = freq F y := by
      have h := Finset.card_filter_add_card_filter_not (s := F.filter fun A => y ∈ A) (fun A => x ∈ A)
      simpa only [P, M, freq, Finset.filter_filter, and_comm] using h
    have hx : M.card + D.card = (F.filter fun A => x ∉ A).card := by
      have h := Finset.card_filter_add_card_filter_not (s := F.filter fun A => x ∉ A) (fun A => y ∈ A)
      simpa only [M, D, Finset.filter_filter, and_comm] using h
    have hf : freq F x + (F.filter fun A => x ∉ A).card = F.card := by
      unfold freq
      rw [Finset.card_filter_add_card_filter_not]
    by_cases hw : Abundant F x
    · exact ⟨x, hw⟩
    · refine ⟨y, ?_⟩
      unfold Abundant at hw ⊢
      omega

theorem triple_twin_repair_bound (F L : Finset (Finset α)) (x y z : α) (S : Finset α) (hzx : z ≠ x) (hzy : z ≠ y) (hsx : x ∉ S) (hsy : y ∉ S) (hsz : z ∉ S) (hd : ∀ A ∈ L, x ∉ A ∧ y ∉ A ∧ z ∉ A) (hr : ∀ A ∈ L, A ∪ {x,y} ∉ F → Disjoint A S ∧ A ∪ S ∉ L ∧ (A ∪ S) ∪ {x,y} ∈ F) : L.card ≤ (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A).card := by
    let f : Finset α → Finset α := fun A => if A ∪ {x,y} ∈ F then A else A ∪ S
    have hf : ∀ A ∈ L, x ∉ f A ∧ y ∉ f A ∧ z ∉ f A ∧ f A ∪ {x,y} ∈ F := by
      intro A hA
      obtain ⟨hax, hay, haz⟩ := hd A hA
      by_cases ha : A ∪ {x,y} ∈ F
      · simp only [f, if_pos ha]
        exact ⟨hax, hay, haz, ha⟩
      · simp only [f, if_neg ha]
        exact ⟨by simp [hax, hsx], by simp [hay, hsy], by simp [haz, hsz], (hr A hA ha).2.2⟩
    have hinj : ∀ A ∈ L, ∀ B ∈ L, f A = f B → A = B := by
      intro A hA B hB he
      by_cases ha : A ∪ {x,y} ∈ F
      · by_cases hb : B ∪ {x,y} ∈ F
        · simp only [f, if_pos ha, if_pos hb] at he
          exact he
        · simp only [f, if_pos ha, if_neg hb] at he
          exfalso
          apply (hr B hB hb).2.1
          rw [← he]
          exact hA
      · by_cases hb : B ∪ {x,y} ∈ F
        · simp only [f, if_neg ha, if_pos hb] at he
          exfalso
          apply (hr A hA ha).2.1
          rw [he]
          exact hB
        · simp only [f, if_neg ha, if_neg hb] at he
          ext a
          by_cases hs : a ∈ S
          · have hna : a ∉ A := fun h => Finset.disjoint_left.mp (hr A hA ha).1 h hs
            have hnb : a ∉ B := fun h => Finset.disjoint_left.mp (hr B hB hb).1 h hs
            simp [hna, hnb]
          · have hi : a ∈ A ∪ S ↔ a ∈ B ∪ S := by rw [he]
            simpa [hs] using hi
    apply Finset.card_le_card_of_injOn (fun A => f A ∪ ({x,y} : Finset α))
    · intro A hA
      obtain ⟨_, _, haz, hm⟩ := hf A hA
      apply Finset.mem_filter.mpr
      exact ⟨hm, by simp, by simp, by simp [haz, hzx, hzy]⟩
    · intro A hA B hB he
      change f A ∪ ({x,y} : Finset α) = f B ∪ ({x,y} : Finset α) at he
      obtain ⟨hax, hay, _, _⟩ := hf A hA
      obtain ⟨hbx, hby, _, _⟩ := hf B hB
      apply hinj A hA B hB
      ext a
      by_cases hx : a = x
      · subst a
        simp [hax, hbx]
      by_cases hy : a = y
      · subst a
        simp [hay, hby]
      have hi : a ∈ f A ∪ ({x,y} : Finset α) ↔ a ∈ f B ∪ ({x,y} : Finset α) := by
        rw [he]
      simpa [hx, hy] using hi

theorem triple_repaired_twins_winner (F : Finset (Finset α)) (hc : UC F) (x y z : α) (S : Finset α) (hzx : z ≠ x) (hzy : z ≠ y) (ht : ({x,y,z} : Finset α) ∈ F) (hsx : x ∉ S) (hsy : y ∉ S) (hsz : z ∉ S) (hr : ∀ A ∈ F, x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∉ F → Disjoint A S ∧ A ∪ S ∉ F ∧ (A ∪ S) ∪ {x,y} ∈ F) : Winner F := by
    let X := F.filter fun A => x ∈ A
    let N := F.filter fun A => x ∉ A
    let Y := F.filter fun A => y ∈ A
    let D := N.filter fun A => y ∉ A
    let P := X.filter fun A => y ∈ A
    let Q := N.filter fun A => y ∈ A
    let L := D.filter fun A => ¬ (insert z A ∈ F → z ∈ A)
    have hl : ∀ A ∈ L, A ∈ F ∧ x ∉ A ∧ y ∉ A ∧ z ∉ A ∧ insert z A ∈ F := by
      intro A hA
      obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hA
      obtain ⟨hn, hay⟩ := Finset.mem_filter.mp ha
      obtain ⟨hf, hax⟩ := Finset.mem_filter.mp hn
      refine ⟨hf, hax, hay, fun hz => hb (fun _ => hz), ?_⟩
      by_contra hi
      exact hb (fun h => (hi h).elim)
    have hd : ∀ A ∈ L, x ∉ A ∧ y ∉ A ∧ z ∉ A := by
      intro A hA
      obtain ⟨_, hax, hay, haz, _⟩ := hl A hA
      exact ⟨hax, hay, haz⟩
    have hm : ∀ A ∈ L, A ∪ {x,y} ∉ F → Disjoint A S ∧ A ∪ S ∉ L ∧ (A ∪ S) ∪ {x,y} ∈ F := by
      intro A hA ha
      obtain ⟨hf, hax, hay, haz, hi⟩ := hl A hA
      obtain ⟨hs, hn, hp⟩ := hr A hf hax hay haz hi ha
      exact ⟨hs, fun hu => hn (hl _ hu).1, hp⟩
    have hlo : L.card ≤ (P.filter fun A => z ∉ A).card := by
      have he : (P.filter fun A => z ∉ A) = (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A) := by
        ext A
        simp [P, X, and_assoc]
      rw [he]
      exact triple_twin_repair_bound F L x y z S hzx hzy hsx hsy hsz hd hm
    have hhi : (D.filter fun A => insert z A ∈ F → z ∈ A).card ≤ (P.filter fun A => z ∈ A).card := by
      have he : (D.filter fun A => insert z A ∈ F → z ∈ A) = (F.filter fun A => x ∉ A ∧ y ∉ A ∧ (insert z A ∈ F → z ∈ A)) := by
        ext A
        simp [D, N, and_assoc]
      have hp : (P.filter fun A => z ∈ A) = (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∈ A) := by
        ext A
        simp [P, X, and_assoc]
      rw [he, hp]
      exact triple_missing_pair_bound F hc x y z ht
    have hD : (D.filter fun A => insert z A ∈ F → z ∈ A).card + L.card = D.card := by
      exact Finset.card_filter_add_card_filter_not (s := D) (fun A => insert z A ∈ F → z ∈ A)
    have hP : (P.filter fun A => z ∈ A).card + (P.filter fun A => z ∉ A).card = P.card := by
      exact Finset.card_filter_add_card_filter_not (s := P) (fun A => z ∈ A)
    have hdp : D.card ≤ P.card := by
      omega
    have hF : X.card + N.card = F.card := by
      exact Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
    have hN : Q.card + D.card = N.card := by
      exact Finset.card_filter_add_card_filter_not (s := N) (fun A => y ∈ A)
    have hY : P.card + Q.card = Y.card := by
      have hp : P = Y.filter fun A => x ∈ A := by
        ext A
        simp [P, X, Y, and_comm, and_left_comm, and_assoc]
      have hq : Q = Y.filter fun A => x ∉ A := by
        ext A
        simp [Q, N, Y, and_comm, and_left_comm, and_assoc]
      rw [hp, hq]
      exact Finset.card_filter_add_card_filter_not (s := Y) (fun A => x ∈ A)
    by_cases hx : F.card ≤ 2 * X.card
    · exact ⟨x, hx⟩
    · refine ⟨y, ?_⟩
      change F.card ≤ 2 * Y.card
      omega

theorem triple_variable_twin_repair_bound (F L : Finset (Finset α)) (x y z : α) (S : Finset α) (hzx : z ≠ x) (hzy : z ≠ y) (hsx : x ∉ S) (hsy : y ∉ S) (hsz : z ∉ S) (hd : ∀ A ∈ L, x ∉ A ∧ y ∉ A ∧ z ∉ A) (hr : ∀ A ∈ L, A ∪ {x,y} ∉ F → Disjoint A S ∧ ∃ R : Finset α, R ⊆ S ∧ A ∪ R ∉ L ∧ (A ∪ R) ∪ {x,y} ∈ F) : L.card ≤ (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A).card := by
    let P := F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A
    let g := fun B : Finset α => if B ∈ L then B else B \ S
    let f := fun C : Finset α => g (C \ {x,y})
    have hsub : L ⊆ P.image f := by
      intro A hA
      obtain ⟨hax, hay, haz⟩ := hd A hA
      have hb : ∃ B : Finset α, x ∉ B ∧ y ∉ B ∧ z ∉ B ∧ B ∪ {x,y} ∈ F ∧ g B = A := by
        by_cases hp : A ∪ {x,y} ∈ F
        · refine ⟨A, hax, hay, haz, hp, ?_⟩
          simp [g, hA]
        · obtain ⟨hdis, R, hrs, hn, hf⟩ := hr A hA hp
          have hrx : x ∉ R := fun h => hsx (hrs h)
          have hry : y ∉ R := fun h => hsy (hrs h)
          have hrz : z ∉ R := fun h => hsz (hrs h)
          have he : (A ∪ R) \ S = A := by
            ext a
            rw [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨ha | ha, hns⟩
              · exact ha
              · exact (hns (hrs ha)).elim
            · intro ha
              exact ⟨Or.inl ha, Finset.disjoint_left.mp hdis ha⟩
          refine ⟨A ∪ R, ?_, ?_, ?_, hf, ?_⟩
          · simp [hax, hrx]
          · simp [hay, hry]
          · simp [haz, hrz]
          · simp [g, hn, he]
      obtain ⟨B, hbx, hby, hbz, hf, hg⟩ := hb
      have he : (B ∪ {x,y}) \ {x,y} = B := by
        ext a
        by_cases hax' : a = x
        · subst a
          simp [hbx]
        · by_cases hay' : a = y
          · subst a
            simp [hby]
          · simp [hax', hay']
      refine Finset.mem_image.mpr ⟨B ∪ {x,y}, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨hf, ?_⟩
        simp [hbz, hzx, hzy]
      · change g ((B ∪ {x,y}) \ {x,y}) = A
        rw [he]
        exact hg
    have hcard : L.card ≤ (P.image f).card := Finset.card_le_card hsub
    exact hcard.trans Finset.card_image_le

theorem triple_variable_repaired_twins_winner (F : Finset (Finset α)) (hc : UC F) (x y z : α) (S : Finset α) (hzx : z ≠ x) (hzy : z ≠ y) (ht : ({x,y,z} : Finset α) ∈ F) (hsx : x ∉ S) (hsy : y ∉ S) (hsz : z ∉ S) (hr : ∀ A ∈ F, x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∉ F → Disjoint A S ∧ ∃ R : Finset α, R ⊆ S ∧ A ∪ R ∉ F ∧ (A ∪ R) ∪ {x,y} ∈ F) : Winner F := by
    let D := F.filter fun A => x ∉ A ∧ y ∉ A
    let P := F.filter fun A => x ∈ A ∧ y ∈ A
    let L := D.filter fun A => ¬ (insert z A ∈ F → z ∈ A)
    have hd : ∀ A ∈ L, x ∉ A ∧ y ∉ A ∧ z ∉ A := by
      intro A hA
      obtain ⟨haD, hn⟩ := Finset.mem_filter.mp hA
      obtain ⟨_, hax, hay⟩ := Finset.mem_filter.mp haD
      exact ⟨hax, hay, fun haz => hn (fun _ => haz)⟩
    have hb : L.card ≤ (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A).card := by
      apply triple_variable_twin_repair_bound F L x y z S hzx hzy hsx hsy hsz hd
      intro A hA hp
      obtain ⟨hax, hay, haz⟩ := hd A hA
      obtain ⟨haD, hn⟩ := Finset.mem_filter.mp hA
      have haf : A ∈ F := (Finset.mem_filter.mp haD).1
      have hi : insert z A ∈ F := by
        by_contra h
        exact hn (fun hi => (h hi).elim)
      obtain ⟨hdis, R, hrs, hnf, hf⟩ := hr A haf hax hay haz hi hp
      refine ⟨hdis, R, hrs, ?_, hf⟩
      intro hl
      have hrd : A ∪ R ∈ D := (Finset.mem_filter.mp hl).1
      exact hnf (Finset.mem_filter.mp hrd).1
    have hdp : D.card ≤ P.card := by
      have hD := Finset.card_filter_add_card_filter_not (s := D) (fun A => insert z A ∈ F → z ∈ A)
      have hP := Finset.card_filter_add_card_filter_not (s := P) (fun A => z ∈ A)
      rw [← hD, ← hP]
      apply Nat.add_le_add
      · have he : (D.filter fun A => insert z A ∈ F → z ∈ A) = (F.filter fun A => x ∉ A ∧ y ∉ A ∧ (insert z A ∈ F → z ∈ A)) := by
          ext A
          simp [D, and_assoc]
        have hf : (P.filter fun A => z ∈ A) = (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∈ A) := by
          ext A
          simp [P, and_assoc]
        rw [he, hf]
        exact triple_missing_pair_bound F hc x y z ht
      · have he : (P.filter fun A => z ∉ A) = (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A) := by
          ext A
          simp [P, and_assoc]
        rw [he]
        exact hb
    have hx : ((F.filter fun A => x ∈ A).filter fun A => y ∈ A).card + ((F.filter fun A => x ∈ A).filter fun A => y ∉ A).card = freq F x := by
      unfold freq
      rw [Finset.card_filter_add_card_filter_not]
    have hy : ((F.filter fun A => y ∉ A).filter fun A => x ∈ A).card + ((F.filter fun A => y ∉ A).filter fun A => x ∉ A).card = (F.filter fun A => y ∉ A).card := by
      rw [Finset.card_filter_add_card_filter_not]
    have hf : freq F y + (F.filter fun A => y ∉ A).card = F.card := by
      unfold freq
      rw [Finset.card_filter_add_card_filter_not]
    have ep : ((F.filter fun A => x ∈ A).filter fun A => y ∈ A) = P := by
      ext A
      simp [P, and_assoc]
    have ed : ((F.filter fun A => y ∉ A).filter fun A => x ∉ A) = D := by
      ext A
      simp [D, and_comm, and_left_comm, and_assoc]
    have em : ((F.filter fun A => y ∉ A).filter fun A => x ∈ A) = ((F.filter fun A => x ∈ A).filter fun A => y ∉ A) := by
      ext A
      simp [and_comm, and_left_comm, and_assoc]
    rw [ep] at hx
    rw [ed, em] at hy
    by_cases ha : Abundant F x
    · exact ⟨x, ha⟩
    · refine ⟨y, ?_⟩
      unfold Abundant at ha ⊢
      omega

theorem triple_trace_twin_repair_bound (F L : Finset (Finset α)) (x y z : α) (S : Finset α) (hzx : z ≠ x) (hzy : z ≠ y) (hd : ∀ A ∈ L, x ∉ A ∧ y ∉ A ∧ z ∉ A) (hinj : ∀ A ∈ L, A ∪ {x,y} ∉ F → ∀ B ∈ L, B ∪ {x,y} ∉ F → A \ S = B \ S → A = B) (hr : ∀ A ∈ L, A ∪ {x,y} ∉ F → ∃ B : Finset α, (x ∉ B ∧ y ∉ B ∧ z ∉ B) ∧ B ∉ L ∧ B \ S = A \ S ∧ B ∪ {x,y} ∈ F) : L.card ≤ (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A).card := by
    have hsel : ∀ A : Finset α, ∃ B : Finset α, A ∈ L → (x ∉ B ∧ y ∉ B ∧ z ∉ B) ∧ B ∪ {x,y} ∈ F ∧ B \ S = A \ S ∧ (B = A ∨ (B ∉ L ∧ A ∪ {x,y} ∉ F)) := by
      intro A
      by_cases ha : A ∈ L
      · by_cases hp : A ∪ {x,y} ∈ F
        · exact ⟨A, fun _ => ⟨hd A ha, hp, rfl, Or.inl rfl⟩⟩
        · obtain ⟨B, hb, hn, he, hf⟩ := hr A ha hp
          exact ⟨B, fun _ => ⟨hb, hf, he, Or.inr ⟨hn, hp⟩⟩⟩
      · exact ⟨A, fun h => (ha h).elim⟩
    obtain ⟨f, hf⟩ := Classical.axiomOfChoice hsel
    apply Finset.card_le_card_of_injOn (fun A => f A ∪ {x,y})
    · intro A hA
      obtain ⟨⟨_, _, haz⟩, hp, _, _⟩ := hf A hA
      exact Finset.mem_filter.mpr ⟨hp, by simp, by simp, by simp [haz, hzx, hzy]⟩
    · intro A hA B hB h
      change f A ∪ {x,y} = f B ∪ {x,y} at h
      obtain ⟨⟨hax, hay, _⟩, _, hta, ha⟩ := hf A hA
      obtain ⟨⟨hbx, hby, _⟩, _, htb, hb⟩ := hf B hB
      have he : f A = f B := by
        ext w
        by_cases hwx : w = x
        · subst w
          simp [hax, hbx]
        by_cases hwy : w = y
        · subst w
          simp [hay, hby]
        have hw : w ∈ f A ∪ {x,y} ↔ w ∈ f B ∪ {x,y} := by
          rw [h]
        simpa [hwx, hwy] using hw
      rcases ha with ha | ⟨hna, hpa⟩
      · rcases hb with hb | ⟨hnb, _⟩
        · exact ha.symm.trans (he.trans hb)
        · have hm : f B ∈ L := by
            rw [← he, ha]
            exact hA
          exact (hnb hm).elim
      · rcases hb with hb | ⟨_, hpb⟩
        · have hm : f A ∈ L := by
            rw [he, hb]
            exact hB
          exact (hna hm).elim
        · apply hinj A hA hpa B hB hpb
          rw [← hta, ← htb, he]

theorem triple_trace_repaired_twins_winner (F : Finset (Finset α)) (hc : UC F) (x y z : α) (S : Finset α) (hzx : z ≠ x) (hzy : z ≠ y) (ht : ({x,y,z} : Finset α) ∈ F) (hinj : ∀ A ∈ F, x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∉ F → ∀ B ∈ F, x ∉ B → y ∉ B → z ∉ B → insert z B ∈ F → B ∪ {x,y} ∉ F → A \ S = B \ S → A = B) (hr : ∀ A ∈ F, x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∉ F → ∃ B : Finset α, (x ∉ B ∧ y ∉ B ∧ z ∉ B) ∧ (B ∈ F → insert z B ∉ F) ∧ B \ S = A \ S ∧ B ∪ {x,y} ∈ F) : Winner F := by
    let D := F.filter fun A => x ∉ A ∧ y ∉ A
    let L := D.filter fun A => z ∉ A ∧ insert z A ∈ F
    let P := F.filter fun A => x ∈ A ∧ y ∈ A
    have hm : ∀ A ∈ L, A ∈ F ∧ x ∉ A ∧ y ∉ A ∧ z ∉ A ∧ insert z A ∈ F := by
      intro A hA
      obtain ⟨ha, hz, hi⟩ := Finset.mem_filter.mp hA
      obtain ⟨hf, hx, hy⟩ := Finset.mem_filter.mp ha
      exact ⟨hf, hx, hy, hz, hi⟩
    have hl : L.card ≤ (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A).card := by
      apply triple_trace_twin_repair_bound F L x y z S hzx hzy
      · intro A hA
        obtain ⟨_, hx, hy, hz, _⟩ := hm A hA
        exact ⟨hx, hy, hz⟩
      · intro A hA hpa B hB hpb he
        obtain ⟨ha, hax, hay, haz, hai⟩ := hm A hA
        obtain ⟨hb, hbx, hby, hbz, hbi⟩ := hm B hB
        exact hinj A ha hax hay haz hai hpa B hb hbx hby hbz hbi hpb he
      · intro A hA hp
        obtain ⟨ha, hx, hy, hz, hi⟩ := hm A hA
        obtain ⟨B, hd, hn, he, hf⟩ := hr A ha hx hy hz hi hp
        refine ⟨B, hd, ?_, he, hf⟩
        intro hB
        obtain ⟨hb, _, _, _, hbi⟩ := hm B hB
        exact hn hb hbi
    have hrest : (D.filter fun A => ¬ (z ∉ A ∧ insert z A ∈ F)).card ≤ (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∈ A).card := by
      apply le_trans _ (triple_missing_pair_bound F hc x y z ht)
      apply Finset.card_le_card
      intro A hA
      obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hA
      obtain ⟨hf, hx, hy⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨hf, hx, hy, ?_⟩
      intro hi
      by_contra hz
      exact hn ⟨hz, hi⟩
    have hdcount : L.card + (D.filter fun A => ¬ (z ∉ A ∧ insert z A ∈ F)).card = D.card := by
      exact Finset.card_filter_add_card_filter_not (s := D) (fun A => z ∉ A ∧ insert z A ∈ F)
    have hpcount : (P.filter fun A => z ∈ A).card + (P.filter fun A => z ∉ A).card = P.card := by
      rw [Finset.card_filter_add_card_filter_not]
    have hpz : (P.filter fun A => z ∈ A) = (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∈ A) := by
      ext A
      simp [P, and_assoc]
    have hpn : (P.filter fun A => z ∉ A) = (F.filter fun A => x ∈ A ∧ y ∈ A ∧ z ∉ A) := by
      ext A
      simp [P, and_assoc]
    rw [hpz, hpn] at hpcount
    have hdp : D.card ≤ P.card := by omega
    let N := F.filter fun A => x ∉ A
    let Y := F.filter fun A => y ∈ A
    have hxcount : freq F x + N.card = F.card := by
      exact Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
    have hncount : (N.filter fun A => y ∈ A).card + (N.filter fun A => y ∉ A).card = N.card := by
      rw [Finset.card_filter_add_card_filter_not]
    have hycount : (Y.filter fun A => x ∈ A).card + (Y.filter fun A => x ∉ A).card = Y.card := by
      rw [Finset.card_filter_add_card_filter_not]
    have hnd : (N.filter fun A => y ∉ A) = D := by
      ext A
      simp [N, D, and_assoc]
    have hyp : (Y.filter fun A => x ∈ A) = P := by
      ext A
      simp [Y, P, and_comm, and_left_comm, and_assoc]
    have hyn : (Y.filter fun A => x ∉ A) = (N.filter fun A => y ∈ A) := by
      ext A
      simp [Y, N, and_comm, and_left_comm, and_assoc]
    rw [hnd] at hncount
    rw [hyp, hyn] at hycount
    have hyfreq : Y.card = freq F y := rfl
    by_cases hw : Abundant F x
    · exact ⟨x, hw⟩
    · refine ⟨y, ?_⟩
      unfold Abundant at hw ⊢
      omega

theorem twin_outside_abundant (F : Finset (Finset α)) (hc : UC F) (A : Finset α) (z w : α) (ha : A ∈ F) (hai : insert z A ∈ F) (hz : z ∉ A) (hw : w ∈ A) (hs : ∀ B ∈ F, w ∉ B → ∀ C ∈ F, w ∉ C → B ∪ insert z A = C ∪ insert z A → B ≠ C → (z ∉ B ∨ z ∉ C) ∧ ∀ D ∈ F, w ∉ D → D ∪ insert z A = B ∪ insert z A → D = B ∨ D = C) : Abundant F w := by
    classical
    let k := fun B : Finset α => B ∪ insert z A
    let r := fun D : Finset α => Classical.epsilon (fun B : Finset α => B ∈ F ∧ w ∉ B ∧ z ∉ B ∧ k B = D)
    let g := fun B : Finset α => if z ∉ B ∧ r (k B) = B then B ∪ A else k B
    have hk : ∀ B : Finset α, k B = insert z (B ∪ A) := by
      intro B
      ext a
      simp [k, or_comm, or_left_comm, or_assoc]
    have hg : ∀ B : Finset α, insert z (g B) = k B := by
      intro B
      unfold g
      split
      · exact (hk B).symm
      · rw [hk B]
        simp
    have hgz : ∀ B : Finset α, z ∉ g B ↔ z ∉ B ∧ r (k B) = B := by
      intro B
      unfold g
      by_cases h : z ∉ B ∧ r (k B) = B
      · rw [if_pos h]
        exact iff_of_true (by simp [h.1, hz]) h
      · rw [if_neg h, hk B]
        exact iff_of_false (fun hn => hn (Finset.mem_insert_self _ _)) (by rw [← hk B]; exact h)
    have hcard : (F.filter fun B => w ∉ B).card ≤ (F.filter fun B => w ∈ B).card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro B hB
        obtain ⟨hb, _⟩ := Finset.mem_filter.mp hB
        apply Finset.mem_filter.mpr
        unfold g
        split
        · exact ⟨hc B hb A ha, Finset.mem_union.mpr (Or.inr hw)⟩
        · exact ⟨hc B hb (insert z A) hai, Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem hw))⟩
      · intro B hB C hC he
        change g B = g C at he
        obtain ⟨hb, hbw⟩ := Finset.mem_filter.mp hB
        obtain ⟨hc', hcw⟩ := Finset.mem_filter.mp hC
        have heq : k B = k C := by
          rw [← hg B, ← hg C, he]
        by_contra hne
        obtain ⟨hor, htwo⟩ := hs B hb hbw C hc' hcw heq hne
        have hex : ∃ D : Finset α, D ∈ F ∧ w ∉ D ∧ z ∉ D ∧ k D = k B := by
          rcases hor with hzb | hzc
          · exact ⟨B, hb, hbw, hzb, rfl⟩
          · exact ⟨C, hc', hcw, hzc, heq.symm⟩
        have hr : r (k B) ∈ F ∧ w ∉ r (k B) ∧ z ∉ r (k B) ∧ k (r (k B)) = k B := by
          exact Classical.epsilon_spec hex
        have hsame : (z ∉ B ∧ r (k B) = B) ↔ (z ∉ C ∧ r (k B) = C) := by
          have hi := hgz C
          rw [← he, ← heq] at hi
          exact (hgz B).symm.trans hi
        obtain ⟨hrf, hrw, hrz, hrk⟩ := hr
        rcases htwo (r (k B)) hrf hrw hrk with h | h
        · have hzb : z ∉ B := by rw [← h]; exact hrz
          have hrc := (hsame.mp ⟨hzb, h⟩).2
          exact hne (h.symm.trans hrc)
        · have hzc : z ∉ C := by rw [← h]; exact hrz
          have hrb := (hsame.mpr ⟨hzc, h⟩).2
          exact hne (hrb.symm.trans h)
    have hcount := Finset.card_filter_add_card_filter_not (s := F) (fun B => w ∈ B)
    unfold Abundant freq
    omega

theorem triple_minimal_twin_outside_winner (F : Finset (Finset α)) (hc : UC F) (x y z : α) (hzx : z ≠ x) (hzy : z ≠ y) (ht : ({x,y,z} : Finset α) ∈ F) (hs : ∀ A ∈ F, A.Nonempty → x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∉ F → (∀ E ∈ F, E ⊂ A → insert z E ∉ F) → ∃ w ∈ A, ∀ B ∈ F, w ∉ B → ∀ C ∈ F, w ∉ C → B ∪ insert z A = C ∪ insert z A → B ≠ C → (z ∉ B ∨ z ∉ C) ∧ ∀ D ∈ F, w ∉ D → D ∪ insert z A = B ∪ insert z A → D = B ∨ D = C) : Winner F := by
    by_contra hn
    have h : ∀ n : ℕ, ∀ A ∈ F, A.card < n → x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∈ F := by
      intro n
      induction n with
      | zero =>
        intro A ha hlt
        omega
      | succ n ih =>
        intro A ha hlt hxa hya hza hi
        by_contra hbad
        have hne : A.Nonempty := by
          apply Finset.nonempty_iff_ne_empty.mpr
          intro he
          have hsingle : ({z} : Finset α) ∈ F := by
            simpa [he] using hi
          exact hn ⟨z, singleton_abundant F hc z hsingle⟩
        have hmin : ∀ E ∈ F, E ⊂ A → insert z E ∉ F := by
          intro E he hsub hei
          have hlt' := Finset.card_lt_card hsub
          have hgood := ih E he (by omega) (fun hx => hxa (hsub.1 hx)) (fun hy => hya (hsub.1 hy)) (fun hz => hza (hsub.1 hz)) hei
          have hu := hc A ha (E ∪ {x,y}) hgood
          rw [← Finset.union_assoc, Finset.union_eq_left.mpr hsub.1] at hu
          exact hbad hu
        obtain ⟨w, hw, hfiber⟩ := hs A ha hne hxa hya hza hi hbad hmin
        exact hn ⟨w, twin_outside_abundant F hc A z w ha hi hza hw hfiber⟩
    apply hn
    apply triple_completed_twins_winner F hc x y z hzx hzy ht
    intro A ha
    exact h (A.card + 1) A ha (by omega)

theorem outside_abundant_of_erasable_double_fibers (F : Finset (Finset α)) (hc : UC F) (T : Finset α) (z w : α) (ht : T ∈ F) (hz : z ∈ T) (hw : w ∈ T) (hwz : w ≠ z) (hs : ∀ B ∈ F, w ∉ B → ∀ C ∈ F, w ∉ C → B ∪ T = C ∪ T → B ≠ C → (B ∪ T).erase z ∈ F ∧ ∀ D ∈ F, w ∉ D → D ∪ T = B ∪ T → D = B ∨ D = C) : Abundant F w := by
    classical
    let L := F.filter fun B => w ∉ B
    let g : Finset α → Finset α := fun U =>
      if h : ∃ B ∈ L, B ∪ T = U then h.choose else ∅
    have hg (B : Finset α) (hb : B ∈ L) : g (B ∪ T) ∈ L ∧ g (B ∪ T) ∪ T = B ∪ T := by
      have he : ∃ C ∈ L, C ∪ T = B ∪ T := ⟨B, hb, rfl⟩
      dsimp only [g]
      rw [dif_pos he]
      exact he.choose_spec
    let f : Finset α → Finset α := fun B =>
      if B = g (B ∪ T) then B ∪ T else (B ∪ T).erase z
    have hrec (B : Finset α) : insert z (f B) = B ∪ T := by
      have hzu : z ∈ B ∪ T := Finset.mem_union.mpr (Or.inr hz)
      dsimp only [f]
      split
      · exact Finset.insert_eq_of_mem hzu
      · exact Finset.insert_erase hzu
    have hle : L.card ≤ (F.filter fun B => w ∈ B).card := by
      apply Finset.card_le_card_of_injOn f
      · intro B hb
        change B ∈ L at hb
        obtain ⟨hbF, hbw⟩ := Finset.mem_filter.mp hb
        have hwu : w ∈ B ∪ T := Finset.mem_union.mpr (Or.inr hw)
        apply Finset.mem_filter.mpr
        dsimp only [f]
        split
        · exact ⟨hc B hbF T ht, hwu⟩
        · rename_i hne
          obtain ⟨hgL, hgU⟩ := hg B hb
          obtain ⟨hgF, hgw⟩ := Finset.mem_filter.mp hgL
          have herase := (hs B hbF hbw _ hgF hgw hgU.symm hne).1
          exact ⟨herase, Finset.mem_erase.mpr ⟨hwz, hwu⟩⟩
      · intro B hb C hC he
        change B ∈ L at hb
        change C ∈ L at hC
        change f B = f C at he
        have hu : B ∪ T = C ∪ T := by
          rw [← hrec B, ← hrec C, he]
        by_contra hne
        obtain ⟨hbF, hbw⟩ := Finset.mem_filter.mp hb
        obtain ⟨hcF, hcw⟩ := Finset.mem_filter.mp hC
        obtain ⟨hgL, hgU⟩ := hg B hb
        obtain ⟨hgF, hgw⟩ := Finset.mem_filter.mp hgL
        have htwo := (hs B hbF hbw C hcF hcw hu hne).2 _ hgF hgw hgU
        have hdiff : B ∪ T ≠ (B ∪ T).erase z := by
          intro h
          have hzu : z ∈ B ∪ T := Finset.mem_union.mpr (Or.inr hz)
          have hz' : z ∈ (B ∪ T).erase z := by
            rw [← h]
            exact hzu
          exact (Finset.mem_erase.mp hz').1 rfl
        dsimp only [f] at he
        rw [← hu] at he
        rcases htwo with hB | hC'
        · have hnC : C ≠ g (B ∪ T) := fun h => hne (h.trans hB).symm
          rw [if_pos hB.symm, if_neg hnC] at he
          exact hdiff he
        · have hnB : B ≠ g (B ∪ T) := fun h => hne (h.trans hC')
          rw [if_neg hnB, if_pos hC'.symm] at he
          exact hdiff he.symm
    have hsum := Finset.card_filter_add_card_filter_not (s := F) (fun B => w ∈ B)
    unfold Abundant freq
    dsimp only [L] at hle
    omega

theorem twin_outside_abundant_of_joint_erasures (F : Finset (Finset α)) (hc : UC F) (A : Finset α) (z w : α) (ha : A ∈ F) (hai : insert z A ∈ F) (hz : z ∉ A) (hw : w ∈ A) (hs : ∀ B ∈ F, w ∉ B → ∀ C ∈ F, w ∉ C → B ∪ insert z A = C ∪ insert z A → B ≠ C → (z ∈ B → z ∈ C → (B ∪ insert z A).erase z ∈ F) ∧ ∀ D ∈ F, w ∉ D → D ∪ insert z A = B ∪ insert z A → D = B ∨ D = C) : Abundant F w := by
    have hwz : w ≠ z := by
      intro he
      exact hz (he ▸ hw)
    have herase (D : Finset α) (hd : D ∈ F) (hdz : z ∉ D) :
        (D ∪ insert z A).erase z ∈ F := by
      have he : (D ∪ insert z A).erase z = D ∪ A := by
        ext u
        by_cases hu : u = z
        · subst u
          simp [hdz, hz]
        · simp [hu]
      rw [he]
      exact hc D hd A ha
    apply outside_abundant_of_erasable_double_fibers F hc (insert z A) z w hai
      (Finset.mem_insert_self z A) (Finset.mem_insert.mpr (Or.inr hw)) hwz
    intro B hb hbw C hC hcw he hne
    obtain ⟨hjoint, htwo⟩ := hs B hb hbw C hC hcw he hne
    refine ⟨?_, htwo⟩
    by_cases hbz : z ∈ B
    · by_cases hcz : z ∈ C
      · exact hjoint hbz hcz
      · rw [he]
        exact herase C hC hcz
    · exact herase B hb hbz

theorem triple_minimal_twin_joint_erasures_winner (F : Finset (Finset α)) (hc : UC F) (x y z : α) (hzx : z ≠ x) (hzy : z ≠ y) (ht : ({x,y,z} : Finset α) ∈ F) (hs : ∀ A ∈ F, A.Nonempty → x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∉ F → (∀ E ∈ F, E ⊂ A → insert z E ∉ F) → ∃ w ∈ A, ∀ B ∈ F, w ∉ B → ∀ C ∈ F, w ∉ C → B ∪ insert z A = C ∪ insert z A → B ≠ C → (z ∈ B → z ∈ C → (B ∪ insert z A).erase z ∈ F) ∧ ∀ D ∈ F, w ∉ D → D ∪ insert z A = B ∪ insert z A → D = B ∨ D = C) : Winner F := by
    by_contra hn
    apply hn
    apply triple_completed_twins_winner F hc x y z hzx hzy ht
    have hall : ∀ n : ℕ, ∀ A ∈ F, A.card = n → x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∈ F := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        intro A ha hcard hax hay haz hai
        by_contra hbad
        have hne : A.Nonempty := by
          by_contra he
          have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
          have hsingle : ({z} : Finset α) ∈ F := by
            simpa [hempty] using hai
          exact hn ⟨z, singleton_abundant F hc z hsingle⟩
        have hmin : ∀ E ∈ F, E ⊂ A → insert z E ∉ F := by
          intro E he hsub hei
          have hlt : E.card < n := by
            rw [← hcard]
            exact Finset.card_lt_card hsub
          have hex : x ∉ E := fun hx => hax (hsub.1 hx)
          have hey : y ∉ E := fun hy => hay (hsub.1 hy)
          have hez : z ∉ E := fun hz => haz (hsub.1 hz)
          have hpair := ih E.card hlt E he rfl hex hey hez hei
          have hu := hc A ha (E ∪ {x,y}) hpair
          have hae : A ∪ E = A := by
            ext u
            simp only [Finset.mem_union]
            exact ⟨fun h => h.elim id (fun hu => hsub.1 hu), Or.inl⟩
          rw [← Finset.union_assoc, hae] at hu
          exact hbad hu
        obtain ⟨w, hw, hf⟩ := hs A ha hne hax hay haz hai hbad hmin
        exact hn ⟨w, twin_outside_abundant_of_joint_erasures F hc A z w ha hai haz hw hf⟩
    intro A ha
    exact hall A.card A ha rfl

theorem union_fiber_erasure_capacity (F : Finset (Finset α)) (T U : Finset α) (w : α) (hu : U ∈ F) (hsub : T ⊆ U) (hw : w ∈ T) : 1 + (T.filter fun z => z ≠ w ∧ U.erase z ∈ F).card ≤ (F.filter fun A => w ∈ A ∧ A ∪ T = U).card := by
    let E := T.filter fun z => z ≠ w ∧ U.erase z ∈ F
    let V := F.filter fun A => w ∈ A ∧ A ∪ T = U
    have hwU : w ∈ U := hsub hw
    have hUV : U ∈ V := by
      refine Finset.mem_filter.mpr ⟨hu, hwU, ?_⟩
      ext a
      rw [Finset.mem_union]
      exact ⟨fun h => h.elim id (fun ha => hsub ha), Or.inl⟩
    have hbound : E.card ≤ (V.erase U).card := by
      apply Finset.card_le_card_of_injOn (fun z => U.erase z)
      · intro z hz
        obtain ⟨hzT, hne, hzF⟩ := Finset.mem_filter.mp hz
        change U.erase z ∈ V.erase U
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro he
          have hm : z ∈ U.erase z := by
            rw [he]
            exact hsub hzT
          exact (Finset.mem_erase.mp hm).1 rfl
        · refine Finset.mem_filter.mpr ⟨hzF, Finset.mem_erase.mpr ⟨Ne.symm hne, hwU⟩, ?_⟩
          ext a
          rw [Finset.mem_union, Finset.mem_erase]
          constructor
          · intro h
            rcases h with h | h
            · exact h.2
            · exact hsub h
          · intro ha
            by_cases he : a = z
            · subst a
              exact Or.inr hzT
            · exact Or.inl ⟨he, ha⟩
      · intro z hz v hv he
        change U.erase z = U.erase v at he
        by_contra hne
        have hzU : z ∈ U := hsub (Finset.mem_filter.mp hz).1
        have hm : z ∈ U.erase v := Finset.mem_erase.mpr ⟨hne, hzU⟩
        rw [← he] at hm
        exact (Finset.mem_erase.mp hm).1 rfl
    have hcard := Finset.card_erase_add_one hUV
    change 1 + E.card ≤ V.card
    omega

theorem outside_abundant_of_erasure_capacity (F : Finset (Finset α)) (hc : UC F) (T : Finset α) (w : α) (ht : T ∈ F) (hw : w ∈ T) (hs : ∀ U ∈ F, T ⊆ U → (F.filter fun A => w ∉ A ∧ A ∪ T = U).card ≤ 1 + (T.filter fun z => z ≠ w ∧ U.erase z ∈ F).card) : Abundant F w := by
    let N := F.filter fun A => w ∉ A
    let P := F.filter fun A => w ∈ A
    let I := F.filter fun U => T ⊆ U
    have hsplit (G J : Finset (Finset α)) (U : Finset α) (hu : U ∉ J) :
        (G.filter fun A => A ∪ T ∈ insert U J).card =
          (G.filter fun A => A ∪ T = U).card +
          (G.filter fun A => A ∪ T ∈ J).card := by
      have hd : Disjoint (G.filter fun A => A ∪ T = U)
          (G.filter fun A => A ∪ T ∈ J) := by
        apply Finset.disjoint_left.mpr
        intro A ha hb
        have he := (Finset.mem_filter.mp ha).2
        have hm := (Finset.mem_filter.mp hb).2
        rw [he] at hm
        exact hu hm
      rw [← Finset.card_union_of_disjoint hd]
      apply congrArg Finset.card
      ext A
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, and_or_left]
    have hle (J : Finset (Finset α)) : J ⊆ I →
        (N.filter fun A => A ∪ T ∈ J).card ≤
          (P.filter fun A => A ∪ T ∈ J).card := by
      refine Finset.induction_on J ?_ ?_
      · intro hj
        simp
      · intro U K hu ih hj
        rw [hsplit N K U hu, hsplit P K U hu]
        apply Nat.add_le_add
        · have hm : U ∈ I := hj (Finset.mem_insert_self U K)
          obtain ⟨hU, hTU⟩ := Finset.mem_filter.mp hm
          unfold N P
          rw [Finset.filter_filter, Finset.filter_filter]
          exact Nat.le_trans (hs U hU hTU)
            (union_fiber_erasure_capacity F T U w hU hTU hw)
        · apply ih
          intro A ha
          exact hj (Finset.mem_insert.mpr (Or.inr ha))
    have hfull (G : Finset (Finset α)) (hg : G ⊆ F) :
        (G.filter fun A => A ∪ T ∈ I) = G := by
      ext A
      rw [Finset.mem_filter]
      constructor
      · exact fun h => h.1
      · intro ha
        refine ⟨ha, Finset.mem_filter.mpr ⟨hc A (hg ha) T ht, ?_⟩⟩
        intro a hat
        exact Finset.mem_union.mpr (Or.inr hat)
    have h := hle I (fun _ ha => ha)
    rw [hfull N (Finset.filter_subset _ _), hfull P (Finset.filter_subset _ _)] at h
    have hcard : P.card + N.card = F.card :=
      Finset.card_filter_add_card_filter_not (s := F) (fun A => w ∈ A)
    change F.card ≤ 2 * P.card
    omega

theorem twin_outside_abundant_of_erasure_capacity (F : Finset (Finset α)) (hc : UC F) (A : Finset α) (z w : α) (ha : A ∈ F) (hai : insert z A ∈ F) (hz : z ∉ A) (hw : w ∈ A) (hs : ∀ U ∈ F, insert z A ⊆ U → (F.filter fun B => w ∉ B ∧ B ∪ insert z A = U).card ≤ 1 + (A.filter fun t => t ≠ w ∧ U.erase t ∈ F).card ∨ ((F.filter fun B => w ∉ B ∧ B ∪ insert z A = U).card ≤ 2 + (A.filter fun t => t ≠ w ∧ U.erase t ∈ F).card ∧ (U.erase z ∈ F ∨ ∃ B ∈ F, z ∉ B ∧ B ∪ insert z A = U))) : Abundant F w := by
    apply outside_abundant_of_erasure_capacity F hc (insert z A) w hai (Finset.mem_insert_of_mem hw)
    intro U hu hsub
    let E := A.filter fun t => t ≠ w ∧ U.erase t ∈ F
    let D := (insert z A).filter fun t => t ≠ w ∧ U.erase t ∈ F
    have hed : E ⊆ D := by
      intro t ht
      obtain ⟨hta, hp⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hta, hp⟩
    rcases hs U hu hsub with h | ⟨h, hr⟩
    · exact Nat.le_trans h (Nat.add_le_add_left (Finset.card_le_card hed) 1)
    · have herz : U.erase z ∈ F := by
        rcases hr with he | ⟨B, hb, hbz, he⟩
        · exact he
        · have heq : U.erase z = B ∪ A := by
            rw [← he]
            ext t
            by_cases htz : t = z
            · subst t
              simp [hz, hbz]
            · simp [htz]
          rw [heq]
          exact hc B hb A ha
      have hzw : z ≠ w := by
        intro he
        exact hz (he.symm ▸ hw)
      have hze : z ∉ E := by
        intro he
        exact hz (Finset.mem_filter.mp he).1
      have hins : insert z E ⊆ D := by
        intro t ht
        rcases Finset.mem_insert.mp ht with he | he
        · subst t
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self z A, hzw, herz⟩
        · exact hed he
      have hcard := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hze] at hcard
      change (F.filter fun B => w ∉ B ∧ B ∪ insert z A = U).card ≤ 2 + E.card at h
      change (F.filter fun B => w ∉ B ∧ B ∪ insert z A = U).card ≤ 1 + D.card
      omega

theorem triple_minimal_twin_erasure_capacity_winner (F : Finset (Finset α)) (hc : UC F) (x y z : α) (hzx : z ≠ x) (hzy : z ≠ y) (ht : ({x,y,z} : Finset α) ∈ F) (hs : ∀ A ∈ F, A.Nonempty → x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∉ F → (∀ E ∈ F, E ⊂ A → insert z E ∉ F) → ∃ w ∈ A, ∀ U ∈ F, insert z A ⊆ U → (F.filter fun B => w ∉ B ∧ B ∪ insert z A = U).card ≤ 1 + (A.filter fun t => t ≠ w ∧ U.erase t ∈ F).card ∨ ((F.filter fun B => w ∉ B ∧ B ∪ insert z A = U).card ≤ 2 + (A.filter fun t => t ≠ w ∧ U.erase t ∈ F).card ∧ (U.erase z ∈ F ∨ ∃ B ∈ F, z ∉ B ∧ B ∪ insert z A = U))) : Winner F := by
    by_contra hn
    have aux : ∀ n : ℕ, ∀ A ∈ F, A.card < n → x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∈ F := by
      intro n
      induction n with
      | zero =>
        intro A ha hcard
        omega
      | succ n ih =>
        intro A ha hcard hx hy hz hai
        by_contra hbad
        have hne : A.Nonempty := by
          by_contra hem
          have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hem
          subst A
          have hsingle : ({z} : Finset α) ∈ F := by
            simpa using hai
          exact hn ⟨z, singleton_abundant F hc z hsingle⟩
        have hmin : ∀ E ∈ F, E ⊂ A → insert z E ∉ F := by
          intro E he hsub hei
          have hlt := Finset.card_lt_card hsub
          have hen : E.card < n := by omega
          have hex : x ∉ E := fun h => hx (hsub.1 h)
          have hey : y ∉ E := fun h => hy (hsub.1 h)
          have hez : z ∉ E := fun h => hz (hsub.1 h)
          have hp := ih E he hen hex hey hez hei
          have hu := hc A ha (E ∪ {x,y}) hp
          rw [← union_assoc, Finset.union_eq_left.mpr hsub.1] at hu
          exact hbad hu
        obtain ⟨w, hw, hcap⟩ := hs A ha hne hx hy hz hai hbad hmin
        exact hn ⟨w, twin_outside_abundant_of_erasure_capacity F hc A z w ha hai hz hw hcap⟩
    apply hn
    apply triple_completed_twins_winner F hc x y z hzx hzy ht
    intro A ha hx hy hz hai
    exact aux (A.card + 1) A ha (Nat.lt_succ_self _) hx hy hz hai

theorem union_fiber_multiple_erasure_capacity (F : Finset (Finset α)) (T U : Finset α) (w : α) (P : Finset (Finset α)) (hu : U ∈ F) (hsub : T ⊆ U) (hw : w ∈ T) (hp : ∀ D ∈ P, D ⊆ T ∧ w ∉ D ∧ 2 ≤ D.card ∧ U \ D ∈ F) : 1 + (T.filter fun z => z ≠ w ∧ U.erase z ∈ F).card + P.card ≤ (F.filter fun A => w ∈ A ∧ A ∪ T = U).card := by
    let E := T.filter fun z => z ≠ w ∧ U.erase z ∈ F
    let Q := E.image fun z => ({z} : Finset α)
    have hq : ∀ D ∈ Q, D ⊆ T ∧ w ∉ D ∧ U \ D ∈ F ∧ D.card = 1 := by
      intro D hd
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨ht, htw, he⟩ := Finset.mem_filter.mp ht
      have heq : U \ {t} = U.erase t := by
        ext a
        simp [and_comm]
      refine ⟨Finset.singleton_subset_iff.mpr ht, ?_, ?_, Finset.card_singleton t⟩
      · simpa using Ne.symm htw
      · rw [heq]
        exact he
    have hqc : Q.card = E.card := by
      apply Finset.card_image_of_injective
      intro a b hab
      simpa using hab
    have hzero : (∅ : Finset α) ∉ Q := by
      intro h
      have hcard := (hq ∅ h).2.2.2
      simp at hcard
    have hdis : Disjoint (insert (∅ : Finset α) Q) P := by
      rw [Finset.disjoint_left]
      intro D hd hdp
      have htwo := (hp D hdp).2.2.1
      rcases Finset.mem_insert.mp hd with he | he
      · subst D
        simp at htwo
      · have hone := (hq D he).2.2.2
        omega
    let R := insert (∅ : Finset α) Q ∪ P
    have hrc : R.card = 1 + E.card + P.card := by
      dsimp [R]
      rw [Finset.card_union_of_disjoint hdis, Finset.card_insert_of_notMem hzero, hqc]
      omega
    have hr : ∀ D ∈ R, D ⊆ T ∧ w ∉ D ∧ U \ D ∈ F := by
      intro D hd
      rcases Finset.mem_union.mp hd with hd | hd
      · rcases Finset.mem_insert.mp hd with he | he
        · subst D
          simp [hu]
        · obtain ⟨hs, hn, hf, _⟩ := hq D he
          exact ⟨hs, hn, hf⟩
      · obtain ⟨hs, hn, _, hf⟩ := hp D hd
        exact ⟨hs, hn, hf⟩
    have hrecover : ∀ D ∈ R, U \ (U \ D) = D := by
      intro D hd
      have hs := (hr D hd).1
      ext a
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · intro ha
        by_contra hn
        exact ha.2 ⟨ha.1, hn⟩
      · intro ha
        exact ⟨hsub (hs ha), fun h => h.2 ha⟩
    change 1 + E.card + P.card ≤ _
    rw [← hrc]
    apply Finset.card_le_card_of_injOn (fun D : Finset α => U \ D)
    · intro D hd
      obtain ⟨hs, hn, hf⟩ := hr D hd
      refine Finset.mem_filter.mpr ⟨hf, Finset.mem_sdiff.mpr ⟨hsub hw, hn⟩, ?_⟩
      ext a
      rw [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro ha
        rcases ha with ha | ha
        · exact ha.1
        · exact hsub ha
      · intro ha
        by_cases had : a ∈ D
        · exact Or.inr (hs had)
        · exact Or.inl ⟨ha, had⟩
    · intro D hd B hb he
      change U \ D = U \ B at he
      calc
        D = U \ (U \ D) := (hrecover D hd).symm
        _ = U \ (U \ B) := by rw [he]
        _ = B := hrecover B hb

theorem outside_abundant_of_multiple_erasure_capacity (F : Finset (Finset α)) (hc : UC F) (T : Finset α) (w : α) (ht : T ∈ F) (hw : w ∈ T) (hs : ∀ U ∈ F, T ⊆ U → ∃ P : Finset (Finset α), (∀ D ∈ P, D ⊆ T ∧ w ∉ D ∧ 2 ≤ D.card ∧ U \ D ∈ F) ∧ (F.filter fun B => w ∉ B ∧ B ∪ T = U).card ≤ 1 + (T.filter fun z => z ≠ w ∧ U.erase z ∈ F).card + P.card) : Abundant F w := by
    have hcount : ∀ S : Finset (Finset α), (∀ U ∈ S, U ∈ F ∧ T ⊆ U) →
        (F.filter fun B => w ∉ B ∧ B ∪ T ∈ S).card ≤
        (F.filter fun B => w ∈ B ∧ B ∪ T ∈ S).card := by
      intro S
      refine Finset.induction_on S ?_ ?_
      · simp
      · intro U R hu ih hS
        obtain ⟨hf, hsub⟩ := hS U (Finset.mem_insert_self U R)
        have hi := ih (fun V hv => hS V (Finset.mem_insert.mpr (Or.inr hv)))
        obtain ⟨P, hp, hb⟩ := hs U hf hsub
        have hcap := union_fiber_multiple_erasure_capacity F T U w P hf hsub hw hp
        have hsplit (p : Finset α → Prop) [DecidablePred p] :
            (F.filter fun B => p B ∧ B ∪ T ∈ insert U R).card =
            (F.filter fun B => p B ∧ B ∪ T = U).card +
            (F.filter fun B => p B ∧ B ∪ T ∈ R).card := by
          have he : (F.filter fun B => p B ∧ B ∪ T ∈ insert U R) =
              (F.filter fun B => p B ∧ B ∪ T = U) ∪
              (F.filter fun B => p B ∧ B ∪ T ∈ R) := by
            ext B
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union]
            constructor
            · rintro ⟨h1, h2, h3 | h3⟩
              · exact Or.inl ⟨h1, h2, h3⟩
              · exact Or.inr ⟨h1, h2, h3⟩
            · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
              · exact ⟨h1, h2, Or.inl h3⟩
              · exact ⟨h1, h2, Or.inr h3⟩
          have hd : Disjoint (F.filter fun B => p B ∧ B ∪ T = U)
              (F.filter fun B => p B ∧ B ∪ T ∈ R) := by
            rw [Finset.disjoint_left]
            intro B h1 h2
            have heq := (Finset.mem_filter.mp h1).2.2
            have hm := (Finset.mem_filter.mp h2).2.2
            rw [heq] at hm
            exact hu hm
          rw [he, Finset.card_union_of_disjoint hd]
        rw [hsplit (fun B => w ∉ B), hsplit (fun B => w ∈ B)]
        exact Nat.add_le_add (le_trans hb hcap) hi
    let S := F.filter fun U => T ⊆ U
    have hall := hcount S (fun U hu => Finset.mem_filter.mp hu)
    have hfull (p : Finset α → Prop) [DecidablePred p] :
        (F.filter fun B => p B ∧ B ∪ T ∈ S) = F.filter p := by
      ext B
      constructor
      · intro hb
        obtain ⟨hf, hp, _⟩ := Finset.mem_filter.mp hb
        exact Finset.mem_filter.mpr ⟨hf, hp⟩
      · intro hb
        obtain ⟨hf, hp⟩ := Finset.mem_filter.mp hb
        have hsub : T ⊆ B ∪ T := by
          intro a ha
          exact Finset.mem_union.mpr (Or.inr ha)
        have hm : B ∪ T ∈ S := Finset.mem_filter.mpr ⟨hc B hf T ht, hsub⟩
        exact Finset.mem_filter.mpr ⟨hf, hp, hm⟩
    rw [hfull (fun B => w ∉ B), hfull (fun B => w ∈ B)] at hall
    have hpart := Finset.card_filter_add_card_filter_not (s := F) (fun B => w ∈ B)
    unfold Abundant freq
    omega

theorem twin_outside_abundant_of_multiple_erasure_capacity (F : Finset (Finset α)) (hc : UC F) (A : Finset α) (z w : α) (ha : A ∈ F) (hai : insert z A ∈ F) (hz : z ∉ A) (hw : w ∈ A) (hs : ∀ U ∈ F, insert z A ⊆ U → ∃ P : Finset (Finset α), (∀ D ∈ P, D ⊆ insert z A ∧ w ∉ D ∧ 2 ≤ D.card ∧ U \ D ∈ F) ∧ ((F.filter fun B => w ∉ B ∧ B ∪ insert z A = U).card ≤ 1 + (A.filter fun t => t ≠ w ∧ U.erase t ∈ F).card + P.card ∨ ((F.filter fun B => w ∉ B ∧ B ∪ insert z A = U).card ≤ 2 + (A.filter fun t => t ≠ w ∧ U.erase t ∈ F).card + P.card ∧ (U.erase z ∈ F ∨ ∃ B ∈ F, z ∉ B ∧ B ∪ insert z A = U)))) : Abundant F w := by
    apply outside_abundant_of_multiple_erasure_capacity F hc (insert z A) w hai (Finset.mem_insert.mpr (Or.inr hw))
    intro U hu hsub
    obtain ⟨P, hp, hb⟩ := hs U hu hsub
    refine ⟨P, hp, ?_⟩
    have hinc : (A.filter fun t => t ≠ w ∧ U.erase t ∈ F) ⊆
        ((insert z A).filter fun t => t ≠ w ∧ U.erase t ∈ F) := by
      intro t ht
      obtain ⟨hta, he⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert.mpr (Or.inr hta), he⟩
    rcases hb with hb | ⟨hb, hd⟩
    · have hle := Finset.card_le_card hinc
      omega
    · have hdel : U.erase z ∈ F := by
        rcases hd with hd | ⟨B, hbf, hbz, he⟩
        · exact hd
        · have heq : (B ∪ insert z A).erase z = B ∪ A := by
            ext t
            by_cases htz : t = z
            · subst t
              simp [hbz, hz]
            · simp [htz]
          rw [← he, heq]
          exact hc B hbf A ha
      have hzw : z ≠ w := by
        intro he
        exact hz (he.symm ▸ hw)
      have hmore : insert z (A.filter fun t => t ≠ w ∧ U.erase t ∈ F) ⊆
          ((insert z A).filter fun t => t ≠ w ∧ U.erase t ∈ F) := by
        intro t ht
        rcases Finset.mem_insert.mp ht with he | ht
        · subst t
          exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self z A, hzw, hdel⟩
        · exact hinc ht
      have hne : z ∉ (A.filter fun t => t ≠ w ∧ U.erase t ∈ F) := by
        intro hm
        exact hz (Finset.mem_filter.mp hm).1
      have hle := Finset.card_le_card hmore
      rw [Finset.card_insert_of_notMem hne] at hle
      omega

theorem triple_minimal_twin_multiple_erasure_capacity_winner (F : Finset (Finset α)) (hc : UC F) (x y z : α) (hzx : z ≠ x) (hzy : z ≠ y) (ht : ({x,y,z} : Finset α) ∈ F) (hs : ∀ A ∈ F, 3 ≤ A.card → x ∉ A → y ∉ A → z ∉ A → insert z A ∈ F → A ∪ {x,y} ∉ F → (∀ E ∈ F, E ⊂ A → insert z E ∉ F) → ∃ w ∈ A, ∀ U ∈ F, insert z A ⊆ U → ∃ P : Finset (Finset α), (∀ D ∈ P, D ⊆ insert z A ∧ w ∉ D ∧ 2 ≤ D.card ∧ U \ D ∈ F) ∧ ((F.filter fun B => w ∉ B ∧ B ∪ insert z A = U).card ≤ 1 + (A.filter fun t => t ≠ w ∧ U.erase t ∈ F).card + P.card ∨ ((F.filter fun B => w ∉ B ∧ B ∪ insert z A = U).card ≤ 2 + (A.filter fun t => t ≠ w ∧ U.erase t ∈ F).card + P.card ∧ (U.erase z ∈ F ∨ ∃ B ∈ F, z ∉ B ∧ B ∪ insert z A = U)))) : Winner F := by
    by_contra hn
    apply hn
    apply triple_completed_twins_winner F hc x y z hzx hzy ht
    intro A
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      intro ha hx hy hz hai
      by_contra hbad
      have hlarge : 3 ≤ A.card := by
        by_contra hsmall
        have hcases : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
        rcases hcases with h0 | h1 | h2
        · have he : A = ∅ := Finset.card_eq_zero.mp h0
          rw [he] at hai
          exact hn ⟨z, singleton_abundant F hc z (by simpa using hai)⟩
        · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
          rw [hu] at ha
          exact hn ⟨u, singleton_abundant F hc u ha⟩
        · obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp h2
          rw [he] at ha
          rcases pair_abundant F hc u v huv ha with hu | hv
          · exact hn ⟨u, hu⟩
          · exact hn ⟨v, hv⟩
      have hmin : ∀ E ∈ F, E ⊂ A → insert z E ∉ F := by
        intro E he hsub hei
        have hep := ih E hsub he (fun h => hx (hsub.1 h))
          (fun h => hy (hsub.1 h)) (fun h => hz (hsub.1 h)) hei
        have hu := hc A ha (E ∪ {x,y}) hep
        rw [← Finset.union_assoc, Finset.union_eq_left.mpr hsub.1] at hu
        exact hbad hu
      obtain ⟨w, hw, hcap⟩ := hs A ha hlarge hx hy hz hai hbad hmin
      exact hn ⟨w, twin_outside_abundant_of_multiple_erasure_capacity F hc A z w ha hai hz hw hcap⟩

theorem fiber_capacity_injective_compensation (I : Finset α) (a b : α → ℕ) (r : α → α) (hr : ∀ i ∈ I, b i < a i → r i ∈ I ∧ a i + a (r i) ≤ b i + b (r i)) (hinj : ∀ i ∈ I, b i < a i → ∀ j ∈ I, b j < a j → r i = r j → i = j) : (∑ i ∈ I, a i) ≤ ∑ i ∈ I, b i := by
    let D := I.filter fun i => b i < a i
    have him : D.image r ⊆ I := by
      intro j hj
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hj
      obtain ⟨hiI, hlt⟩ := Finset.mem_filter.mp hi
      rw [← he]
      exact (hr i hiI hlt).1
    have hin : Set.InjOn r (↑D : Set α) := by
      intro i hi j hj he
      obtain ⟨hiI, hi'⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjI, hj'⟩ := Finset.mem_filter.mp hj
      exact hinj i hiI hi' j hjI hj' he
    have hbound : (∑ i ∈ D, (a i - b i)) + (∑ i ∈ D, ((b (r i) - a (r i)) - (a i - b i))) = ∑ i ∈ D.image r, (b i - a i) := by
      rw [Finset.sum_image hin, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      obtain ⟨hiI, hlt⟩ := Finset.mem_filter.mp hi
      have hp := (hr i hiI hlt).2
      omega
    have hrest : (∑ i ∈ I \ D.image r, (b i - a i)) + (∑ i ∈ D.image r, (b i - a i)) = ∑ i ∈ I, (b i - a i) := by
      rw [Finset.sum_sdiff him]
    have htotal : (∑ i ∈ I, a i) + (∑ i ∈ I, (b i - a i)) = (∑ i ∈ I, b i) + (∑ i ∈ D, (a i - b i)) := by
      change (∑ i ∈ I, a i) + (∑ i ∈ I, (b i - a i)) = (∑ i ∈ I, b i) + (∑ i ∈ I.filter (fun i => b i < a i), (a i - b i))
      rw [Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : b i < a i
      · rw [if_pos h]
        omega
      · rw [if_neg h]
        omega
    omega

theorem selective_erasure_downward (F E : Finset (Finset α)) (x : α) (hE : E ⊆ F.filter (fun A => x ∈ A)) (hu : UC ((F \ E) ∪ E.image (fun A => A.erase x))) : ∀ B ∈ E, ∀ A ∈ F, x ∈ A → A ⊆ B → A ∈ E := by
    intro B hB A hA hx hAB
    by_contra hAE
    have hxB : x ∈ B := (Finset.mem_filter.mp (hE hB)).2
    have h₁ : A ∈ (F \ E) ∪ E.image (fun C => C.erase x) :=
      Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hA, hAE⟩))
    have h₂ : B.erase x ∈ (F \ E) ∪ E.image (fun C => C.erase x) :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨B, hB, rfl⟩))
    have h := hu A h₁ (B.erase x) h₂
    have heq : A ∪ B = B := by
      apply Finset.ext
      intro y
      rw [Finset.mem_union]
      exact ⟨fun hy => hy.elim (fun ha => hAB ha) (fun hb => hb), Or.inr⟩
    rw [Finset.union_erase_of_mem hx, heq] at h
    rcases Finset.mem_union.mp h with hleft | hright
    · exact (Finset.mem_sdiff.mp hleft).2 hB
    · obtain ⟨C, _, hC⟩ := Finset.mem_image.mp hright
      change C.erase x = B at hC
      rw [← hC] at hxB
      exact (Finset.mem_erase.mp hxB).1 rfl

theorem selective_erasure_union_forced (F E : Finset (Finset α)) (x : α) (hE : E ⊆ F.filter (fun A => x ∈ A)) (hu : UC ((F \ E) ∪ E.image (fun A => A.erase x))) : ∀ A ∈ E, ∀ B ∈ F, (B ∈ E ∨ x ∉ B) → (A ∪ B).erase x ∉ F → A ∪ B ∈ E := by
    intro A hA B hB hBE hmiss
    have hxA : x ∈ A := (Finset.mem_filter.mp (hE hA)).2
    have h₁ : A.erase x ∈ (F \ E) ∪ E.image (fun C => C.erase x) :=
      Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨A, hA, rfl⟩))
    have h₂ : B.erase x ∈ (F \ E) ∪ E.image (fun C => C.erase x) := by
      rcases hBE with hBE | hxB
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨B, hBE, rfl⟩))
      · have hnE : B ∉ E := by
          intro hBE
          exact hxB (Finset.mem_filter.mp (hE hBE)).2
        rw [Finset.erase_eq_of_notMem hxB]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hB, hnE⟩))
    have h := hu (A.erase x) h₁ (B.erase x) h₂
    rw [← Finset.erase_union_distrib] at h
    rcases Finset.mem_union.mp h with hleft | hright
    · exact (hmiss (Finset.mem_sdiff.mp hleft).1).elim
    · obtain ⟨C, hCE, hC⟩ := Finset.mem_image.mp hright
      change C.erase x = (A ∪ B).erase x at hC
      have hxC : x ∈ C := (Finset.mem_filter.mp (hE hCE)).2
      have hxAB : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hxA)
      have heq : C = A ∪ B := by
        rw [← Finset.insert_erase hxC, hC, Finset.insert_erase hxAB]
      rw [← heq]
      exact hCE

theorem selective_erasure_uc_of_horn (F E : Finset (Finset α)) (x : α) (hc : UC F) (hE : E ⊆ F.filter (fun A => x ∈ A)) (hdown : ∀ B ∈ E, ∀ A ∈ F, x ∈ A → A ⊆ B → A ∈ E) (hforce : ∀ A ∈ E, ∀ B ∈ F, (B ∈ E ∨ x ∉ B) → (A ∪ B).erase x ∉ F → A ∪ B ∈ E) : UC ((F \ E) ∪ E.image (fun A => A.erase x)) := by
    let G := (F \ E) ∪ E.image (fun A => A.erase x)
    have keep : ∀ C ∈ F, C ∉ E → C ∈ G := by
      intro C hCF hCE
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hCF, hCE⟩))
    have erased : ∀ A ∈ E, ∀ B ∈ F, (B ∈ E ∨ x ∉ B) → A.erase x ∪ B.erase x ∈ G := by
      intro A hAE B hBF hB
      rw [← Finset.erase_union_distrib]
      by_cases h : (A ∪ B).erase x ∈ F
      · apply keep _ h
        intro hE'
        have hx := (Finset.mem_filter.mp (hE hE')).2
        exact (Finset.mem_erase.mp hx).1 rfl
      · have hAB := hforce A hAE B hBF hB h
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨A ∪ B, hAB, rfl⟩))
    have mixed : ∀ A ∈ E, ∀ B ∈ F \ E, A.erase x ∪ B ∈ G := by
      intro A hAE B hB
      obtain ⟨hBF, hBE⟩ := Finset.mem_sdiff.mp hB
      by_cases hxB : x ∈ B
      · have heq : A.erase x ∪ B = A ∪ B := by
          apply Finset.ext
          intro y
          by_cases hy : y = x
          · subst y
            simp [hxB]
          · simp [Finset.mem_union, Finset.mem_erase, hy]
        rw [heq]
        have hAF := (Finset.mem_filter.mp (hE hAE)).1
        apply keep _ (hc A hAF B hBF)
        intro hAB
        exact hBE (hdown (A ∪ B) hAB B hBF hxB Finset.subset_union_right)
      · have h := erased A hAE B hBF (Or.inr hxB)
        rw [Finset.erase_eq_of_notMem hxB] at h
        exact h
    intro A hA B hB
    change A ∪ B ∈ G
    rcases Finset.mem_union.mp hA with hA | hA
    · rcases Finset.mem_union.mp hB with hB | hB
      · obtain ⟨hAF, hAE⟩ := Finset.mem_sdiff.mp hA
        obtain ⟨hBF, hBE⟩ := Finset.mem_sdiff.mp hB
        apply keep _ (hc A hAF B hBF)
        intro hAB
        have hx := (Finset.mem_filter.mp (hE hAB)).2
        rcases Finset.mem_union.mp hx with hxA | hxB
        · exact hAE (hdown (A ∪ B) hAB A hAF hxA Finset.subset_union_left)
        · exact hBE (hdown (A ∪ B) hAB B hBF hxB Finset.subset_union_right)
      · obtain ⟨D, hDE, rfl⟩ := Finset.mem_image.mp hB
        rw [Finset.union_comm]
        exact mixed D hDE A hA
    · obtain ⟨C, hCE, rfl⟩ := Finset.mem_image.mp hA
      rcases Finset.mem_union.mp hB with hB | hB
      · exact mixed C hCE B hB
      · obtain ⟨D, hDE, rfl⟩ := Finset.mem_image.mp hB
        exact erased C hCE D (Finset.mem_filter.mp (hE hDE)).1 (Or.inl hDE)

theorem selective_erasure_card_iff_no_collision (F E : Finset (Finset α)) (x : α) (hE : E ⊆ F.filter (fun A => x ∈ A)) : ((F \ E) ∪ E.image (fun A => A.erase x)).card = F.card ↔ ∀ A ∈ E, A.erase x ∉ F := by
    have hsub : E ⊆ F := by
      intro A hA
      exact (Finset.mem_filter.mp (hE hA)).1
    have himg : (E.image (fun A => A.erase x)).card = E.card := by
      apply Finset.card_image_iff.mpr
      intro A hA B hB h
      change A.erase x = B.erase x at h
      have hxA := (Finset.mem_filter.mp (hE hA)).2
      have hxB := (Finset.mem_filter.mp (hE hB)).2
      calc
        A = insert x (A.erase x) := (Finset.insert_erase hxA).symm
        _ = insert x (B.erase x) := by rw [h]
        _ = B := Finset.insert_erase hxB
    have hsum : (F \ E).card + (E.image (fun A => A.erase x)).card = F.card := by
      rw [himg]
      exact Finset.card_sdiff_add_card_eq_card hsub
    rw [← hsum, Finset.card_union_eq_card_add_card, Finset.disjoint_left]
    constructor
    · intro hd A hA hF
      have hn : A.erase x ∉ E := by
        intro he
        exact Finset.notMem_erase x A (Finset.mem_filter.mp (hE he)).2
      have hk : A.erase x ∈ F \ E := Finset.mem_sdiff.mpr ⟨hF, hn⟩
      exact hd hk (Finset.mem_image.mpr ⟨A, hA, rfl⟩)
    · intro h B hB hi
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hi
      exact h A hA (Finset.mem_sdiff.mp hB).1

theorem seed_horn_closure_closed (F : Finset (Finset α)) (x : α) (P : Finset α) (hP : P ∈ F) (hx : x ∈ P) (H : Finset (Finset α) → Prop) (hH : ∀ E, H E ↔ E ⊆ F.filter (fun A => x ∈ A) ∧ P ∈ E ∧ (∀ B ∈ E, ∀ A ∈ F, x ∈ A → A ⊆ B → A ∈ E) ∧ (∀ A ∈ E, ∀ B ∈ F, (B ∈ E ∨ x ∉ B) → (A ∪ B).erase x ∉ F → A ∪ B ∈ E)) [DecidablePred (fun A => ∀ E, H E → A ∈ E)] (hc : UC F) : H ((F.filter (fun A => x ∈ A)).filter (fun A => ∀ E, H E → A ∈ E)) := by
    apply (hH _).mpr
    refine ⟨Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨hP, hx⟩, ?_⟩
      intro E hE
      exact ((hH E).mp hE).2.1
    · intro B hB A hA hxA hAB
      have hBall := (Finset.mem_filter.mp hB).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨hA, hxA⟩, ?_⟩
      intro E hE
      exact ((hH E).mp hE).2.2.1 B (hBall E hE) A hA hxA hAB
    · intro A hA B hB hor hn
      obtain ⟨hAx, hAall⟩ := Finset.mem_filter.mp hA
      obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp hAx
      have hu : A ∪ B ∈ F := hc A hAF B hB
      have hxu : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hxA)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨hu, hxu⟩, ?_⟩
      intro E hE
      have horE : B ∈ E ∨ x ∉ B := by
        rcases hor with hBs | hnx
        · exact Or.inl ((Finset.mem_filter.mp hBs).2 E hE)
        · exact Or.inr hnx
      exact ((hH E).mp hE).2.2.2 A (hAall E hE) B hB horE hn

theorem seed_horn_closure_collision_free_iff (F : Finset (Finset α)) (x : α) (P : Finset α) (hP : P ∈ F) (hx : x ∈ P) (H : Finset (Finset α) → Prop) (hH : ∀ E, H E ↔ E ⊆ F.filter (fun A => x ∈ A) ∧ P ∈ E ∧ (∀ B ∈ E, ∀ A ∈ F, x ∈ A → A ⊆ B → A ∈ E) ∧ (∀ A ∈ E, ∀ B ∈ F, (B ∈ E ∨ x ∉ B) → (A ∪ B).erase x ∉ F → A ∪ B ∈ E)) [DecidablePred (fun A => ∀ E, H E → A ∈ E)] (hc : UC F) : (∀ A ∈ ((F.filter (fun A => x ∈ A)).filter (fun A => ∀ E, H E → A ∈ E)), A.erase x ∉ F) ↔ ∃ E : Finset (Finset α), E ⊆ F.filter (fun A => x ∈ A) ∧ P ∈ E ∧ UC ((F \ E) ∪ E.image (fun A => A.erase x)) ∧ ((F \ E) ∪ E.image (fun A => A.erase x)).card = F.card := by
    let D := (F.filter (fun A => x ∈ A)).filter (fun A => ∀ E, H E → A ∈ E)
    have hD : H D := seed_horn_closure_closed F x P hP hx H hH hc
    constructor
    · intro hfree
      obtain ⟨hsub, hseed, hdown, hforce⟩ := (hH D).mp hD
      refine ⟨D, hsub, hseed, ?_, ?_⟩
      · exact selective_erasure_uc_of_horn F D x hc hsub hdown hforce
      · exact (selective_erasure_card_iff_no_collision F D x hsub).mpr hfree
    · rintro ⟨E, hsub, hseed, hu, hcard⟩
      have hdown := selective_erasure_downward F E x hsub hu
      have hforce := selective_erasure_union_forced F E x hsub hu
      have hE : H E := (hH E).mpr ⟨hsub, hseed, hdown, hforce⟩
      have hfree := (selective_erasure_card_iff_no_collision F E x hsub).mp hcard
      intro A hA
      have hAE : A ∈ E := (Finset.mem_filter.mp hA).2 E hE
      exact hfree A hAE

theorem greatest_triple_label_of_path_separation (T : Finset α) (S : Finset (Finset α)) (hT : T.card = 3) (hne : S.Nonempty) (hconn : ∀ A ∈ S, ∀ B ∈ S, Relation.ReflTransGen (fun X Y : Finset α => X ∈ S ∧ Y ∈ S ∧ ((X ∩ Y) \ T).Nonempty) A B) (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ A ∈ S, ∀ B ∈ S, a ∈ A → b ∉ A → b ∈ B → a ∉ B → ¬ Relation.ReflTransGen (fun X Y : Finset α => X ∈ S ∧ Y ∈ S ∧ ((X ∩ Y) \ T).Nonempty ∧ (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) A B) : ∃ A ∈ S, ∀ B ∈ S, B ∩ T ⊆ A ∩ T := by
    have hchoose : ∀ n : ℕ, ∀ X ∈ S, 3 ≤ (X ∩ T).card + n →
        ∃ A ∈ S, ∀ B ∈ S, (B ∩ T).card ≤ (A ∩ T).card := by
      intro n
      induction n with
      | zero =>
        intro X hX hx
        use X, hX
        intro Y hY
        have hy : (Y ∩ T).card ≤ T.card := by
          apply Finset.card_le_card
          intro z hz
          exact (Finset.mem_inter.mp hz).2
        omega
      | succ n ih =>
        intro X hX hx
        by_cases h : ∃ Y ∈ S, (X ∩ T).card < (Y ∩ T).card
        · obtain ⟨Y, hY, hy⟩ := h
          apply ih Y hY
          omega
        · use X, hX
          intro Y hY
          exact Nat.le_of_not_lt (fun hlt => h ⟨Y, hY, hlt⟩)
    obtain ⟨X, hX⟩ := hne
    obtain ⟨A, hA, hmax⟩ := hchoose 3 X hX (by omega)
    use A, hA
    intro B hB b hb
    obtain ⟨hbB, hbT⟩ := Finset.mem_inter.mp hb
    apply Finset.mem_inter.mpr
    constructor
    · by_contra hbA
      have havoid : ∀ Y : Finset α,
          Relation.ReflTransGen (fun U V : Finset α =>
            U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty) A Y →
          b ∉ Y ∧ ∀ a ∈ A ∩ T,
            Relation.ReflTransGen (fun U V : Finset α =>
              U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧
              (a ∉ U ∨ b ∉ U) ∧ (a ∉ V ∨ b ∉ V)) A Y := by
        intro Y hp
        induction hp with
        | refl =>
          exact ⟨hbA, fun _ _ => Relation.ReflTransGen.refl⟩
        | tail hprev hedge ih =>
          rename_i U V
          obtain ⟨hU, hV, hlink⟩ := hedge
          have hbV : b ∉ V := by
            intro hby
            have hsub : A ∩ T ⊆ V ∩ T := by
              intro a ha
              have haA := (Finset.mem_inter.mp ha).1
              have haT := (Finset.mem_inter.mp ha).2
              apply Finset.mem_inter.mpr
              constructor
              · by_contra hna
                have hab : a ≠ b := by
                  intro he
                  subst a
                  exact hbA haA
                apply hsep a haT b hbT hab A hA V hV haA hbA hby hna
                exact Relation.ReflTransGen.tail (ih.2 a ha)
                  ⟨hU, hV, hlink, Or.inr ih.1, Or.inl hna⟩
              · exact haT
            have hstrict : A ∩ T ⊂ V ∩ T := by
              constructor
              · exact hsub
              · intro hrev
                have hm : b ∈ A ∩ T := hrev (Finset.mem_inter.mpr ⟨hby, hbT⟩)
                exact hbA (Finset.mem_inter.mp hm).1
            exact (Nat.not_lt_of_ge (hmax V hV)) (Finset.card_lt_card hstrict)
          constructor
          · exact hbV
          · intro a ha
            exact Relation.ReflTransGen.tail (ih.2 a ha)
              ⟨hU, hV, hlink, Or.inr ih.1, Or.inr hbV⟩
      exact (havoid B (hconn A hA B hB)).1 hbB
    · exact hbT

theorem strict_label_descent_after_greatest_deletion (T : Finset α) (S R : Finset (Finset α)) (hT : T.card = 3) (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ A ∈ S, ∀ B ∈ S, a ∈ A → b ∉ A → b ∈ B → a ∉ B → ¬ Relation.ReflTransGen (fun X Y : Finset α => X ∈ S ∧ Y ∈ S ∧ ((X ∩ Y) \ T).Nonempty ∧ (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) A B) (G : Finset α) (hG : G ∈ S) (hgreat : ∀ A ∈ S, A ∩ T ⊆ G ∩ T) (hR : R ⊆ S.filter (fun A => A ∩ T ≠ G ∩ T)) (hne : R.Nonempty) (hconn : ∀ A ∈ R, ∀ B ∈ R, Relation.ReflTransGen (fun X Y : Finset α => X ∈ R ∧ Y ∈ R ∧ ((X ∩ Y) \ T).Nonempty) A B) : ∃ H ∈ R, H ∩ T ⊂ G ∩ T ∧ ∀ A ∈ R, A ∩ T ⊆ H ∩ T := by
    have hsub : R ⊆ S := by
      intro A hA
      exact (Finset.mem_filter.mp (hR hA)).1
    have hsepR : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ A ∈ R, ∀ B ∈ R,
        a ∈ A → b ∉ A → b ∈ B → a ∉ B →
        ¬ Relation.ReflTransGen (fun X Y : Finset α =>
          X ∈ R ∧ Y ∈ R ∧ ((X ∩ Y) \ T).Nonempty ∧
          (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) A B := by
      intro a ha b hb hab A hA B hB haA hbA hbB haB hp
      apply hsep a ha b hb hab A (hsub hA) B (hsub hB) haA hbA hbB haB
      have hlift : (fun X Y : Finset α =>
          X ∈ R ∧ Y ∈ R ∧ ((X ∩ Y) \ T).Nonempty ∧
          (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) ≤
          (fun X Y : Finset α =>
          X ∈ S ∧ Y ∈ S ∧ ((X ∩ Y) \ T).Nonempty ∧
          (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) := by
        intro X Y h
        exact ⟨hsub h.1, hsub h.2.1, h.2.2⟩
      exact Relation.ReflTransGen.mono hlift A B hp
    obtain ⟨H, hH, hmax⟩ :=
      greatest_triple_label_of_path_separation T R hT hne hconn hsepR
    refine ⟨H, hH, ?_, hmax⟩
    apply Finset.ssubset_iff_subset_ne.mpr
    exact ⟨hgreat H (hsub hH), (Finset.mem_filter.mp (hR hH)).2⟩

theorem exclusive_path_with_neutral_interior (T : Finset α) (S : Finset (Finset α)) (a b : α) (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) (A B : Finset α) (hA : A ∈ S) (hB : B ∈ S) (haA : a ∈ A) (hbA : b ∉ A) (hbB : b ∈ B) (haB : a ∉ B) (hp : Relation.ReflTransGen (fun X Y : Finset α => X ∈ S ∧ Y ∈ S ∧ ((X ∩ Y) \ T).Nonempty ∧ (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) A B) : ∃ X ∈ S, ∃ Y ∈ S, a ∈ X ∧ b ∉ X ∧ b ∈ Y ∧ a ∉ Y ∧ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ b ∉ U ∧ a ∉ V) X Y := by
    by_contra hnone
    let R : Finset α → Finset α → Prop := fun U V =>
      U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ b ∉ U ∧ a ∉ V
    let P : Finset α → Prop := fun Z =>
      b ∉ Z ∧ ∃ X ∈ S, a ∈ X ∧ b ∉ X ∧ Relation.ReflTransGen R X Z
    have hstep : ∀ U V : Finset α, P U →
        (U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧
          (a ∉ U ∨ b ∉ U) ∧ (a ∉ V ∨ b ∉ V)) → P V := by
      intro U V hP hedge
      obtain ⟨hU, hV, hUV, hleft, hright⟩ := hedge
      obtain ⟨hbU, X, hX, haX, hbX, hXU⟩ := hP
      by_cases haV : a ∈ V
      · have hbV : b ∉ V := by
          rcases hright with h | h
          · exact False.elim (h haV)
          · exact h
        exact ⟨hbV, V, hV, haV, hbV, Relation.ReflTransGen.refl⟩
      · have hRV : R U V := ⟨hU, hV, hUV, hbU, haV⟩
        have hXV : Relation.ReflTransGen R X V :=
          Relation.ReflTransGen.tail hXU hRV
        have hbV : b ∉ V := by
          intro hbV
          exact hnone ⟨X, hX, V, hV, haX, hbX, hbV, haV, hXV⟩
        exact ⟨hbV, X, hX, haX, hbX, hXV⟩
    have hreach : ∀ Z : Finset α,
        Relation.ReflTransGen (fun X Y : Finset α =>
          X ∈ S ∧ Y ∈ S ∧ ((X ∩ Y) \ T).Nonempty ∧
          (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) A Z → P Z := by
      intro Z hZ
      induction hZ with
      | refl =>
        exact ⟨hbA, A, hA, haA, hbA, Relation.ReflTransGen.refl⟩
      | tail hprev hedge ih =>
        exact hstep _ _ ih hedge
    have hPB : P B := hreach B hp
    exact hPB.1 hbB

theorem neutral_path_shortcut_of_outside_intersection (T : Finset α) (S : Finset (Finset α)) (a b : α) (p : ℕ → Finset α) (n : ℕ) (hp : ∀ k < n, p k ∈ S ∧ p (k + 1) ∈ S ∧ ((p k ∩ p (k + 1)) \ T).Nonempty ∧ b ∉ p k ∧ a ∉ p (k + 1)) (i j : ℕ) (hgap : i + 1 < j) (hj : j ≤ n) (hchord : ((p i ∩ p j) \ T).Nonempty) : ∃ m < n, ∃ q : ℕ → Finset α, q 0 = p 0 ∧ q m = p n ∧ ∀ k < m, q k ∈ S ∧ q (k + 1) ∈ S ∧ ((q k ∩ q (k + 1)) \ T).Nonempty ∧ b ∉ q k ∧ a ∉ q (k + 1) := by
    let d := j - (i + 1)
    have hd : i + 1 + d = j := by
      dsimp [d]
      omega
    let q : ℕ → Finset α := fun k => if k ≤ i then p k else p (k + d)
    have hleft : ∀ k : ℕ, k ≤ i → q k = p k := by
      intro k hk
      exact if_pos hk
    have hright : ∀ k : ℕ, i < k → q k = p (k + d) := by
      intro k hk
      exact if_neg (by omega)
    refine ⟨n - d, by omega, q, hleft 0 (by omega), ?_, ?_⟩
    · rw [hright (n - d) (by omega), Nat.sub_add_cancel (by omega : d ≤ n)]
    · intro k hk
      by_cases hki : k < i
      · rw [hleft k (by omega), hleft (k + 1) (by omega)]
        exact hp k (by omega)
      · by_cases heq : k = i
        · subst k
          rw [hleft i (by omega), hright (i + 1) (by omega), hd]
          obtain ⟨hiS, _, _, hbi, _⟩ := hp i (by omega)
          have hlast := hp (j - 1) (by omega)
          rw [show j - 1 + 1 = j by omega] at hlast
          obtain ⟨_, hjS, _, _, haj⟩ := hlast
          exact ⟨hiS, hjS, hchord, hbi, haj⟩
        · rw [hright k (by omega), hright (k + 1) (by omega)]
          rw [show k + 1 + d = k + d + 1 by omega]
          exact hp (k + d) (by omega)

theorem chordless_neutral_path_of_reachability (T : Finset α) (S : Finset (Finset α)) (a b : α) (A B : Finset α) (haA : a ∈ A) (haB : a ∉ B) (hp : Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ b ∉ U ∧ a ∉ V) A B) : ∃ n : ℕ, 0 < n ∧ ∃ p : ℕ → Finset α, p 0 = A ∧ p n = B ∧ (∀ k < n, p k ∈ S ∧ p (k + 1) ∈ S ∧ ((p k ∩ p (k + 1)) \ T).Nonempty ∧ b ∉ p k ∧ a ∉ p (k + 1)) ∧ ∀ i j : ℕ, i + 1 < j → j ≤ n → ((p i ∩ p j) \ T) = ∅ := by
    let R : Finset α → Finset α → Prop := fun U V =>
      U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ b ∉ U ∧ a ∉ V
    let W : Finset α → ℕ → Prop := fun C n =>
      ∃ p : ℕ → Finset α, p 0 = A ∧ p n = C ∧ ∀ k < n, R (p k) (p (k + 1))
    have hext : ∀ D E, (∃ n, W D n) → R D E → ∃ n, W E n := by
      intro D E hw hDE
      obtain ⟨n, p, h0, hn, he⟩ := hw
      let q : ℕ → Finset α := fun k => if k ≤ n then p k else E
      have hq : ∀ k : ℕ, k ≤ n → q k = p k := by
        intro k hk
        exact if_pos hk
      have hlast : q (n + 1) = E := by
        exact if_neg (by omega)
      refine ⟨n + 1, q, (hq 0 (by omega)).trans h0, hlast, ?_⟩
      intro k hk
      by_cases hkn : k < n
      · rw [hq k (by omega), hq (k + 1) (by omega)]
        exact he k hkn
      · have heq : k = n := by omega
        subst k
        rw [hq n (by omega), hn, hlast]
        exact hDE
    have hwalk : ∀ C, Relation.ReflTransGen R A C → ∃ n, W C n := by
      intro C h
      induction h with
      | refl =>
        refine ⟨0, fun _ => A, rfl, rfl, ?_⟩
        intro k hk
        omega
      | tail hprev hDE ih =>
        exact hext _ _ ih hDE
    have hex : ∃ n, W B n := hwalk B hp
    letI : DecidablePred (W B) := Classical.decPred _
    let n := Nat.find hex
    have hw : W B n := Nat.find_spec hex
    obtain ⟨p, h0, hn, he⟩ := hw
    have hpos : 0 < n := by
      by_contra h
      have hz : n = 0 := by omega
      rw [hz, h0] at hn
      exact haB (hn ▸ haA)
    refine ⟨n, hpos, p, h0, hn, he, ?_⟩
    intro i j hgap hj
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro hchord
    obtain ⟨m, hm, q, hq0, hqm, hqe⟩ :=
      neutral_path_shortcut_of_outside_intersection T S a b p n he i j hgap hj hchord
    have hshort : W B m := ⟨q, hq0.trans h0, hqm.trans hn, hqe⟩
    exact Nat.find_min hex hm hshort

theorem outside_witness_incidence_on_chordless_path (T : Finset α) (p : ℕ → Finset α) (n : ℕ) (hchordless : ∀ i j : ℕ, i + 1 < j → j ≤ n → ((p i ∩ p j) \ T) = ∅) (k : ℕ) (hk : k < n) (x : α) (hx : x ∈ (p k ∩ p (k + 1)) \ T) : ∀ j ≤ n, x ∈ p j ↔ j = k ∨ j = k + 1 := by
    obtain ⟨hxpair, hxT⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxk, hxnext⟩ := Finset.mem_inter.mp hxpair
    intro j hj
    constructor
    · intro hxj
      have hlo : k ≤ j := by
        by_contra h
        have hmem : x ∈ (p j ∩ p (k + 1)) \ T :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxj, hxnext⟩, hxT⟩
        rw [hchordless j (k + 1) (by omega) (by omega)] at hmem
        exact Finset.notMem_empty x hmem
      have hhi : j ≤ k + 1 := by
        by_contra h
        have hmem : x ∈ (p k ∩ p j) \ T :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxk, hxj⟩, hxT⟩
        rw [hchordless k j (by omega) hj] at hmem
        exact Finset.notMem_empty x hmem
      omega
    · intro h
      rcases h with h | h
      · rw [h]
        exact hxk
      · rw [h]
        exact hxnext

theorem injective_outside_witnesses_on_chordless_path (T : Finset α) (p : ℕ → Finset α) (n : ℕ) (hedge : ∀ k < n, ((p k ∩ p (k + 1)) \ T).Nonempty) (hchordless : ∀ i j : ℕ, i + 1 < j → j ≤ n → ((p i ∩ p j) \ T) = ∅) : ∃ w : Fin n → α, Function.Injective w ∧ ∀ k : Fin n, w k ∉ T ∧ ∀ j ≤ n, w k ∈ p j ↔ j = k.val ∨ j = k.val + 1 := by
    let w : Fin n → α := fun k => Classical.choose (hedge k.val k.isLt)
    have hw : ∀ k : Fin n, w k ∈ (p k.val ∩ p (k.val + 1)) \ T := by
      intro k
      exact Classical.choose_spec (hedge k.val k.isLt)
    have hinc : ∀ k : Fin n, w k ∉ T ∧ ∀ j ≤ n, w k ∈ p j ↔ j = k.val ∨ j = k.val + 1 := by
      intro k
      constructor
      · exact (Finset.mem_sdiff.mp (hw k)).2
      · exact outside_witness_incidence_on_chordless_path T p n hchordless k.val k.isLt (w k) (hw k)
    refine ⟨w, ?_, hinc⟩
    intro i j hij
    have hi : w i ∈ p i.val :=
      ((hinc i).2 i.val (by omega)).mpr (Or.inl rfl)
    have hj : w j ∈ p j.val :=
      ((hinc j).2 j.val (by omega)).mpr (Or.inl rfl)
    rw [hij] at hi
    rw [← hij] at hj
    have h1 := ((hinc j).2 i.val (by omega)).mp hi
    have h2 := ((hinc i).2 j.val (by omega)).mp hj
    apply Fin.ext
    omega

theorem injective_generators_on_chordless_neutral_path (T : Finset α) (a b : α) (ha : a ∈ T) (hb : b ∈ T) (p : ℕ → Finset α) (n : ℕ) (hn : 0 < n) (ha0 : a ∈ p 0) (hbn : b ∈ p n) (hedge : ∀ k < n, ((p k ∩ p (k + 1)) \ T).Nonempty ∧ b ∉ p k ∧ a ∉ p (k + 1)) (hchordless : ∀ i j : ℕ, i + 1 < j → j ≤ n → ((p i ∩ p j) \ T) = ∅) : Function.Injective (fun i : Fin (n + 1) => p i.val) ∧ ∀ i ≤ n, p i ≠ T := by
    have hsep : ∀ i j : ℕ, i < j → j ≤ n → p i ≠ p j := by
      intro i j hij hj heq
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ k =>
          have hnot := (hedge k (by omega)).2.2
          rw [heq] at ha0
          exact hnot ha0
      | succ k =>
        have hk : k < n := by omega
        obtain ⟨x, hx⟩ := (hedge k hk).1
        have hinc := outside_witness_incidence_on_chordless_path T p n hchordless k hk x hx
        have hmem : x ∈ p (k + 1) :=
          (hinc (k + 1) (by omega)).mpr (Or.inr rfl)
        change p (k + 1) = p j at heq
        rw [heq] at hmem
        have hpos := (hinc j hj).mp hmem
        omega
    constructor
    · intro i j heq
      change p i.val = p j.val at heq
      have hi := i.isLt
      have hj := j.isLt
      apply Fin.ext
      by_cases hlt : i.val < j.val
      · exact False.elim (hsep i.val j.val hlt (by omega) heq)
      by_cases hgt : j.val < i.val
      · exact False.elim (hsep j.val i.val hgt (by omega) heq.symm)
      omega
    · intro i hi heq
      cases i with
      | zero =>
        have hnot := (hedge 0 hn).2.1
        rw [heq] at hnot
        exact hnot hb
      | succ k =>
        have hnot := (hedge k (by omega)).2.2
        change p (k + 1) = T at heq
        rw [heq] at hnot
        exact hnot ha

theorem induced_incidence_cycle_of_chordless_neutral_path (T : Finset α) (S : Finset (Finset α)) (a b : α) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) (p : ℕ → Finset α) (n : ℕ) (hn : 0 < n) (ha0 : a ∈ p 0) (hbn : b ∈ p n) (hedge : ∀ k < n, p k ∈ S ∧ p (k + 1) ∈ S ∧ ((p k ∩ p (k + 1)) \ T).Nonempty ∧ b ∉ p k ∧ a ∉ p (k + 1)) (hchordless : ∀ i j : ℕ, i + 1 < j → j ≤ n → ((p i ∩ p j) \ T) = ∅) : ∃ G : Fin (n + 2) → Finset α, ∃ x : Fin (n + 2) → α, Function.Injective G ∧ Function.Injective x ∧ G 0 = T ∧ x 0 = a ∧ x (Fin.last (n + 1)) = b ∧ (∀ i : Fin (n + 1), G i.succ = p i.val ∧ G i.succ ∈ S) ∧ ∀ i j : Fin (n + 2), x j ∈ G i ↔ j.val = i.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n + 1) := by
    obtain ⟨hg, hne⟩ := injective_generators_on_chordless_neutral_path T a b ha hb p n hn ha0 hbn (fun k hk => (hedge k hk).2.2) hchordless
    obtain ⟨w, hw, hwinc⟩ := injective_outside_witnesses_on_chordless_path T p n (fun k hk => (hedge k hk).2.2.1) hchordless
    have hexG : ∃ G : Fin (n + 2) → Finset α, ∀ i, G i = if i.val = 0 then T else p (i.val - 1) := by
      exact ⟨fun i => if i.val = 0 then T else p (i.val - 1), fun i => rfl⟩
    obtain ⟨G, hG⟩ := hexG
    have hexx : ∃ x : Fin (n + 2) → α, ∀ j, x j = if j.val = 0 then a else if h : j.val - 1 < n then w ⟨j.val - 1, h⟩ else b := by
      exact ⟨fun j => if j.val = 0 then a else if h : j.val - 1 < n then w ⟨j.val - 1, h⟩ else b, fun j => rfl⟩
    obtain ⟨x, hx⟩ := hexx
    have hgs (i : Fin (n + 2)) (k : ℕ) (hi : i.val = k + 1) : G i = p k := by
      rw [hG, if_neg (by omega)]
      have he : i.val - 1 = k := by omega
      rw [he]
    have hxa (j : Fin (n + 2)) (hj : j.val = 0) : x j = a := by
      rw [hx, if_pos hj]
    have hxb (j : Fin (n + 2)) (hj : j.val = n + 1) : x j = b := by
      have hz : j.val ≠ 0 := by omega
      have hk : ¬ j.val - 1 < n := by omega
      rw [hx, if_neg hz, dif_neg hk]
    have hcases (j : Fin (n + 2)) : (j.val = 0 ∧ x j = a) ∨ (j.val = n + 1 ∧ x j = b) ∨ ∃ k : Fin n, j.val = k.val + 1 ∧ x j = w k := by
      have hj := j.isLt
      by_cases hz : j.val = 0
      · exact Or.inl ⟨hz, hxa j hz⟩
      by_cases hl : j.val = n + 1
      · exact Or.inr (Or.inl ⟨hl, hxb j hl⟩)
      have hk : j.val - 1 < n := by omega
      right
      right
      refine ⟨⟨j.val - 1, hk⟩, ?_, ?_⟩
      · change j.val = j.val - 1 + 1
        omega
      · rw [hx, if_neg hz, dif_pos hk]
    have hinjG : Function.Injective G := by
      intro i j he
      have hil := i.isLt
      have hjl := j.isLt
      apply Fin.ext
      rw [hG i, hG j] at he
      by_cases hi : i.val = 0
      · by_cases hj : j.val = 0
        · omega
        · rw [if_pos hi, if_neg hj] at he
          exact False.elim (hne (j.val - 1) (by omega) he.symm)
      by_cases hj : j.val = 0
      · rw [if_neg hi, if_pos hj] at he
        exact False.elim (hne (i.val - 1) (by omega) he)
      rw [if_neg hi, if_neg hj] at he
      have huv : (⟨i.val - 1, by omega⟩ : Fin (n + 1)) = ⟨j.val - 1, by omega⟩ := by
        apply hg
        exact he
      have hv := congrArg Fin.val huv
      change i.val - 1 = j.val - 1 at hv
      omega
    have hinjx : Function.Injective x := by
      intro i j he
      apply Fin.ext
      rcases hcases i with ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨k, hi, ei⟩
      · rcases hcases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨l, hj, ej⟩
        · omega
        · rw [ei, ej] at he
          exact False.elim (hab he)
        · rw [ei, ej] at he
          apply False.elim
          apply (hwinc l).1
          rw [← he]
          exact ha
      · rcases hcases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨l, hj, ej⟩
        · rw [ei, ej] at he
          exact False.elim (hab he.symm)
        · omega
        · rw [ei, ej] at he
          apply False.elim
          apply (hwinc l).1
          rw [← he]
          exact hb
      · rcases hcases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨l, hj, ej⟩
        · rw [ei, ej] at he
          apply False.elim
          apply (hwinc k).1
          rw [he]
          exact ha
        · rw [ei, ej] at he
          apply False.elim
          apply (hwinc k).1
          rw [he]
          exact hb
        · rw [ei, ej] at he
          have hkl := hw he
          subst l
          omega
    have hzero : G 0 = T := by
      have hz : (0 : Fin (n + 2)).val = 0 := rfl
      rw [hG, if_pos hz]
    refine ⟨G, x, hinjG, hinjx, hzero, hxa 0 rfl, hxb (Fin.last (n + 1)) rfl, ?_, ?_⟩
    · intro i
      have hi := hgs i.succ i.val rfl
      refine ⟨hi, ?_⟩
      rw [hi]
      have hil := i.isLt
      by_cases hk : i.val < n
      · exact (hedge i.val hk).1
      · have he : i.val = n - 1 + 1 := by omega
        rw [he]
        exact (hedge (n - 1) (by omega)).2.1
    · intro i j
      have hil := i.isLt
      by_cases hi : i.val = 0
      · have he : G i = T := by
          rw [hG, if_pos hi]
        rw [he]
        rcases hcases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨k, hj, ej⟩
        · rw [ej]
          exact iff_of_true ha (by omega)
        · rw [ej]
          exact iff_of_true hb (by omega)
        · rw [ej]
          have hk := k.isLt
          exact iff_of_false (hwinc k).1 (by omega)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hi
      have hmn : m ≤ n := by omega
      rw [hgs i m hm]
      rcases hcases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨k, hj, ej⟩
      · rw [ej]
        cases m with
        | zero => exact iff_of_true ha0 (by omega)
        | succ r =>
          exact iff_of_false (hedge r (by omega)).2.2.2.2 (by omega)
      · rw [ej]
        by_cases he : m = n
        · subst m
          exact iff_of_true hbn (by omega)
        · exact iff_of_false (hedge m (by omega)).2.2.2.1 (by omega)
      · rw [ej, (hwinc k).2 m hmn]
        omega

theorem path_separation_of_induced_incidence_cycle_exclusion (T : Finset α) (S : Finset (Finset α)) (hcycle : ¬ ∃ n : ℕ, 0 < n ∧ ∃ G : Fin (n + 2) → Finset α, ∃ x : Fin (n + 2) → α, Function.Injective G ∧ Function.Injective x ∧ G 0 = T ∧ (∀ i : Fin (n + 1), G i.succ ∈ S) ∧ ∀ i j : Fin (n + 2), x j ∈ G i ↔ j.val = i.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n + 1)) : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ A ∈ S, ∀ B ∈ S, a ∈ A → b ∉ A → b ∈ B → a ∉ B → ¬ Relation.ReflTransGen (fun X Y : Finset α => X ∈ S ∧ Y ∈ S ∧ ((X ∩ Y) \ T).Nonempty ∧ (a ∉ X ∨ b ∉ X) ∧ (a ∉ Y ∨ b ∉ Y)) A B := by
    intro a ha b hb hab A hA B hB haA hbA hbB haB hp
    obtain ⟨X, hX, Y, hY, haX, hbX, hbY, haY, hpath⟩ :=
      exclusive_path_with_neutral_interior T S a b ha hb hab A B hA hB haA hbA hbB haB hp
    obtain ⟨n, hn, p, hp0, hpn, hedge, hchordless⟩ :=
      chordless_neutral_path_of_reachability T S a b X Y haX haY hpath
    have ha0 : a ∈ p 0 := by
      rw [hp0]
      exact haX
    have hbn : b ∈ p n := by
      rw [hpn]
      exact hbY
    obtain ⟨G, x, hG, hx, hGT, hxa, hxb, hGS, hinc⟩ :=
      induced_incidence_cycle_of_chordless_neutral_path T S a b ha hb hab p n hn ha0 hbn hedge hchordless
    apply hcycle
    exact ⟨n, hn, G, x, hG, hx, hGT, fun i => (hGS i).2, hinc⟩

theorem hereditary_greatest_triple_label_of_cycle_exclusion (T : Finset α) (S : Finset (Finset α)) (hT : T.card = 3) (hcycle : ¬ ∃ n : ℕ, 0 < n ∧ ∃ G : Fin (n + 2) → Finset α, ∃ x : Fin (n + 2) → α, Function.Injective G ∧ Function.Injective x ∧ G 0 = T ∧ (∀ i : Fin (n + 1), G i.succ ∈ S) ∧ ∀ i j : Fin (n + 2), x j ∈ G i ↔ j.val = i.val ∨ j.val + 1 = i.val ∨ (i.val = 0 ∧ j.val = n + 1)) : ∀ R ⊆ S, R.Nonempty → (∀ A ∈ R, ∀ B ∈ R, Relation.ReflTransGen (fun X Y : Finset α => X ∈ R ∧ Y ∈ R ∧ ((X ∩ Y) \ T).Nonempty) A B) → ∃ G ∈ R, ∀ A ∈ R, A ∩ T ⊆ G ∩ T := by
    intro R hR hne hconn
    refine greatest_triple_label_of_path_separation T R hT hne hconn ?_
    refine path_separation_of_induced_incidence_cycle_exclusion T R ?_
    intro hcycleR
    obtain ⟨n, hn, G, x, hG, hx, hGT, hGR, hinc⟩ := hcycleR
    apply hcycle
    exact ⟨n, hn, G, x, hG, hx, hGT, fun i => hR (hGR i), hinc⟩

theorem triple_label_descent_depth_bound (T : Finset α) (hT : T.card = 3) (p : ℕ → Finset α) (n : ℕ) (hdesc : ∀ k < n, p (k + 1) ∩ T ⊂ p k ∩ T) : n + (p n ∩ T).card ≤ 3 := by
    revert hdesc
    induction n with
    | zero =>
      intro _
      have hsub : (p 0 ∩ T).card ≤ T.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
    | succ n ih =>
      intro hdesc
      have hprev := ih (fun k hk => hdesc k (Nat.lt_succ_of_le (le_of_lt hk)))
      have hstep := Finset.card_lt_card (hdesc n (Nat.lt_succ_self n))
      omega

theorem lost_union_iff_deleted_coverage_witness (S C : Finset (Finset α)) (A : Finset α) (hrep : ∃ R ⊆ S, R.biUnion id = A) : (¬ ∃ R ⊆ S \ C, R.biUnion id = A) ↔ ∃ x ∈ A, (∃ G ∈ C, G ⊆ A ∧ x ∈ G) ∧ ∀ G ∈ S, G ⊆ A → x ∈ G → G ∈ C := by
    have hcover : ∀ R : Finset (Finset α), R.biUnion id = A →
        ∀ x ∈ A, ∃ G ∈ R, G ⊆ A ∧ x ∈ G := by
      intro R hR
      rw [← hR]
      intro x hx
      obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx
      exact ⟨G, hG, Finset.subset_biUnion_of_mem id hG, hxG⟩
    constructor
    · intro hlost
      by_contra hnone
      apply hlost
      refine ⟨(S \ C).filter (fun G => G ⊆ A), Finset.filter_subset _ _, ?_⟩
      apply Finset.Subset.antisymm
      · apply Finset.biUnion_subset_iff_forall_subset.mpr
        intro G hG
        exact (Finset.mem_filter.mp hG).2
      · intro x hx
        by_contra hmiss
        have hall : ∀ G ∈ S, G ⊆ A → x ∈ G → G ∈ C := by
          intro G hGS hGA hxG
          by_contra hGC
          apply hmiss
          apply Finset.mem_biUnion.mpr
          exact ⟨G, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hGS, hGC⟩, hGA⟩, hxG⟩
        obtain ⟨R, hRS, hRA⟩ := hrep
        obtain ⟨G, hGR, hGA, hxG⟩ := hcover R hRA x hx
        apply hnone
        exact ⟨x, hx, ⟨G, hall G (hRS hGR) hGA hxG, hGA, hxG⟩, hall⟩
    · rintro ⟨x, hx, _, hall⟩ ⟨R, hR, hRA⟩
      obtain ⟨G, hGR, hGA, hxG⟩ := hcover R hRA x hx
      obtain ⟨hGS, hGC⟩ := Finset.mem_sdiff.mp (hR hGR)
      exact hGC (hall G hGS hGA hxG)

theorem abundant_after_deletion_iff_frequency_loss (F L : Finset (Finset α)) (hL : L ⊆ F) (x : α) : Abundant (F \ L) x ↔ F.card + 2 * freq L x ≤ 2 * freq F x + L.card := by
    have hcard : (F \ L).card + L.card = F.card :=
      Finset.card_sdiff_add_card_eq_card hL
    have hfilter : (F \ L).filter (fun A => x ∈ A) =
        (F.filter (fun A => x ∈ A)) \ (L.filter (fun A => x ∈ A)) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hF, hnotL⟩, hx⟩
        exact ⟨⟨hF, hx⟩, fun h => hnotL h.1⟩
      · rintro ⟨⟨hF, hx⟩, hnotL⟩
        exact ⟨⟨hF, fun h => hnotL ⟨h, hx⟩⟩, hx⟩
    have hfreq : freq (F \ L) x + freq L x = freq F x := by
      unfold freq
      rw [hfilter]
      exact Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset_filter (fun A : Finset α => x ∈ A) hL)
    unfold Abundant
    omega

theorem winner_after_generator_deletion_avoids_common_label (F S C L : Finset (Finset α)) (D : Finset α) (hrep : ∀ A ∈ F, ∃ R ⊆ S, R.biUnion id = A) (hlost : ∀ A, A ∈ L ↔ A ∈ F ∧ ¬ ∃ R ⊆ S \ C, R.biUnion id = A) (hlabel : ∀ G ∈ C, D ⊆ G) (hnowin : ¬ Winner F) (hwin : Winner (F \ L)) : ∃ x, x ∉ D ∧ Abundant (F \ L) x ∧ 2 * freq L x < L.card := by
    have hLF : L ⊆ F := by
      intro A hA
      exact ((hlost A).mp hA).1
    have hcommon : ∀ A ∈ L, D ⊆ A := by
      intro A hA
      obtain ⟨hAF, havoid⟩ := (hlost A).mp hA
      obtain ⟨y, hy, ⟨G, hGC, hGA, hyG⟩, hcover⟩ :=
        (lost_union_iff_deleted_coverage_witness S C A (hrep A hAF)).mp havoid
      exact Finset.Subset.trans (hlabel G hGC) hGA
    obtain ⟨x, hx⟩ := hwin
    have hnot : ¬ Abundant F x := by
      intro h
      exact hnowin ⟨x, h⟩
    have hbalance := (abundant_after_deletion_iff_frequency_loss F L hLF x).mp hx
    have hlow : 2 * freq L x < L.card := by
      unfold Abundant at hnot
      omega
    refine ⟨x, ?_, hx, hlow⟩
    intro hxD
    have hfilter : L.filter (fun A => x ∈ A) = L := by
      apply Finset.filter_eq_self.mpr
      intro A hA
      exact hcommon A hA hxD
    have hfull : freq L x = L.card := by
      unfold freq
      rw [hfilter]
    omega

theorem minimal_triple_counterexample_deletion_deficit (F S C L : Finset (Finset α)) (T D : Finset α) (hT : T.card = 3) (hkeep : T ∈ S \ C) (hgen : ∀ A, A ∈ F ↔ ∃ R ⊆ S, R.biUnion id = A) (hlost : ∀ A, A ∈ L ↔ A ∈ F ∧ ¬ ∃ R ⊆ S \ C, R.biUnion id = A) (hne : L.Nonempty) (hlabel : ∀ G ∈ C, D ⊆ G) (hnowin : ¬ Winner F) (hmin : ∀ H : Finset (Finset α), UC H → T ∈ H → H.card < F.card → Winner H) : ∃ x, x ∉ D ∧ Abundant (F \ L) x ∧ 0 < F.card - 2 * freq F x ∧ F.card - 2 * freq F x ≤ L.card - 2 * freq L x := by
    have hLF : L ⊆ F := by
      intro A hA
      exact ((hlost A).mp hA).1
    have hret : ∀ A, A ∈ F \ L ↔ ∃ R ⊆ S \ C, R.biUnion id = A := by
      intro A
      constructor
      · intro hA
        obtain ⟨hAF, hAL⟩ := Finset.mem_sdiff.mp hA
        by_contra h
        exact hAL ((hlost A).mpr ⟨hAF, h⟩)
      · rintro ⟨R, hR, hRA⟩
        have hRS : R ⊆ S := by
          intro G hG
          exact (Finset.mem_sdiff.mp (hR hG)).1
        refine Finset.mem_sdiff.mpr ⟨(hgen A).mpr ⟨R, hRS, hRA⟩, ?_⟩
        intro hAL
        exact ((hlost A).mp hAL).2 ⟨R, hR, hRA⟩
    have huc : UC (F \ L) := by
      intro A hA B hB
      obtain ⟨R, hR, hRA⟩ := (hret A).mp hA
      obtain ⟨Q, hQ, hQB⟩ := (hret B).mp hB
      apply (hret (A ∪ B)).mpr
      refine ⟨R ∪ Q, Finset.union_subset hR hQ, ?_⟩
      rw [← hRA, ← hQB]
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨G, hG, hy⟩
        rcases hG with hGR | hGQ
        · exact Or.inl ⟨G, hGR, hy⟩
        · exact Or.inr ⟨G, hGQ, hy⟩
      · rintro (⟨G, hGR, hy⟩ | ⟨G, hGQ, hy⟩)
        · exact ⟨G, Or.inl hGR, hy⟩
        · exact ⟨G, Or.inr hGQ, hy⟩
    have hTret : T ∈ F \ L := by
      apply (hret T).mpr
      refine ⟨{T}, ?_, ?_⟩
      · intro G hG
        have heq := Finset.mem_singleton.mp hG
        rw [heq]
        exact hkeep
      · ext y
        simp [Finset.mem_biUnion]
    have hsub : F \ L ⊆ F := by
      intro A hA
      exact (Finset.mem_sdiff.mp hA).1
    have hlt : (F \ L).card < F.card := by
      apply Finset.card_lt_card
      apply (Finset.ssubset_iff_of_subset hsub).mpr
      obtain ⟨A, hA⟩ := hne
      refine ⟨A, hLF hA, ?_⟩
      intro h
      exact (Finset.mem_sdiff.mp h).2 hA
    have hwin := hmin (F \ L) huc hTret hlt
    have hrep : ∀ A ∈ F, ∃ R ⊆ S, R.biUnion id = A := by
      intro A hA
      exact (hgen A).mp hA
    obtain ⟨x, hxD, hx, hlow⟩ :=
      winner_after_generator_deletion_avoids_common_label F S C L D hrep hlost hlabel hnowin hwin
    have hnot : ¬ Abundant F x := by
      intro h
      exact hnowin ⟨x, h⟩
    have hbalance := (abundant_after_deletion_iff_frequency_loss F L hLF x).mp hx
    unfold Abundant at hnot
    refine ⟨x, hxD, hx, ?_, ?_⟩ <;> omega

theorem lost_union_product_of_disjoint_generator_block (F S C L : Finset (Finset α)) (U : Finset α) (hC : C ⊆ S) (hU : U = C.biUnion id) (hsep : ∀ G ∈ S \ C, Disjoint G U) (hgen : ∀ A, A ∈ F ↔ ∃ R ⊆ S, R.biUnion id = A) (hlost : ∀ A, A ∈ L ↔ A ∈ F ∧ ¬ ∃ R ⊆ S \ C, R.biUnion id = A) : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) (↑((F \ L) ×ˢ (F.filter fun A => A ⊆ U ∧ A.Nonempty)) : Set (Finset α × Finset α)) (↑L : Set (Finset α)) := by
    have hjoin : ∀ R Q : Finset (Finset α), (R ∪ Q).biUnion id = R.biUnion id ∪ Q.biUnion id := by
      intro R Q
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_union]
      constructor
      · rintro ⟨G, hG, hx⟩
        rcases hG with hGR | hGQ
        · exact Or.inl ⟨G, hGR, hx⟩
        · exact Or.inr ⟨G, hGQ, hx⟩
      · rintro (⟨G, hGR, hx⟩ | ⟨G, hGQ, hx⟩)
        · exact ⟨G, Or.inl hGR, hx⟩
        · exact ⟨G, Or.inr hGQ, hx⟩
    have hdis : ∀ A ∈ F \ L, ∀ x ∈ A, x ∉ U := by
      intro A hA x hx hxU
      obtain ⟨hAF, hAL⟩ := Finset.mem_sdiff.mp hA
      apply hAL
      apply (hlost A).mpr
      refine ⟨hAF, ?_⟩
      rintro ⟨R, hR, hRA⟩
      rw [← hRA] at hx
      obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_left.mp (hsep G (hR hG)) hxG hxU
    have hparts : ∀ p : Finset α × Finset α,
        p ∈ (F \ L) ×ˢ (F.filter fun A => A ⊆ U ∧ A.Nonempty) →
        (p.1 ∪ p.2) \ U = p.1 ∧ (p.1 ∪ p.2) ∩ U = p.2 := by
      intro p hp
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
      have hBU := (Finset.mem_filter.mp hB).2.1
      constructor
      · ext x
        constructor
        · intro hx
          obtain ⟨hxAB, hxU⟩ := Finset.mem_sdiff.mp hx
          rcases Finset.mem_union.mp hxAB with hxA | hxB
          · exact hxA
          · exact (hxU (hBU hxB)).elim
        · intro hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hx), hdis p.1 hA x hx⟩
      · ext x
        constructor
        · intro hx
          obtain ⟨hxAB, hxU⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_union.mp hxAB with hxA | hxB
          · exact (hdis p.1 hA x hxA hxU).elim
          · exact hxB
        · intro hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hx), hBU hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      change p ∈ (F \ L) ×ˢ (F.filter fun A => A ⊆ U ∧ A.Nonempty) at hp
      change p.1 ∪ p.2 ∈ L
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hp
      obtain ⟨hBF, hBU, hBne⟩ := Finset.mem_filter.mp hB
      obtain ⟨R, hR, hRA⟩ := (hgen p.1).mp (Finset.mem_sdiff.mp hA).1
      obtain ⟨Q, hQ, hQB⟩ := (hgen p.2).mp hBF
      have hAB : p.1 ∪ p.2 ∈ F := by
        apply (hgen (p.1 ∪ p.2)).mpr
        refine ⟨R ∪ Q, Finset.union_subset hR hQ, ?_⟩
        rw [hjoin, hRA, hQB]
      by_contra hnot
      obtain ⟨x, hx⟩ := hBne
      exact hdis (p.1 ∪ p.2) (Finset.mem_sdiff.mpr ⟨hAB, hnot⟩) x
        (Finset.mem_union.mpr (Or.inr hx)) (hBU hx)
    · intro p hp q hq heq
      change p.1 ∪ p.2 = q.1 ∪ q.2 at heq
      obtain ⟨hp₁, hp₂⟩ := hparts p hp
      obtain ⟨hq₁, hq₂⟩ := hparts q hq
      rw [heq] at hp₁ hp₂
      exact Prod.ext (hp₁.symm.trans hq₁) (hp₂.symm.trans hq₂)
    · intro A hA
      change A ∈ L at hA
      obtain ⟨hAF, havoid⟩ := (hlost A).mp hA
      obtain ⟨R, hR, hRA⟩ := (hgen A).mp hAF
      let P := R \ C
      let Q := R ∩ C
      have hP : P ⊆ S \ C := by
        intro G hG
        obtain ⟨hGR, hGC⟩ := Finset.mem_sdiff.mp hG
        exact Finset.mem_sdiff.mpr ⟨hR hGR, hGC⟩
      have hPS : P ⊆ S := by
        intro G hG
        exact (Finset.mem_sdiff.mp (hP hG)).1
      have hQC : Q ⊆ C := by
        intro G hG
        exact (Finset.mem_inter.mp hG).2
      have hQS : Q ⊆ S := by
        intro G hG
        exact hC (hQC hG)
      have hPQ : P ∪ Q = R := by
        ext G
        constructor
        · intro hG
          rcases Finset.mem_union.mp hG with hGP | hGQ
          · exact (Finset.mem_sdiff.mp hGP).1
          · exact (Finset.mem_inter.mp hGQ).1
        · intro hG
          by_cases hGC : G ∈ C
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hG, hGC⟩))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hG, hGC⟩))
      have hE : P.biUnion id ∪ Q.biUnion id = A := by
        rw [← hjoin P Q, hPQ, hRA]
      have hret : P.biUnion id ∈ F \ L := by
        refine Finset.mem_sdiff.mpr ⟨(hgen _).mpr ⟨P, hPS, rfl⟩, ?_⟩
        intro hL
        exact ((hlost _).mp hL).2 ⟨P, hP, rfl⟩
      have hlocal : Q.biUnion id ⊆ U := by
        intro x hx
        obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx
        rw [hU]
        exact Finset.mem_biUnion.mpr ⟨G, hQC hG, hxG⟩
      have hne : (Q.biUnion id).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.union_empty] at hE
        exact havoid ⟨P, hP, hE⟩
      refine ⟨(P.biUnion id, Q.biUnion id), ?_, hE⟩
      change (P.biUnion id, Q.biUnion id) ∈ (F \ L) ×ˢ (F.filter fun A => A ⊆ U ∧ A.Nonempty)
      exact Finset.mem_product.mpr ⟨hret, Finset.mem_filter.mpr ⟨(hgen _).mpr ⟨Q, hQS, rfl⟩, hlocal, hne⟩⟩

theorem lost_union_frequency_scaling_of_disjoint_block (F S C L : Finset (Finset α)) (U : Finset α) (hC : C ⊆ S) (hU : U = C.biUnion id) (hsep : ∀ G ∈ S \ C, Disjoint G U) (hgen : ∀ A, A ∈ F ↔ ∃ R ⊆ S, R.biUnion id = A) (hlost : ∀ A, A ∈ L ↔ A ∈ F ∧ ¬ ∃ R ⊆ S \ C, R.biUnion id = A) : L.card = (F \ L).card * (F.filter fun A => A ⊆ U ∧ A.Nonempty).card ∧ ∀ x ∉ U, freq L x = freq (F \ L) x * (F.filter fun A => A ⊆ U ∧ A.Nonempty).card := by
    let B := F.filter fun A => A ⊆ U ∧ A.Nonempty
    have hbij := lost_union_product_of_disjoint_generator_block F S C L U hC hU hsep hgen hlost
    constructor
    · rw [← Finset.card_product]
      symm
      refine Finset.card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
      · intro p hp
        exact hbij.1 hp
      · intro p hp q hq heq
        exact hbij.injOn hp hq heq
      · intro A hA
        obtain ⟨p, hp, heq⟩ := hbij.surjOn hA
        exact ⟨p, hp, heq⟩
    · intro x hx
      have hsub : ∀ p ∈ ((F \ L).filter fun A => x ∈ A) ×ˢ B,
          p ∈ (F \ L) ×ˢ B := by
        intro p hp
        obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
        exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp₁).1, hp₂⟩
      unfold freq
      rw [← Finset.card_product]
      symm
      refine Finset.card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
      · intro p hp
        have hx₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        exact Finset.mem_filter.mpr ⟨hbij.1 (hsub p hp), Finset.mem_union.mpr (Or.inl hx₁)⟩
      · intro p hp q hq heq
        exact hbij.injOn (hsub p hp) (hsub q hq) heq
      · intro A hA
        obtain ⟨hAL, hxA⟩ := Finset.mem_filter.mp hA
        obtain ⟨p, hp, heq⟩ := hbij.surjOn hAL
        change p ∈ (F \ L) ×ˢ B at hp
        change p.1 ∪ p.2 = A at heq
        obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
        have hBU : p.2 ⊆ U := (Finset.mem_filter.mp hp₂).2.1
        rw [← heq] at hxA
        have hx₁ : x ∈ p.1 := by
          rcases Finset.mem_union.mp hxA with h | h
          · exact h
          · exact (hx (hBU h)).elim
        exact ⟨p, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp₁, hx₁⟩, hp₂⟩, heq⟩

theorem lost_union_product_of_constant_trace_block (F S C L : Finset (Finset α)) (T D U : Finset α) (hC : C ⊆ S) (hU : U = C.biUnion id \ T) (htrace : ∀ G ∈ C, G ∩ T = D) (hprivate : ∀ G ∈ C, (G ∩ U).Nonempty) (hsep : ∀ G ∈ S \ C, Disjoint G U) (hgen : ∀ A, A ∈ F ↔ ∃ R ⊆ S, R.biUnion id = A) (hlost : ∀ A, A ∈ L ↔ A ∈ F ∧ ¬ ∃ R ⊆ S \ C, R.biUnion id = A) : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) (↑(((F \ L).image (fun A => A ∪ D)) ×ˢ ((F.image (fun A => A ∩ U)).erase ∅)) : Set (Finset α × Finset α)) (↑L : Set (Finset α)) := by
    let P := (F \ L).image (fun A => A ∪ D)
    let Q := (F.image (fun A => A ∩ U)).erase ∅
    have hret (A : Finset α) : A ∈ F \ L ↔ ∃ R ⊆ S \ C, R.biUnion id = A := by
      constructor
      · intro hA
        obtain ⟨hf, hn⟩ := Finset.mem_sdiff.mp hA
        by_contra h
        exact hn ((hlost A).mpr ⟨hf, h⟩)
      · rintro ⟨R, hR, he⟩
        have hr : R ⊆ S := fun G hG => (Finset.mem_sdiff.mp (hR hG)).1
        exact Finset.mem_sdiff.mpr ⟨(hgen A).mpr ⟨R, hr, he⟩, fun h => ((hlost A).mp h).2 ⟨R, hR, he⟩⟩
    have hav (A : Finset α) (hA : A ∈ F \ L) : Disjoint A U := by
      obtain ⟨R, hR, he⟩ := (hret A).mp hA
      rw [← he]
      apply Finset.disjoint_left.mpr
      intro x hx
      obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_left.mp (hsep G (hR hG)) hxG
    have hl (A : Finset α) (hA : A ∈ F) (hne : A ∩ U ≠ ∅) : A ∈ L := by
      by_contra hn
      have hd := hav A (Finset.mem_sdiff.mpr ⟨hA, hn⟩)
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨hxA, hxU⟩ := Finset.mem_inter.mp hx
      exact Finset.disjoint_left.mp hd hxA hxU
    have hsplit (A : Finset α) (hA : A ∈ L) :
        A \ U ∈ P ∧ D ∪ (A ∩ U) ∈ F ∧ A ∩ U ≠ ∅ := by
      obtain ⟨hf, hn⟩ := (hlost A).mp hA
      obtain ⟨R, hR, he⟩ := (hgen A).mp hf
      have hmem (x : α) : x ∈ A ↔ ∃ G ∈ R, x ∈ G := by
        rw [← he]
        exact Finset.mem_biUnion
      have hmeet : (R ∩ C).Nonempty := by
        by_contra h
        apply hn
        refine ⟨R, ?_, he⟩
        intro G hG
        exact Finset.mem_sdiff.mpr ⟨hR hG, fun hGC => h ⟨G, Finset.mem_inter.mpr ⟨hG, hGC⟩⟩⟩
      obtain ⟨K, hK⟩ := hmeet
      obtain ⟨hKR, hKC⟩ := Finset.mem_inter.mp hK
      have hD : D ⊆ A \ U := by
        intro x hx
        rw [← htrace K hKC] at hx
        obtain ⟨hxK, hxT⟩ := Finset.mem_inter.mp hx
        refine Finset.mem_sdiff.mpr ⟨(hmem x).mpr ⟨K, hKR, hxK⟩, ?_⟩
        rw [hU]
        exact fun h => (Finset.mem_sdiff.mp h).2 hxT
      have hbase : (R \ C).biUnion id ∈ F \ L := by
        apply (hret _).mpr
        refine ⟨R \ C, ?_, rfl⟩
        intro G hG
        obtain ⟨hGR, hGC⟩ := Finset.mem_sdiff.mp hG
        exact Finset.mem_sdiff.mpr ⟨hR hGR, hGC⟩
      have hclass (G : Finset α) (hG : G ∈ C) (x : α) (hxG : x ∈ G) (hx : x ∉ U) : x ∈ D := by
        rw [← htrace G hG]
        refine Finset.mem_inter.mpr ⟨hxG, ?_⟩
        by_contra hxt
        apply hx
        rw [hU]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨G, hG, hxG⟩, hxt⟩
      refine ⟨?_, ?_, ?_⟩
      · apply Finset.mem_image.mpr
        refine ⟨(R \ C).biUnion id, hbase, ?_⟩
        apply Finset.ext
        intro x
        constructor
        · intro hx
          rcases Finset.mem_union.mp hx with hx | hx
          · obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx
            have hGR := (Finset.mem_sdiff.mp hG).1
            exact Finset.mem_sdiff.mpr ⟨(hmem x).mpr ⟨G, hGR, hxG⟩, Finset.disjoint_left.mp (hav _ hbase) hx⟩
          · exact hD hx
        · intro hx
          obtain ⟨hxA, hxU⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨G, hG, hxG⟩ := (hmem x).mp hxA
          by_cases hGC : G ∈ C
          · exact Finset.mem_union.mpr (Or.inr (hclass G hGC x hxG hxU))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨G, Finset.mem_sdiff.mpr ⟨hG, hGC⟩, hxG⟩))
      · apply (hgen _).mpr
        refine ⟨R ∩ C, fun G hG => hC (Finset.mem_inter.mp hG).2, ?_⟩
        apply Finset.ext
        intro x
        constructor
        · intro hx
          obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨hGR, hGC⟩ := Finset.mem_inter.mp hG
          by_cases hxU : x ∈ U
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨(hmem x).mpr ⟨G, hGR, hxG⟩, hxU⟩))
          · exact Finset.mem_union.mpr (Or.inl (hclass G hGC x hxG hxU))
        · intro hx
          rcases Finset.mem_union.mp hx with hx | hx
          · rw [← htrace K hKC] at hx
            exact Finset.mem_biUnion.mpr ⟨K, hK, (Finset.mem_inter.mp hx).1⟩
          · obtain ⟨hxA, hxU⟩ := Finset.mem_inter.mp hx
            obtain ⟨G, hG, hxG⟩ := (hmem x).mp hxA
            have hGC : G ∈ C := by
              by_contra hnC
              have hd := hsep G (Finset.mem_sdiff.mpr ⟨hR hG, hnC⟩)
              exact Finset.disjoint_left.mp hd hxG hxU
            exact Finset.mem_biUnion.mpr ⟨G, Finset.mem_inter.mpr ⟨hG, hGC⟩, hxG⟩
      · obtain ⟨x, hx⟩ := hprivate K hKC
        obtain ⟨hxK, hxU⟩ := Finset.mem_inter.mp hx
        exact Finset.nonempty_iff_ne_empty.mp ⟨x, Finset.mem_inter.mpr ⟨(hmem x).mpr ⟨K, hKR, hxK⟩, hxU⟩⟩
    have hpairs (p : Finset α × Finset α) (hp : p ∈ P ×ˢ Q) :
        p.1 ∪ p.2 ∈ L ∧ (p.1 ∪ p.2) \ U = p.1 ∧ (p.1 ∪ p.2) ∩ U = p.2 := by
      rcases p with ⟨X, Y⟩
      change X ∪ Y ∈ L ∧ (X ∪ Y) \ U = X ∧ (X ∪ Y) ∩ U = Y
      obtain ⟨hX, hY⟩ := Finset.mem_product.mp hp
      change X ∈ P at hX
      change Y ∈ Q at hY
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨hne, hY⟩ := Finset.mem_erase.mp hY
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hY
      obtain ⟨hs, hf, _⟩ := hsplit B (hl B hB hne)
      obtain ⟨Z, hZ, hze⟩ := Finset.mem_image.mp hs
      have hd : Disjoint (A ∪ D) U := by
        apply Finset.disjoint_left.mpr
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.disjoint_left.mp (hav A hA) hx
        · have hxB : x ∈ B \ U := by
            rw [← hze]
            exact Finset.mem_union.mpr (Or.inr hx)
          exact (Finset.mem_sdiff.mp hxB).2
      have hi : ((A ∪ D) ∪ (B ∩ U)) ∩ U = B ∩ U := by
        apply Finset.ext
        intro x
        rw [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hu⟩
          · exact (Finset.disjoint_left.mp hd h hu).elim
          · exact h
        · intro h
          exact ⟨Or.inr h, (Finset.mem_inter.mp h).2⟩
      refine ⟨?_, ?_, hi⟩
      · apply hl
        · rw [Finset.union_assoc]
          obtain ⟨R, hR, hr⟩ := (hgen A).mp (Finset.mem_sdiff.mp hA).1
          obtain ⟨W, hW, hw⟩ := (hgen _).mp hf
          apply (hgen _).mpr
          refine ⟨R ∪ W, Finset.union_subset hR hW, ?_⟩
          rw [← hr, ← hw]
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_union, or_and_right, exists_or]
        · rw [hi]
          exact hne
      · apply Finset.ext
        intro x
        rw [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hu⟩
          · exact h
          · exact (hu (Finset.mem_inter.mp h).2).elim
        · intro h
          exact ⟨Or.inl h, Finset.disjoint_left.mp hd h⟩
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact (hpairs p hp).1
    · intro p hp q hq he
      change p.1 ∪ p.2 = q.1 ∪ q.2 at he
      obtain ⟨_, hp₁, hp₂⟩ := hpairs p hp
      obtain ⟨_, hq₁, hq₂⟩ := hpairs q hq
      rw [he] at hp₁ hp₂
      exact Prod.ext (hp₁.symm.trans hq₁) (hp₂.symm.trans hq₂)
    · intro A hA
      obtain ⟨hP, _, hn⟩ := hsplit A hA
      have hQ : A ∩ U ∈ Q := by
        apply Finset.mem_erase.mpr
        exact ⟨hn, Finset.mem_image.mpr ⟨A, ((hlost A).mp hA).1, rfl⟩⟩
      refine ⟨(A \ U, A ∩ U), Finset.mem_product.mpr ⟨hP, hQ⟩, ?_⟩
      change (A \ U) ∪ (A ∩ U) = A
      ext x
      by_cases hx : x ∈ U <;> simp [hx]

theorem outside_abundance_iff_of_private_union_product (P Q L : Finset (Finset α)) (U : Finset α) (hQ : Q.Nonempty) (hsupp : ∀ B ∈ Q, B ⊆ U) (hbij : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) (↑(P ×ˢ Q) : Set (Finset α × Finset α)) (↑L : Set (Finset α))) (x : α) (hx : x ∉ U) : Abundant L x ↔ Abundant P x := by
    obtain ⟨hmap, hinj, hsurj⟩ := hbij
    have hc : (P ×ˢ Q).card = L.card := by
      refine Finset.card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
      · intro p hp
        exact hmap hp
      · intro p hp q hq he
        exact hinj hp hq he
      · intro A hA
        obtain ⟨p, hp, he⟩ := hsurj hA
        exact ⟨p, hp, he⟩
    have hsub (p : Finset α × Finset α)
        (hp : p ∈ (P.filter fun A => x ∈ A) ×ˢ Q) : p ∈ P ×ˢ Q := by
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp₁).1, hp₂⟩
    have hf : ((P.filter fun A => x ∈ A) ×ˢ Q).card =
        (L.filter fun A => x ∈ A).card := by
      refine Finset.card_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_
      · intro p hp
        have hx₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        exact Finset.mem_filter.mpr ⟨hmap (hsub p hp), Finset.mem_union.mpr (Or.inl hx₁)⟩
      · intro p hp q hq he
        exact hinj (hsub p hp) (hsub q hq) he
      · intro A hA
        obtain ⟨hAL, hxA⟩ := Finset.mem_filter.mp hA
        obtain ⟨p, hp, he⟩ := hsurj hAL
        change p ∈ P ×ˢ Q at hp
        change p.1 ∪ p.2 = A at he
        obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
        rw [← he] at hxA
        have hx₁ : x ∈ p.1 := by
          rcases Finset.mem_union.mp hxA with h | h
          · exact h
          · exact False.elim (hx (hsupp p.2 hp₂ h))
        exact ⟨p, Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp₁, hx₁⟩, hp₂⟩, he⟩
    rw [Finset.card_product] at hc hf
    unfold Abundant freq
    rw [← hc, ← hf, ← Nat.mul_assoc]
    constructor
    · intro h
      exact Nat.le_of_mul_le_mul_right h (Finset.card_pos.mpr hQ)
    · intro h
      exact Nat.mul_le_mul_right Q.card h

theorem retained_winner_fails_constant_trace_saturation (F S C L : Finset (Finset α)) (T D U : Finset α) (hC : C ⊆ S) (hU : U = C.biUnion id \ T) (htrace : ∀ G ∈ C, G ∩ T = D) (hprivate : ∀ G ∈ C, (G ∩ U).Nonempty) (hsep : ∀ G ∈ S \ C, Disjoint G U) (hgen : ∀ A, A ∈ F ↔ ∃ R ⊆ S, R.biUnion id = A) (hlost : ∀ A, A ∈ L ↔ A ∈ F ∧ ¬ ∃ R ⊆ S \ C, R.biUnion id = A) (hnowin : ¬ Winner F) (x : α) (hx : x ∉ U) (hwin : Abundant (F \ L) x) : ¬ Abundant ((F \ L).image (fun A => A ∪ D)) x := by
    intro hsat
    have hL : L ⊆ F := by
      intro A hA
      exact ((hlost A).mp hA).1
    have hineq := (abundant_after_deletion_iff_frequency_loss F L hL x).mp hwin
    have hfail : ¬ Abundant F x := by
      intro h
      exact hnowin ⟨x, h⟩
    unfold Abundant at hfail
    have hdef : 2 * freq L x < L.card := by
      omega
    have hpos : 0 < L.card := by
      omega
    obtain ⟨A, hA⟩ := Finset.card_pos.mp hpos
    have hbij := lost_union_product_of_constant_trace_block F S C L T D U hC hU htrace hprivate hsep hgen hlost
    obtain ⟨p, hp, _⟩ := hbij.surjOn hA
    change p ∈ ((F \ L).image (fun A => A ∪ D)) ×ˢ ((F.image (fun A => A ∩ U)).erase ∅) at hp
    have hQ : ((F.image (fun A => A ∩ U)).erase ∅).Nonempty := by
      exact ⟨p.2, (Finset.mem_product.mp hp).2⟩
    have hsupp : ∀ B ∈ (F.image (fun A => A ∩ U)).erase ∅, B ⊆ U := by
      intro B hB
      obtain ⟨G, _, he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hB).2
      change G ∩ U = B at he
      rw [← he]
      exact Finset.inter_subset_right
    have hab : Abundant L x := by
      exact (outside_abundance_iff_of_private_union_product _ _ L U hQ hsupp hbij x hx).mpr hsat
    unfold Abundant at hab
    omega

theorem strict_collision_of_abundance_loss_under_saturation (H : Finset (Finset α)) (D : Finset α) (x : α) (hc : UC H) (hx : x ∉ D) (hwin : Abundant H x) (hloss : ¬ Abundant (H.image (fun A => A ∪ D)) x) : ∃ A ∈ H, ∃ B ∈ H, x ∈ A ∧ A ⊂ B ∧ B \ A ⊆ D := by
    by_contra hno
    have hsub : ∀ A ∈ H, ∀ B ∈ H, x ∈ A → A ∪ D = B ∪ D → B ⊆ A := by
      intro A hA B hB hxA he
      have heq : A = A ∪ B := by
        by_contra hne
        refine hno ⟨A, hA, A ∪ B, hc A hA B hB, hxA, ?_, ?_⟩
        · apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨?_, hne⟩
          intro y hy
          exact Finset.mem_union.mpr (Or.inl hy)
        · intro y hy
          obtain ⟨hyu, hyn⟩ := Finset.mem_sdiff.mp hy
          have hyB : y ∈ B := (Finset.mem_union.mp hyu).resolve_left hyn
          have hyd : y ∈ B ∪ D := Finset.mem_union.mpr (Or.inl hyB)
          rw [← he] at hyd
          exact (Finset.mem_union.mp hyd).resolve_left hyn
      intro y hy
      have hym : y ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hy)
      rw [← heq] at hym
      exact hym
    have hinj : Set.InjOn (fun A : Finset α => A ∪ D) (↑(H.filter (fun A => x ∈ A)) : Set (Finset α)) := by
      intro A hA B hB he
      change A ∪ D = B ∪ D at he
      obtain ⟨hAH, hxA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hBH, hxB⟩ := Finset.mem_filter.mp hB
      ext y
      exact ⟨fun hy => hsub B hBH A hAH hxB he.symm hy, fun hy => hsub A hAH B hBH hxA he hy⟩
    have hpre : H.filter (fun A => x ∈ A ∪ D) = H.filter (fun A => x ∈ A) := by
      ext A
      simp [hx]
    have hfreq : freq (H.image (fun A => A ∪ D)) x = freq H x := by
      unfold freq
      rw [Finset.filter_image, hpre, Finset.card_image_of_injOn hinj]
    apply hloss
    unfold Abundant at hwin ⊢
    rw [hfreq]
    exact le_trans Finset.card_image_le hwin

theorem retained_winner_forces_trace_extension_generator (F S C L : Finset (Finset α)) (T D U : Finset α) (hC : C ⊆ S) (hU : U = C.biUnion id \ T) (htrace : ∀ G ∈ C, G ∩ T = D) (hprivate : ∀ G ∈ C, (G ∩ U).Nonempty) (hsep : ∀ G ∈ S \ C, Disjoint G U) (hgen : ∀ A, A ∈ F ↔ ∃ R ⊆ S, R.biUnion id = A) (hlost : ∀ A, A ∈ L ↔ A ∈ F ∧ ¬ ∃ R ⊆ S \ C, R.biUnion id = A) (hnowin : ¬ Winner F) (x : α) (hxU : x ∉ U) (hxD : x ∉ D) (hwin : Abundant (F \ L) x) : ∃ A ∈ F \ L, ∃ G ∈ S \ C, x ∈ A ∧ (G \ A).Nonempty ∧ G \ A ⊆ D ∧ A ∪ G ∈ F \ L := by
    have hret : ∀ A, A ∈ F \ L ↔ ∃ R ⊆ S \ C, R.biUnion id = A := by
      intro A
      constructor
      · intro hA
        obtain ⟨hAF, hAL⟩ := Finset.mem_sdiff.mp hA
        by_contra hn
        exact hAL ((hlost A).mpr ⟨hAF, hn⟩)
      · rintro ⟨R, hR, hRA⟩
        have hRS : R ⊆ S := by
          intro G hG
          exact (Finset.mem_sdiff.mp (hR hG)).1
        refine Finset.mem_sdiff.mpr ⟨(hgen A).mpr ⟨R, hRS, hRA⟩, ?_⟩
        intro hAL
        exact ((hlost A).mp hAL).2 ⟨R, hR, hRA⟩
    have hc : UC (F \ L) := by
      intro A hA B hB
      obtain ⟨R, hR, hRA⟩ := (hret A).mp hA
      obtain ⟨Q, hQ, hQB⟩ := (hret B).mp hB
      apply (hret (A ∪ B)).mpr
      refine ⟨R ∪ Q, ?_, ?_⟩
      · intro G hG
        rcases Finset.mem_union.mp hG with hGR | hGQ
        · exact hR hGR
        · exact hQ hGQ
      · rw [← hRA, ← hQB]
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_union]
        constructor
        · rintro ⟨G, hG, hzG⟩
          rcases hG with hGR | hGQ
          · exact Or.inl ⟨G, hGR, hzG⟩
          · exact Or.inr ⟨G, hGQ, hzG⟩
        · rintro (⟨G, hGR, hzG⟩ | ⟨G, hGQ, hzG⟩)
          · exact ⟨G, Or.inl hGR, hzG⟩
          · exact ⟨G, Or.inr hGQ, hzG⟩
    have hloss := retained_winner_fails_constant_trace_saturation F S C L T D U hC hU htrace hprivate hsep hgen hlost hnowin x hxU hwin
    obtain ⟨A, hA, B, hB, hxA, hAB, hBD⟩ := strict_collision_of_abundance_loss_under_saturation (F \ L) D x hc hxD hwin hloss
    have hsub : A ⊆ B := (Finset.ssubset_iff_subset_ne.mp hAB).1
    obtain ⟨y, hyB, hyA⟩ := (Finset.ssubset_iff_of_subset hsub).mp hAB
    obtain ⟨R, hR, hRB⟩ := (hret B).mp hB
    rw [← hRB] at hyB
    obtain ⟨G, hGR, hyG⟩ := Finset.mem_biUnion.mp hyB
    have hG : G ∈ S \ C := hR hGR
    have hGB : G ⊆ B := by
      intro z hz
      rw [← hRB]
      exact Finset.mem_biUnion.mpr ⟨G, hGR, hz⟩
    have hGret : G ∈ F \ L := by
      apply (hret G).mpr
      refine ⟨{G}, ?_, ?_⟩
      · intro H hH
        have he : H = G := Finset.mem_singleton.mp hH
        rw [he]
        exact hG
      · ext z
        simp
    refine ⟨A, hA, G, hG, hxA, ⟨y, Finset.mem_sdiff.mpr ⟨hyG, hyA⟩⟩, ?_, hc A hA G hGret⟩
    intro z hz
    obtain ⟨hzG, hzA⟩ := Finset.mem_sdiff.mp hz
    exact hBD (Finset.mem_sdiff.mpr ⟨hGB hzG, hzA⟩)

theorem minimal_triple_counterexample_forces_trace_extension_generator (F S C L : Finset (Finset α)) (T D U : Finset α) (hT : T.card = 3) (hkeep : T ∈ S \ C) (hC : C ⊆ S) (hU : U = C.biUnion id \ T) (htrace : ∀ G ∈ C, G ∩ T = D) (hprivate : ∀ G ∈ C, (G ∩ U).Nonempty) (hsep : ∀ G ∈ S \ C, Disjoint G U) (hgen : ∀ A, A ∈ F ↔ ∃ R ⊆ S, R.biUnion id = A) (hlost : ∀ A, A ∈ L ↔ A ∈ F ∧ ¬ ∃ R ⊆ S \ C, R.biUnion id = A) (hne : L.Nonempty) (hnowin : ¬ Winner F) (hmin : ∀ H : Finset (Finset α), UC H → T ∈ H → H.card < F.card → Winner H) : ∃ x, x ∉ U ∧ x ∉ D ∧ Abundant (F \ L) x ∧ 0 < F.card - 2 * freq F x ∧ F.card - 2 * freq F x ≤ L.card - 2 * freq L x ∧ ∃ A ∈ F \ L, ∃ G ∈ S \ C, x ∈ A ∧ (G \ A).Nonempty ∧ G \ A ⊆ D ∧ A ∪ G ∈ F \ L := by
    have hlabel : ∀ G ∈ C, D ⊆ G := by
      intro G hG y hy
      rw [← htrace G hG] at hy
      exact (Finset.mem_inter.mp hy).1
    obtain ⟨x, hxD, hwin, hpos, hdef⟩ := minimal_triple_counterexample_deletion_deficit F S C L T D hT hkeep hgen hlost hne hlabel hnowin hmin
    have hempty : (∅ : Finset α) ∈ F \ L := by
      have hF : (∅ : Finset α) ∈ F := by
        apply (hgen ∅).mpr
        exact ⟨∅, Finset.empty_subset _, by simp⟩
      refine Finset.mem_sdiff.mpr ⟨hF, ?_⟩
      intro hL
      exact ((hlost ∅).mp hL).2 ⟨∅, Finset.empty_subset _, by simp⟩
    have hcard : 0 < (F \ L).card := Finset.card_pos.mpr ⟨∅, hempty⟩
    have hfreq : 0 < freq (F \ L) x := by
      have hw := hwin
      unfold Abundant at hw
      omega
    have hxU : x ∉ U := by
      unfold freq at hfreq
      obtain ⟨A, hA⟩ := Finset.card_pos.mp hfreq
      obtain ⟨hret, hxA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hAF, hAL⟩ := Finset.mem_sdiff.mp hret
      have hrep : ∃ R ⊆ S \ C, R.biUnion id = A := by
        by_contra hn
        exact hAL ((hlost A).mpr ⟨hAF, hn⟩)
      obtain ⟨R, hR, hRA⟩ := hrep
      rw [← hRA] at hxA
      obtain ⟨G, hGR, hxG⟩ := Finset.mem_biUnion.mp hxA
      exact Finset.disjoint_left.mp (hsep G (hR hGR)) hxG
    refine ⟨x, hxU, hxD, hwin, hpos, hdef, ?_⟩
    exact retained_winner_forces_trace_extension_generator F S C L T D U hC hU htrace hprivate hsep hgen hlost hnowin x hxU hxD hwin

theorem lost_union_bijection_with_compatible_boundary_traces (F S C L : Finset (Finset α)) (T D U B : Finset α) (hC : C ⊆ S) (hsplit : U ∪ B = C.biUnion id \ T) (hdisj : Disjoint U B) (htrace : ∀ G ∈ C, G ∩ T = D) (hprivate : ∀ G ∈ C, (G ∩ U).Nonempty) (hsep : ∀ G ∈ S \ C, Disjoint G U) (hgen : ∀ A, A ∈ F ↔ ∃ R ⊆ S, R.biUnion id = A) (hlost : ∀ A, A ∈ L ↔ A ∈ F ∧ ¬ ∃ R ⊆ S \ C, R.biUnion id = A) : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) {p | p.1.Nonempty ∧ ∃ R ⊆ C, R.biUnion id ∩ U = p.1 ∧ ∃ A ∈ F \ L, p.2 = A ∪ D ∪ (R.biUnion id ∩ B)} (↑L : Set (Finset α)) := by
    have hret : ∀ A, A ∈ F \ L ↔ ∃ R ⊆ S \ C, R.biUnion id = A := by
      intro A
      constructor
      · intro hA
        obtain ⟨hAF, hAL⟩ := Finset.mem_sdiff.mp hA
        by_contra hn
        exact hAL ((hlost A).mpr ⟨hAF, hn⟩)
      · intro hrep
        obtain ⟨R, hR, hRA⟩ := hrep
        have hAF : A ∈ F := by
          apply (hgen A).mpr
          refine ⟨R, ?_, hRA⟩
          intro G hG
          exact (Finset.mem_sdiff.mp (hR hG)).1
        refine Finset.mem_sdiff.mpr ⟨hAF, ?_⟩
        intro hAL
        exact ((hlost A).mp hAL).2 ⟨R, hR, hRA⟩
    have havoid : ∀ A ∈ F \ L, ∀ x ∈ A, x ∉ U := by
      intro A hA x hx
      obtain ⟨R, hR, hRA⟩ := (hret A).mp hA
      rw [← hRA] at hx
      obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx
      exact Finset.disjoint_left.mp (hsep G (hR hG)) hxG
    have hjoin : ∀ P R : Finset (Finset α),
        (P ∪ R).biUnion id = P.biUnion id ∪ R.biUnion id := by
      intro P R
      apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx
        rcases Finset.mem_union.mp hG with hGP | hGR
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨G, hGP, hxG⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨G, hGR, hxG⟩))
      · intro hx
        rcases Finset.mem_union.mp hx with hxP | hxR
        · obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hxP
          exact Finset.mem_biUnion.mpr ⟨G, Finset.mem_union.mpr (Or.inl hG), hxG⟩
        · obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hxR
          exact Finset.mem_biUnion.mpr ⟨G, Finset.mem_union.mpr (Or.inr hG), hxG⟩
    have hform : ∀ R ⊆ C, (R.biUnion id ∩ U).Nonempty → ∀ A : Finset α,
        (R.biUnion id ∩ U) ∪ (A ∪ D ∪ (R.biUnion id ∩ B)) = A ∪ R.biUnion id := by
      intro R hR hne A
      obtain ⟨y, hy⟩ := hne
      obtain ⟨H, hH, hyH⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hy).1
      have hD : D ⊆ R.biUnion id := by
        intro x hx
        rw [← htrace H (hR hH)] at hx
        exact Finset.mem_biUnion.mpr ⟨H, hH, (Finset.mem_inter.mp hx).1⟩
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxU | hxrest
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hxU).1)
        · rcases Finset.mem_union.mp hxrest with hxAD | hxB
          · rcases Finset.mem_union.mp hxAD with hxA | hxD
            · exact Finset.mem_union.mpr (Or.inl hxA)
            · exact Finset.mem_union.mpr (Or.inr (hD hxD))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hxB).1)
      · intro hx
        rcases Finset.mem_union.mp hx with hxA | hxR
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hxA)))))
        · obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hxR
          by_cases hxT : x ∈ T
          · have hxD : x ∈ D := by
              rw [← htrace G (hR hG)]
              exact Finset.mem_inter.mpr ⟨hxG, hxT⟩
            exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hxD)))))
          · have hxUB : x ∈ U ∪ B := by
              rw [hsplit]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨G, hR hG, hxG⟩, hxT⟩
            rcases Finset.mem_union.mp hxUB with hxU | hxB
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxR, hxU⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxR, hxB⟩))))
    let W : Set (Finset α × Finset α) := {p | p.1.Nonempty ∧ ∃ R ⊆ C, R.biUnion id ∩ U = p.1 ∧ ∃ A ∈ F \ L, p.2 = A ∪ D ∪ (R.biUnion id ∩ B)}
    have hdecode : ∀ p ∈ W, ((p.1 ∪ p.2) ∩ U, (p.1 ∪ p.2) \ U) = p := by
      intro p hp
      obtain ⟨hne, R, hR, h1, A, hA, h2⟩ := hp
      have hfirst : p.1 ⊆ U := by
        intro x hx
        rw [← h1] at hx
        exact (Finset.mem_inter.mp hx).2
      have hsecond : ∀ x ∈ p.2, x ∉ U := by
        intro x hx hxU
        rw [h2] at hx
        rcases Finset.mem_union.mp hx with hxAD | hxB
        · rcases Finset.mem_union.mp hxAD with hxA | hxD
          · exact havoid A hA x hxA hxU
          · obtain ⟨y, hy⟩ := hne
            rw [← h1] at hy
            obtain ⟨G, hG, hyG⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp hy).1
            rw [← htrace G (hR hG)] at hxD
            have hxUB : x ∈ U ∪ B := Finset.mem_union.mpr (Or.inl hxU)
            rw [hsplit] at hxUB
            exact (Finset.mem_sdiff.mp hxUB).2 (Finset.mem_inter.mp hxD).2
        · exact Finset.disjoint_left.mp hdisj hxU (Finset.mem_inter.mp hxB).2
      apply Prod.ext
      · change (p.1 ∪ p.2) ∩ U = p.1
        apply Finset.ext
        intro x
        constructor
        · intro hx
          obtain ⟨hx12, hxU⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_union.mp hx12 with hx1 | hx2
          · exact hx1
          · exact False.elim (hsecond x hx2 hxU)
        · intro hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hx), hfirst hx⟩
      · change (p.1 ∪ p.2) \ U = p.2
        apply Finset.ext
        intro x
        constructor
        · intro hx
          obtain ⟨hx12, hxU⟩ := Finset.mem_sdiff.mp hx
          rcases Finset.mem_union.mp hx12 with hx1 | hx2
          · exact False.elim (hxU (hfirst hx1))
          · exact hx2
        · intro hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hx), hsecond x hx⟩
    change Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) W (↑L : Set (Finset α))
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      change p.1 ∪ p.2 ∈ L
      obtain ⟨hne, R, hR, h1, A, hA, h2⟩ := hp
      have hnR : (R.biUnion id ∩ U).Nonempty := by
        rw [h1]
        exact hne
      apply (hlost (p.1 ∪ p.2)).mpr
      constructor
      · obtain ⟨K, hK, hKA⟩ := (hret A).mp hA
        apply (hgen (p.1 ∪ p.2)).mpr
        refine ⟨K ∪ R, ?_, ?_⟩
        · intro G hG
          rcases Finset.mem_union.mp hG with hGK | hGR
          · exact (Finset.mem_sdiff.mp (hK hGK)).1
          · exact hC (hR hGR)
        · rw [hjoin, hKA, ← h1, h2]
          exact (hform R hR hnR A).symm
      · intro hrep
        have hr := (hret (p.1 ∪ p.2)).mpr hrep
        obtain ⟨x, hx⟩ := hne
        have hxU : x ∈ U := by
          rw [← h1] at hx
          exact (Finset.mem_inter.mp hx).2
        exact havoid (p.1 ∪ p.2) hr x (Finset.mem_union.mpr (Or.inl hx)) hxU
    · intro p hp q hq heq
      change p.1 ∪ p.2 = q.1 ∪ q.2 at heq
      have hd := hdecode p hp
      rw [heq] at hd
      exact hd.symm.trans (hdecode q hq)
    · intro Z hZ
      change Z ∈ L at hZ
      obtain ⟨hZF, hn⟩ := (hlost Z).mp hZ
      obtain ⟨M, hM, hMZ⟩ := (hgen Z).mp hZF
      let R := M ∩ C
      let A := (M \ C).biUnion id
      have hR : R ⊆ C := by
        intro G hG
        exact (Finset.mem_inter.mp hG).2
      have hA : A ∈ F \ L := by
        apply (hret A).mpr
        refine ⟨M \ C, ?_, rfl⟩
        intro G hG
        obtain ⟨hGM, hGC⟩ := Finset.mem_sdiff.mp hG
        exact Finset.mem_sdiff.mpr ⟨hM hGM, hGC⟩
      have hsome : ∃ G ∈ M, G ∈ C := by
        by_contra hnone
        apply hn
        refine ⟨M, ?_, hMZ⟩
        intro G hG
        refine Finset.mem_sdiff.mpr ⟨hM hG, ?_⟩
        intro hGC
        exact hnone ⟨G, hG, hGC⟩
      obtain ⟨G, hGM, hGC⟩ := hsome
      obtain ⟨x, hx⟩ := hprivate G hGC
      have hGR : G ∈ R := Finset.mem_inter.mpr ⟨hGM, hGC⟩
      have hne : (R.biUnion id ∩ U).Nonempty := by
        obtain ⟨hxG, hxU⟩ := Finset.mem_inter.mp hx
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨G, hGR, hxG⟩, hxU⟩⟩
      have hpartition : (M \ C) ∪ R = M := by
        apply Finset.ext
        intro H
        constructor
        · intro hH
          rcases Finset.mem_union.mp hH with hleft | hright
          · exact (Finset.mem_sdiff.mp hleft).1
          · exact (Finset.mem_inter.mp hright).1
        · intro hH
          by_cases hHC : H ∈ C
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hH, hHC⟩))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hH, hHC⟩))
      have heq : A ∪ R.biUnion id = Z := by
        change (M \ C).biUnion id ∪ R.biUnion id = Z
        rw [← hjoin, hpartition, hMZ]
      refine ⟨(R.biUnion id ∩ U, A ∪ D ∪ (R.biUnion id ∩ B)), ?_, ?_⟩
      · exact ⟨hne, R, hR, rfl, A, hA, rfl⟩
      · exact (hform R hR hne A).trans heq

theorem boundary_saturation_fibers_closed_under_union (H C : Finset (Finset α)) (D U B : Finset α) (P : Finset α → Finset (Finset α)) (hc : UC H) (hP : ∀ Q Y, Y ∈ P Q ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ B)) : ∀ Q₁ Q₂ : Finset α, ∀ Y₁ ∈ P Q₁, ∀ Y₂ ∈ P Q₂, Y₁ ∪ Y₂ ∈ P (Q₁ ∪ Q₂) := by
    intro Q₁ Q₂ Y₁ hY₁ Y₂ hY₂
    obtain ⟨R₁, hR₁, hQ₁, A₁, hA₁, he₁⟩ := (hP Q₁ Y₁).mp hY₁
    obtain ⟨R₂, hR₂, hQ₂, A₂, hA₂, he₂⟩ := (hP Q₂ Y₂).mp hY₂
    have hjoin : (R₁ ∪ R₂).biUnion id = R₁.biUnion id ∪ R₂.biUnion id := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx
        rcases Finset.mem_union.mp hG with hG₁ | hG₂
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨G, hG₁, hxG⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨G, hG₂, hxG⟩))
      · intro hx
        rcases Finset.mem_union.mp hx with hx₁ | hx₂
        · obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx₁
          exact Finset.mem_biUnion.mpr ⟨G, Finset.mem_union.mpr (Or.inl hG), hxG⟩
        · obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hx₂
          exact Finset.mem_biUnion.mpr ⟨G, Finset.mem_union.mpr (Or.inr hG), hxG⟩
    have hswap : ∀ X Y Z W : Finset α, (X ∪ Y) ∪ (Z ∪ W) = (X ∪ Z) ∪ (Y ∪ W) := by
      intro X Y Z W
      rw [Finset.union_assoc X Y, Finset.union_assoc X Z, Finset.union_left_comm Y Z W]
    apply (hP (Q₁ ∪ Q₂) (Y₁ ∪ Y₂)).mpr
    refine ⟨R₁ ∪ R₂, Finset.union_subset hR₁ hR₂, ?_, A₁ ∪ A₂, hc A₁ hA₁ A₂ hA₂, ?_⟩
    · rw [hjoin, Finset.union_inter_distrib_right, hQ₁, hQ₂]
    · rw [he₁, he₂, hjoin, Finset.union_inter_distrib_right]
      rw [hswap (A₁ ∪ D) (R₁.biUnion id ∩ B) (A₂ ∪ D) (R₂.biUnion id ∩ B)]
      rw [hswap A₁ D A₂ D, Finset.union_idempotent D]

theorem singleton_boundary_fiber_loss_forces_collision_or_overlap (H C : Finset (Finset α)) (D U Q : Finset α) (b x : α) (P : Finset (Finset α)) (hc : UC H) (hxD : x ∉ D) (hxb : x ≠ b) (hP : ∀ Y, Y ∈ P ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))) (hwin : Abundant H x) (hloss : ¬ Abundant P x) : (∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) ∨ (∃ A ∈ H, x ∈ A ∧ b ∈ A) := by
    let J : Finset α := D ∪ {b}
    let M : Finset α → Finset (Finset α) := fun E => H.image (fun A => A ∪ E)
    by_cases hpair : ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ J
    · exact Or.inl hpair
    right
    by_contra hno
    have hDJ : D ⊆ J := by
      intro y hy
      exact Finset.mem_union.mpr (Or.inl hy)
    have hJJ : J ⊆ J := by
      intro y hy
      exact hy
    have hsat : ∀ E : Finset α, E ⊆ J → Abundant (M E) x := by
      intro E hE
      have hxE : x ∉ E := by
        intro hx
        have hxJ := hE hx
        simp [J, hxD, hxb] at hxJ
      by_contra h
      obtain ⟨A, hA, A', hA', hxA, hlt, hsub⟩ := strict_collision_of_abundance_loss_under_saturation H E x hc hxE hwin h
      apply hpair
      refine ⟨A, hA, A', hA', hxA, hlt, ?_⟩
      intro y hy
      exact hE (hsub hy)
    have hcover : ∀ Y ∈ P, (Y ∈ M D ∧ M D ⊆ P) ∨ (Y ∈ M J ∧ M J ⊆ P) := by
      intro Y hY
      obtain ⟨R, hR, hQ, A, hA, he⟩ := (hP Y).mp hY
      let E : Finset α := D ∪ (R.biUnion id ∩ ({b} : Finset α))
      have hpart : Y ∈ M E ∧ M E ⊆ P := by
        constructor
        · apply Finset.mem_image.mpr
          refine ⟨A, hA, ?_⟩
          exact (Finset.union_assoc A D (R.biUnion id ∩ ({b} : Finset α))).symm.trans he.symm
        · intro Z hZ
          obtain ⟨B, hB, hBZ⟩ := Finset.mem_image.mp hZ
          apply (hP Z).mpr
          refine ⟨R, hR, hQ, B, hB, ?_⟩
          exact hBZ.symm.trans (Finset.union_assoc B D (R.biUnion id ∩ ({b} : Finset α))).symm
      have hE : E = D ∨ E = J := by
        by_cases hb : b ∈ R.biUnion id
        · right
          apply Finset.ext
          intro y
          by_cases hy : y = b
          · subst y
            simp [E, J, hb]
          · simp [E, J, hy]
        · left
          apply Finset.ext
          intro y
          by_cases hy : y = b
          · subst y
            simp [E, hb]
          · simp [E, hy]
      rcases hE with heD | heJ
      · rw [heD] at hpart
        exact Or.inl hpart
      · rw [heJ] at hpart
        exact Or.inr hpart
    have hsingle : ∀ E : Finset α, E ⊆ J → (∀ Y ∈ P, Y ∈ M E ∧ M E ⊆ P) → Abundant P x := by
      intro E hE hall
      by_cases hp : P.Nonempty
      · obtain ⟨Y, hY⟩ := hp
        have heq : P = M E := by
          apply Finset.Subset.antisymm
          · intro Z hZ
            exact (hall Z hZ).1
          · exact (hall Y hY).2
        rw [heq]
        exact hsat E hE
      · have heq : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
        simp [Abundant, freq, heq]
    apply hloss
    by_cases hD : M D ⊆ P
    · by_cases hJ : M J ⊆ P
      · have heq : P = M D ∪ M J := by
          apply Finset.Subset.antisymm
          · intro Y hY
            rcases hcover Y hY with hd | hj
            · exact Finset.mem_union.mpr (Or.inl hd.1)
            · exact Finset.mem_union.mpr (Or.inr hj.1)
          · exact Finset.union_subset hD hJ
        by_cases hb : b ∈ D
        · have hJD : J = D := by
            apply Finset.ext
            intro y
            by_cases hy : y = b
            · subst y
              simp [J, hb]
            · simp [J, hy]
          rw [heq, hJD, Finset.union_idempotent]
          exact hsat D hDJ
        · have hdisj : Disjoint ((M D).filter fun Y => x ∈ Y) ((M J).filter fun Y => x ∈ Y) := by
            apply Finset.disjoint_left.mpr
            intro Y hY hZ
            obtain ⟨hYD, hxY⟩ := Finset.mem_filter.mp hY
            obtain ⟨A, hA, hAY⟩ := Finset.mem_image.mp hYD
            obtain ⟨B, hB, hBY⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hZ).1
            change A ∪ D = Y at hAY
            change B ∪ J = Y at hBY
            have hbY : b ∈ Y := by
              rw [← hBY]
              simp [J]
            rw [← hAY] at hxY hbY
            exact hno ⟨A, hA, (Finset.mem_union.mp hxY).resolve_right hxD, (Finset.mem_union.mp hbY).resolve_right hb⟩
          have habD := hsat D hDJ
          have habJ := hsat J hJJ
          have hcard := Finset.card_union_le (M D) (M J)
          rw [heq]
          unfold Abundant freq at habD habJ ⊢
          rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj]
          omega
      · apply hsingle D hDJ
        intro Y hY
        rcases hcover Y hY with hd | hj
        · exact hd
        · exact False.elim (hJ hj.2)
    · apply hsingle J hJJ
      intro Y hY
      rcases hcover Y hY with hd | hj
      · exact False.elim (hD hd.2)
      · exact hj

theorem singleton_boundary_loss_forces_collision_or_frequency_split (H C : Finset (Finset α)) (D U Q : Finset α) (b x : α) (P : Finset (Finset α)) (hc : UC H) (hxD : x ∉ D) (hbD : b ∉ D) (hxb : x ≠ b) (hP : ∀ Y, Y ∈ P ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))) (hwin : Abundant H x) (hloss : ¬ Abundant P x) : (∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) ∨ (2 * freq (H.filter fun A => b ∉ A) x < (H.filter fun A => b ∉ A).card ∧ (H.filter fun A => b ∈ A).card < 2 * freq (H.filter fun A => b ∈ A) x) := by
    let J : Finset α := D ∪ {b}
    let M : Finset α → Finset (Finset α) := fun E => H.image (fun A => A ∪ E)
    by_cases hpair : ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ J
    · exact Or.inl hpair
    right
    have hDJ : D ⊆ J := by
      intro y hy
      exact Finset.mem_union.mpr (Or.inl hy)
    have hJJ : J ⊆ J := by
      intro y hy
      exact hy
    have hcounts (K : Finset (Finset α)) (hK : K ⊆ H) (E : Finset α) (hE : E ⊆ J) :
        (K.image (fun A => A ∪ E)).card ≤ K.card ∧
        freq K x ≤ freq (K.image (fun A => A ∪ E)) x := by
      refine ⟨Finset.card_image_le, ?_⟩
      have hsub : ∀ A ∈ K, ∀ B ∈ K, x ∈ A → A ∪ E = B ∪ E → B ⊆ A := by
        intro A hA B hB hxA he
        by_contra hba
        apply hpair
        refine ⟨A, hK hA, A ∪ B, hc A (hK hA) B (hK hB), hxA, ⟨?_, ?_⟩, ?_⟩
        · intro y hy
          exact Finset.mem_union.mpr (Or.inl hy)
        · intro hu
          apply hba
          intro y hy
          exact hu (Finset.mem_union.mpr (Or.inr hy))
        · intro y hy
          obtain ⟨hyU, hyA⟩ := Finset.mem_sdiff.mp hy
          have hyB := (Finset.mem_union.mp hyU).resolve_left hyA
          have hyAE : y ∈ A ∪ E := by
            rw [he]
            exact Finset.mem_union.mpr (Or.inl hyB)
          exact hE ((Finset.mem_union.mp hyAE).resolve_left hyA)
      have hi : Set.InjOn (fun A : Finset α => A ∪ E) (↑(K.filter fun A => x ∈ A) : Set (Finset α)) := by
        intro A hA B hB he
        change A ∪ E = B ∪ E at he
        obtain ⟨ha, hxa⟩ := Finset.mem_filter.mp hA
        obtain ⟨hb, hxb'⟩ := Finset.mem_filter.mp hB
        exact Finset.Subset.antisymm (hsub B hb A ha hxb' he.symm) (hsub A ha B hb hxa he)
      unfold freq
      calc
        _ = ((K.filter fun A => x ∈ A).image (fun A => A ∪ E)).card := (Finset.card_image_of_injOn hi).symm
        _ ≤ _ := by
          apply Finset.card_le_card
          intro Y hY
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hY
          obtain ⟨ha, hxA⟩ := Finset.mem_filter.mp hA
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨A, ha, rfl⟩, Finset.mem_union.mpr (Or.inl hxA)⟩
    have hcover : ∀ Y ∈ P, (Y ∈ M D ∧ M D ⊆ P) ∨ (Y ∈ M J ∧ M J ⊆ P) := by
      intro Y hY
      obtain ⟨R, hR, hQ, A, hA, he⟩ := (hP Y).mp hY
      let E : Finset α := D ∪ (R.biUnion id ∩ ({b} : Finset α))
      have hpart : Y ∈ M E ∧ M E ⊆ P := by
        constructor
        · apply Finset.mem_image.mpr
          refine ⟨A, hA, ?_⟩
          exact (Finset.union_assoc A D (R.biUnion id ∩ ({b} : Finset α))).symm.trans he.symm
        · intro Z hZ
          obtain ⟨B, hB, hBZ⟩ := Finset.mem_image.mp hZ
          apply (hP Z).mpr
          refine ⟨R, hR, hQ, B, hB, ?_⟩
          exact hBZ.symm.trans (Finset.union_assoc B D (R.biUnion id ∩ ({b} : Finset α))).symm
      have hE : E = D ∨ E = J := by
        by_cases hb : b ∈ R.biUnion id
        · right
          apply Finset.ext
          intro y
          by_cases hy : y = b
          · subst y
            simp [E, J, hb]
          · simp [E, J, hy]
        · left
          apply Finset.ext
          intro y
          by_cases hy : y = b
          · subst y
            simp [E, hb]
          · simp [E, hy]
      rcases hE with heD | heJ
      · rw [heD] at hpart
        exact Or.inl hpart
      · rw [heJ] at hpart
        exact Or.inr hpart
    unfold Abundant at hwin hloss
    have hsingle : ∀ E : Finset α, E ⊆ J → (∀ Y ∈ P, Y ∈ M E ∧ M E ⊆ P) → False := by
      intro E hE hall
      apply hloss
      by_cases hp : P.Nonempty
      · obtain ⟨Y, hY⟩ := hp
        have heq : P = M E := by
          apply Finset.Subset.antisymm
          · intro Z hZ
            exact (hall Z hZ).1
          · exact (hall Y hY).2
        rw [heq]
        obtain ⟨hs, hf⟩ := hcounts H (by intro A hA; exact hA) E hE
        exact le_trans hs (le_trans hwin (Nat.mul_le_mul_left 2 hf))
      · have heq : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
        simp [freq, heq]
    have hd : M D ⊆ P := by
      by_contra hn
      apply hsingle J hJJ
      intro Y hY
      exact (hcover Y hY).resolve_left (fun h => hn h.2)
    have hj : M J ⊆ P := by
      by_contra hn
      apply hsingle D hDJ
      intro Y hY
      exact (hcover Y hY).resolve_right (fun h => hn h.2)
    have hbJ : ∀ Y ∈ M J, b ∈ Y := by
      intro Y hY
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hY
      simp [J]
    have hon : (P.filter fun Y => b ∈ Y) = M J := by
      apply Finset.ext
      intro Y
      constructor
      · intro hY
        obtain ⟨hy, hb⟩ := Finset.mem_filter.mp hY
        rcases hcover Y hy with h | h
        · obtain ⟨A, hA, he⟩ := Finset.mem_image.mp h.1
          change A ∪ D = Y at he
          apply Finset.mem_image.mpr
          refine ⟨A, hA, ?_⟩
          change A ∪ (D ∪ {b}) = Y
          rw [← Finset.union_assoc, he]
          apply Finset.ext
          intro z
          by_cases hz : z = b
          · subst z
            simp [hb]
          · simp [hz]
        · exact h.1
      · intro hY
        exact Finset.mem_filter.mpr ⟨hj hY, hbJ Y hY⟩
    have hoff : (P.filter fun Y => b ∉ Y) = (H.filter fun A => b ∉ A).image (fun A => A ∪ D) := by
      apply Finset.ext
      intro Y
      constructor
      · intro hY
        obtain ⟨hy, hb⟩ := Finset.mem_filter.mp hY
        have hyD : Y ∈ M D := ((hcover Y hy).resolve_right (fun h => hb (hbJ Y h.1))).1
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hyD
        apply Finset.mem_image.mpr
        refine ⟨A, Finset.mem_filter.mpr ⟨hA, ?_⟩, rfl⟩
        intro ha
        exact hb (Finset.mem_union.mpr (Or.inl ha))
      · intro hY
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hY
        obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hA
        apply Finset.mem_filter.mpr
        refine ⟨hd (Finset.mem_image.mpr ⟨A, ha, rfl⟩), ?_⟩
        simp [hb, hbD]
    have hsum (K : Finset (Finset α)) :
        freq (K.filter fun A => b ∈ A) x + freq (K.filter fun A => b ∉ A) x = freq K x := by
      unfold freq
      simpa only [Finset.filter_filter, and_comm] using
        (Finset.card_filter_add_card_filter_not (s := K.filter fun A => x ∈ A) (fun A => b ∈ A))
    have h1 : (P.filter fun A => b ∈ A).card ≤ H.card ∧
        freq H x ≤ freq (P.filter fun A => b ∈ A) x := by
      rw [hon]
      exact hcounts H (by intro A hA; exact hA) J hJJ
    have h2 : (P.filter fun A => b ∉ A).card ≤ (H.filter fun A => b ∉ A).card ∧
        freq (H.filter fun A => b ∉ A) x ≤ freq (P.filter fun A => b ∉ A) x := by
      rw [hoff]
      exact hcounts (H.filter fun A => b ∉ A) (Finset.filter_subset _ _) D hDJ
    have hp := Finset.card_filter_add_card_filter_not (s := P) (fun A => b ∈ A)
    have hh := Finset.card_filter_add_card_filter_not (s := H) (fun A => b ∈ A)
    have hfp := hsum P
    have hfh := hsum H
    constructor <;> omega

theorem boundary_abundance_lifts_through_compatible_fiber (H C : Finset (Finset α)) (D U Q : Finset α) (b : α) (P : Finset (Finset α)) (hbD : b ∉ D) (hancestor : ∀ A ∈ H, b ∈ A → D ⊆ A) (hP : ∀ Y, Y ∈ P ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))) (hwin : Abundant H b) : Abundant P b := by
    by_cases hempty : P = ∅
    · subst P
      unfold Abundant
      simp
    obtain ⟨Y, hY⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    obtain ⟨R₀, hR₀, hQ₀, _⟩ := (hP Y).mp hY
    have hpos : (H.filter fun A => b ∈ A).card ≤ (P.filter fun A => b ∈ A).card := by
      apply Finset.card_le_card
      intro A hA
      obtain ⟨ha, hbA⟩ := Finset.mem_filter.mp hA
      refine Finset.mem_filter.mpr ⟨(hP A).mpr ⟨R₀, hR₀, hQ₀, A, ha, ?_⟩, hbA⟩
      rw [Finset.union_eq_left.mpr (hancestor A ha hbA)]
      symm
      apply Finset.union_eq_left.mpr
      intro y hy
      have he : y = b := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).2
      rw [he]
      exact hbA
    have hneg : (P.filter fun A => b ∉ A).card ≤ (H.filter fun A => b ∉ A).card := by
      calc
        _ ≤ ((H.filter fun A => b ∉ A).image (fun A => A ∪ D)).card := by
          apply Finset.card_le_card
          intro Z hZ
          obtain ⟨hz, hbZ⟩ := Finset.mem_filter.mp hZ
          obtain ⟨R, hR, hQ, A, hA, he⟩ := (hP Z).mp hz
          rw [he] at hbZ
          have hmiss : b ∉ A ∧ b ∉ R.biUnion id := by
            simpa [hbD] using hbZ
          refine Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hmiss.1⟩, ?_⟩
          rw [he, Finset.inter_singleton_of_notMem hmiss.2, Finset.union_empty]
        _ ≤ _ := Finset.card_image_le
    have hH := Finset.card_filter_add_card_filter_not (s := H) (fun A => b ∈ A)
    have hPcard := Finset.card_filter_add_card_filter_not (s := P) (fun A => b ∈ A)
    unfold Abundant freq at hwin ⊢
    omega

theorem boundary_abundance_on_private_projection_slice (H C L : Finset (Finset α)) (D U Q : Finset α) (b : α) (hbU : b ∉ U) (hbD : b ∉ D) (hQ : Q.Nonempty) (hsep : ∀ A ∈ H, Disjoint A U) (hDU : Disjoint D U) (hancestor : ∀ A ∈ H, b ∈ A → D ⊆ A) (hbij : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) {p | p.1.Nonempty ∧ ∃ R ⊆ C, R.biUnion id ∩ U = p.1 ∧ ∃ A ∈ H, p.2 = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))} (↑L : Set (Finset α))) (hwin : Abundant H b) : Abundant (L.filter fun A => A ∩ U = Q) b := by
    let K := L.filter fun A => A ∩ U = Q
    let P := K.image fun A => A \ U
    have hcoords : ∀ R : Finset (Finset α), ∀ A ∈ H,
        let Y := A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))
        ((R.biUnion id ∩ U) ∪ Y) ∩ U = R.biUnion id ∩ U ∧
        ((R.biUnion id ∩ U) ∪ Y) \ U = Y := by
      intro R A hA
      let Y := A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))
      have hy : ∀ z ∈ Y, z ∉ U := by
        intro z hz
        rcases Finset.mem_union.mp hz with hz | hz
        · rcases Finset.mem_union.mp hz with hz | hz
          · exact Finset.disjoint_left.mp (hsep A hA) hz
          · exact Finset.disjoint_left.mp hDU hz
        · have he := Finset.mem_singleton.mp (Finset.mem_inter.mp hz).2
          rw [he]
          exact hbU
      change ((R.biUnion id ∩ U) ∪ Y) ∩ U = R.biUnion id ∩ U ∧
        ((R.biUnion id ∩ U) ∪ Y) \ U = Y
      constructor
      · ext z
        constructor
        · intro hz
          obtain ⟨hz, hu⟩ := Finset.mem_inter.mp hz
          rcases Finset.mem_union.mp hz with hz | hz
          · exact hz
          · exact False.elim (hy z hz hu)
        · intro hz
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hz), (Finset.mem_inter.mp hz).2⟩
      · ext z
        constructor
        · intro hz
          obtain ⟨hz, hu⟩ := Finset.mem_sdiff.mp hz
          rcases Finset.mem_union.mp hz with hz | hz
          · exact False.elim (hu (Finset.mem_inter.mp hz).2)
          · exact hz
        · intro hz
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hz), hy z hz⟩
    have hP : ∀ Y, Y ∈ P ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧
        ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α)) := by
      intro Y
      constructor
      · intro hY
        obtain ⟨Z, hZ, he⟩ := Finset.mem_image.mp hY
        obtain ⟨hZL, hZQ⟩ := Finset.mem_filter.mp hZ
        obtain ⟨p, hp, hpZ⟩ := hbij.2.2 hZL
        obtain ⟨hne, R, hR, hfirst, A, hA, hsecond⟩ := hp
        change p.1 ∪ p.2 = Z at hpZ
        rw [← hfirst, hsecond] at hpZ
        have hc := hcoords R A hA
        rw [← hpZ] at hZQ he
        refine ⟨R, hR, hc.1.symm.trans hZQ, A, hA, ?_⟩
        exact he.symm.trans hc.2
      · intro hY
        obtain ⟨R, hR, hRQ, A, hA, he⟩ := hY
        subst Y
        let W := A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))
        have hne : (R.biUnion id ∩ U).Nonempty := by
          rw [hRQ]
          exact hQ
        have hL : (R.biUnion id ∩ U) ∪ W ∈ L := by
          have hp : (R.biUnion id ∩ U, W) ∈
              {p : Finset α × Finset α | p.1.Nonempty ∧
                ∃ R' ⊆ C, R'.biUnion id ∩ U = p.1 ∧
                ∃ A' ∈ H, p.2 = A' ∪ D ∪ (R'.biUnion id ∩ ({b} : Finset α))} := by
            exact ⟨hne, R, hR, rfl, A, hA, rfl⟩
          exact hbij.1 hp
        have hc := hcoords R A hA
        refine Finset.mem_image.mpr ⟨(R.biUnion id ∩ U) ∪ W, ?_, hc.2⟩
        exact Finset.mem_filter.mpr ⟨hL, hc.1.trans hRQ⟩
    have hbound := boundary_abundance_lifts_through_compatible_fiber H C D U Q b P hbD hancestor hP hwin
    have hinj : ∀ A ∈ K, ∀ A' ∈ K, A \ U = A' \ U → A = A' := by
      intro A hA A' hA' he
      have ha := (Finset.mem_filter.mp hA).2
      have ha' := (Finset.mem_filter.mp hA').2
      ext z
      by_cases hu : z ∈ U
      · have ht : A ∩ U = A' ∩ U := ha.trans ha'.symm
        have hz : z ∈ A ∩ U ↔ z ∈ A' ∩ U := by rw [ht]
        simpa [hu] using hz
      · have hz : z ∈ A \ U ↔ z ∈ A' \ U := by rw [he]
        simpa [hu] using hz
    have hcard : K.card = P.card := by
      apply Finset.card_bij (fun A _ => A \ U)
      · intro A hA
        exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
      · intro A hA A' hA' he
        exact hinj A hA A' hA' he
      · intro Y hY
        obtain ⟨A, hA, he⟩ := Finset.mem_image.mp hY
        exact ⟨A, hA, he⟩
    have hfreq : freq K b = freq P b := by
      unfold freq
      apply Finset.card_bij (fun A _ => A \ U)
      · intro A hA
        obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨A, ha, rfl⟩, Finset.mem_sdiff.mpr ⟨hb, hbU⟩⟩
      · intro A hA A' hA' he
        exact hinj A (Finset.mem_filter.mp hA).1 A' (Finset.mem_filter.mp hA').1 he
      · intro Y hY
        obtain ⟨hy, hb⟩ := Finset.mem_filter.mp hY
        obtain ⟨A, hA, he⟩ := Finset.mem_image.mp hy
        rw [← he] at hb
        exact ⟨A, Finset.mem_filter.mpr ⟨hA, (Finset.mem_sdiff.mp hb).1⟩, he⟩
    change Abundant K b
    unfold Abundant at hbound ⊢
    rw [hcard, hfreq]
    exact hbound

theorem boundary_abundance_on_lost_family (H C L : Finset (Finset α)) (D U : Finset α) (b : α) (hbU : b ∉ U) (hbD : b ∉ D) (hsep : ∀ A ∈ H, Disjoint A U) (hDU : Disjoint D U) (hancestor : ∀ A ∈ H, b ∈ A → D ⊆ A) (hbij : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) {p | p.1.Nonempty ∧ ∃ R ⊆ C, R.biUnion id ∩ U = p.1 ∧ ∃ A ∈ H, p.2 = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))} (↑L : Set (Finset α))) (hwin : Abundant H b) : Abundant L b := by
    let f := fun A : Finset α => A ∩ U
    let I := L.image f
    have hne : ∀ Q ∈ I, Q.Nonempty := by
      intro Q hQ
      obtain ⟨Z, hZ, hZQ⟩ := Finset.mem_image.mp hQ
      obtain ⟨p, hp, he⟩ := hbij.surjOn hZ
      obtain ⟨hpne, R, hR, hfirst, A, hA, hsecond⟩ := hp
      obtain ⟨z, hz⟩ := hpne
      have hzU : z ∈ U := by
        rw [← hfirst] at hz
        exact (Finset.mem_inter.mp hz).2
      change p.1 ∪ p.2 = Z at he
      rw [← hZQ]
      change (Z ∩ U).Nonempty
      rw [← he]
      exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hz), hzU⟩⟩
    have hmap : Set.MapsTo f (↑L : Set (Finset α)) (↑I : Set (Finset α)) := by
      intro A hA
      exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
    have hmapb : Set.MapsTo f (↑(L.filter fun A => b ∈ A) : Set (Finset α)) (↑I : Set (Finset α)) := by
      intro A hA
      exact hmap (Finset.mem_filter.mp hA).1
    have hslice : ∀ Q ∈ I,
        (L.filter fun A => f A = Q).card ≤
          2 * ((L.filter fun A => b ∈ A).filter fun A => f A = Q).card := by
      intro Q hQ
      have hw := boundary_abundance_on_private_projection_slice H C L D U Q b
        hbU hbD (hne Q hQ) hsep hDU hancestor hbij hwin
      have heq : ((L.filter fun A => b ∈ A).filter fun A => f A = Q) =
          ((L.filter fun A => f A = Q).filter fun A => b ∈ A) := by
        ext A
        simp [and_comm, and_left_comm, and_assoc]
      rw [heq]
      exact hw
    have hsum : ∀ J : Finset (Finset α), J ⊆ I →
        (∑ Q ∈ J, (L.filter fun A => f A = Q).card) ≤
          2 * (∑ Q ∈ J, ((L.filter fun A => b ∈ A).filter fun A => f A = Q).card) := by
      intro J
      refine Finset.induction_on J ?_ ?_
      · intro hJ
        simp
      · intro Q K hQ ih hK
        have hQI : Q ∈ I := hK (Finset.mem_insert_self Q K)
        have hKI : K ⊆ I := by
          intro Y hY
          exact hK (Finset.mem_insert_of_mem hY)
        have h1 := hslice Q hQI
        have h2 := ih hKI
        rw [Finset.sum_insert hQ, Finset.sum_insert hQ]
        omega
    unfold Abundant freq
    rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.card_eq_sum_card_fiberwise hmapb]
    exact hsum I (fun _ h => h)

theorem retained_winner_avoids_boundary_and_loses_projection_slice (F H C L : Finset (Finset α)) (D U : Finset α) (b x : α) (hL : L ⊆ F) (hH : H = F \ L) (hbU : b ∉ U) (hbD : b ∉ D) (hsep : ∀ A ∈ H, Disjoint A U) (hDU : Disjoint D U) (hancestor : ∀ A ∈ H, b ∈ A → D ⊆ A) (hbij : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) {p | p.1.Nonempty ∧ ∃ R ⊆ C, R.biUnion id ∩ U = p.1 ∧ ∃ A ∈ H, p.2 = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))} (↑L : Set (Finset α))) (hnowin : ¬ Winner F) (hwin : Abundant H x) : x ≠ b ∧ ∃ Q ∈ L.image (fun A => A ∩ U), Q.Nonempty ∧ ¬ Abundant (L.filter fun A => A ∩ U = Q) x := by
    have hloss : ¬ Abundant L x := by
      intro hwinL
      apply hnowin
      refine ⟨x, ?_⟩
      have hcard : H.card + L.card = F.card := by
        rw [hH]
        exact Finset.card_sdiff_add_card_eq_card hL
      have hsub : (L.filter fun A => x ∈ A) ⊆ (F.filter fun A => x ∈ A) := by
        intro A hA
        obtain ⟨hAL, hxA⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨hL hAL, hxA⟩
      have heq : (H.filter fun A => x ∈ A) =
          (F.filter fun A => x ∈ A) \ (L.filter fun A => x ∈ A) := by
        rw [hH]
        ext A
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hAF, hAL⟩, hxA⟩
          exact ⟨⟨hAF, hxA⟩, fun h => hAL h.1⟩
        · rintro ⟨⟨hAF, hxA⟩, hnot⟩
          exact ⟨⟨hAF, fun hAL => hnot ⟨hAL, hxA⟩⟩, hxA⟩
      have hfreq : freq H x + freq L x = freq F x := by
        unfold freq
        rw [heq]
        exact Finset.card_sdiff_add_card_eq_card hsub
      unfold Abundant at hwin hwinL ⊢
      omega
    have hxb : x ≠ b := by
      intro he
      subst x
      exact hloss (boundary_abundance_on_lost_family H C L D U b
        hbU hbD hsep hDU hancestor hbij hwin)
    refine ⟨hxb, ?_⟩
    let f := fun A : Finset α => A ∩ U
    let I := L.image f
    have hne : ∀ Q ∈ I, Q.Nonempty := by
      intro Q hQ
      obtain ⟨Z, hZ, hZQ⟩ := Finset.mem_image.mp hQ
      obtain ⟨p, hp, he⟩ := hbij.surjOn hZ
      obtain ⟨hpne, R, hR, hfirst, A, hA, hsecond⟩ := hp
      obtain ⟨z, hz⟩ := hpne
      have hzU : z ∈ U := by
        rw [← hfirst] at hz
        exact (Finset.mem_inter.mp hz).2
      change p.1 ∪ p.2 = Z at he
      rw [← hZQ]
      change (Z ∩ U).Nonempty
      rw [← he]
      exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hz), hzU⟩⟩
    by_contra hnone
    apply hloss
    have hmap : Set.MapsTo f (↑L : Set (Finset α)) (↑I : Set (Finset α)) := by
      intro A hA
      exact Finset.mem_image.mpr ⟨A, hA, rfl⟩
    have hmapx : Set.MapsTo f (↑(L.filter fun A => x ∈ A) : Set (Finset α)) (↑I : Set (Finset α)) := by
      intro A hA
      exact hmap (Finset.mem_filter.mp hA).1
    have hslice : ∀ Q ∈ I,
        (L.filter fun A => f A = Q).card ≤
          2 * ((L.filter fun A => x ∈ A).filter fun A => f A = Q).card := by
      intro Q hQ
      have hw : Abundant (L.filter fun A => f A = Q) x := by
        by_contra hbad
        exact hnone ⟨Q, hQ, hne Q hQ, hbad⟩
      have heq : ((L.filter fun A => x ∈ A).filter fun A => f A = Q) =
          ((L.filter fun A => f A = Q).filter fun A => x ∈ A) := by
        ext A
        simp [and_comm, and_left_comm, and_assoc]
      rw [heq]
      exact hw
    have hsum : ∀ J : Finset (Finset α), J ⊆ I →
        (∑ Q ∈ J, (L.filter fun A => f A = Q).card) ≤
          2 * (∑ Q ∈ J, ((L.filter fun A => x ∈ A).filter fun A => f A = Q).card) := by
      intro J
      refine Finset.induction_on J ?_ ?_
      · intro hJ
        simp
      · intro Q K hQ ih hK
        have hQI : Q ∈ I := hK (Finset.mem_insert_self Q K)
        have hKI : K ⊆ I := by
          intro Y hY
          exact hK (Finset.mem_insert_of_mem hY)
        have h1 := hslice Q hQI
        have h2 := ih hKI
        rw [Finset.sum_insert hQ, Finset.sum_insert hQ]
        omega
    unfold Abundant freq
    rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.card_eq_sum_card_fiberwise hmapx]
    exact hsum I (fun _ h => h)

theorem outside_abundance_iff_on_compatible_projection_slice (H C L P : Finset (Finset α)) (D U Q : Finset α) (b x : α) (hbU : b ∉ U) (hxU : x ∉ U) (hQ : Q.Nonempty) (hQU : Q ⊆ U) (hsep : ∀ A ∈ H, Disjoint A U) (hDU : Disjoint D U) (hP : ∀ Y, Y ∈ P ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))) (hbij : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) {p | p.1.Nonempty ∧ ∃ R ⊆ C, R.biUnion id ∩ U = p.1 ∧ ∃ A ∈ H, p.2 = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))} (↑L : Set (Finset α))) : Abundant (L.filter fun A => A ∩ U = Q) x ↔ Abundant P x := by
    let S : Set (Finset α × Finset α) :=
      {p | p.1.Nonempty ∧ ∃ R ⊆ C, R.biUnion id ∩ U = p.1 ∧
        ∃ A ∈ H, p.2 = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))}
    change Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) S
      (↑L : Set (Finset α)) at hbij
    have hproj : ∀ p ∈ S, (p.1 ∪ p.2) ∩ U = p.1 := by
      intro p hp
      obtain ⟨_, R, _, hfirst, A, hA, hsecond⟩ := hp
      apply Finset.ext
      intro z
      constructor
      · intro hz
        obtain ⟨hzp, hzU⟩ := Finset.mem_inter.mp hz
        rcases Finset.mem_union.mp hzp with hz1 | hz2
        · exact hz1
        · rw [hsecond] at hz2
          rcases Finset.mem_union.mp hz2 with hzAD | hzb
          · rcases Finset.mem_union.mp hzAD with hzA | hzD
            · exact (Finset.disjoint_left.mp (hsep A hA) hzA hzU).elim
            · exact (Finset.disjoint_left.mp hDU hzD hzU).elim
          · have he : z = b := Finset.mem_singleton.mp (Finset.mem_inter.mp hzb).2
            rw [he] at hzU
            exact (hbU hzU).elim
      · intro hz
        refine Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hz), ?_⟩
        rw [← hfirst] at hz
        exact (Finset.mem_inter.mp hz).2
    have hdom : ∀ p ∈ P ×ˢ ({Q} : Finset (Finset α)), (p.2, p.1) ∈ S := by
      intro p hp
      obtain ⟨hpP, hpQ⟩ := Finset.mem_product.mp hp
      have he : p.2 = Q := Finset.mem_singleton.mp hpQ
      rw [he]
      exact ⟨hQ, (hP p.1).mp hpP⟩
    refine outside_abundance_iff_of_private_union_product P ({Q} : Finset (Finset α))
      (L.filter fun A => A ∩ U = Q) U ?_ ?_ ?_ x hxU
    · exact ⟨Q, Finset.mem_singleton.mpr rfl⟩
    · intro B hB
      rw [Finset.mem_singleton.mp hB]
      exact hQU
    · refine ⟨?_, ?_, ?_⟩
      · intro p hp
        change p ∈ P ×ˢ ({Q} : Finset (Finset α)) at hp
        have hpS := hdom p hp
        have he : p.2 = Q := Finset.mem_singleton.mp (Finset.mem_product.mp hp).2
        change p.1 ∪ p.2 ∈ L.filter fun A => A ∩ U = Q
        rw [Finset.union_comm p.1 p.2]
        exact Finset.mem_filter.mpr ⟨hbij.1 hpS, (hproj (p.2, p.1) hpS).trans he⟩
      · intro p hp q hq he
        change p.1 ∪ p.2 = q.1 ∪ q.2 at he
        have hs : (p.2, p.1) = (q.2, q.1) := by
          apply hbij.injOn (hdom p hp) (hdom q hq)
          change p.2 ∪ p.1 = q.2 ∪ q.1
          rw [Finset.union_comm p.2 p.1, Finset.union_comm q.2 q.1, he]
        exact Prod.ext (congrArg Prod.snd hs) (congrArg Prod.fst hs)
      · intro Z hZ
        obtain ⟨hZL, hZQ⟩ := Finset.mem_filter.mp hZ
        obtain ⟨p, hp, he⟩ := hbij.surjOn hZL
        change p.1 ∪ p.2 = Z at he
        have hfirst : p.1 = Q := by
          rw [← hproj p hp, he, hZQ]
        have hsecond : p.2 ∈ P := by
          apply (hP p.2).mpr
          rw [← hfirst]
          exact hp.2
        refine ⟨(p.2, p.1), ?_, ?_⟩
        · exact Finset.mem_product.mpr ⟨hsecond, Finset.mem_singleton.mpr hfirst⟩
        · change p.2 ∪ p.1 = Z
          rw [Finset.union_comm p.2 p.1, he]

theorem retained_winner_forces_boundary_collision_or_frequency_split (F H C L : Finset (Finset α)) (D U : Finset α) (b x : α) (P : Finset α → Finset (Finset α)) (hc : UC H) (hL : L ⊆ F) (hH : H = F \ L) (hbU : b ∉ U) (hbD : b ∉ D) (hxU : x ∉ U) (hxD : x ∉ D) (hsep : ∀ A ∈ H, Disjoint A U) (hDU : Disjoint D U) (hancestor : ∀ A ∈ H, b ∈ A → D ⊆ A) (hP : ∀ Q Y, Y ∈ P Q ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))) (hbij : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) {p | p.1.Nonempty ∧ ∃ R ⊆ C, R.biUnion id ∩ U = p.1 ∧ ∃ A ∈ H, p.2 = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))} (↑L : Set (Finset α))) (hnowin : ¬ Winner F) (hwin : Abundant H x) : x ≠ b ∧ ((∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) ∨ (2 * freq (H.filter fun A => b ∉ A) x < (H.filter fun A => b ∉ A).card ∧ (H.filter fun A => b ∈ A).card < 2 * freq (H.filter fun A => b ∈ A) x)) := by
    obtain ⟨hxb, Q, hQmem, hQ, hloss⟩ :=
      retained_winner_avoids_boundary_and_loses_projection_slice F H C L D U b x
        hL hH hbU hbD hsep hDU hancestor hbij hnowin hwin
    have hQU : Q ⊆ U := by
      obtain ⟨A, hA, he⟩ := Finset.mem_image.mp hQmem
      rw [← he]
      exact Finset.inter_subset_right
    have hfiber : ¬ Abundant (P Q) x := by
      intro hw
      apply hloss
      exact (outside_abundance_iff_on_compatible_projection_slice H C L (P Q)
        D U Q b x hbU hxU hQ hQU hsep hDU (hP Q) hbij).mpr hw
    refine ⟨hxb, ?_⟩
    exact singleton_boundary_loss_forces_collision_or_frequency_split H C D U Q
      b x (P Q) hc hxD hbD hxb (hP Q) hwin hfiber

theorem boundary_collision_forces_saturating_generator (H S : Finset (Finset α)) (D : Finset α) (b : α) (hgen : ∀ A, A ∈ H ↔ ∃ R ⊆ S, R.biUnion id = A) (hancestor : ∀ G ∈ S, b ∈ G → D ⊆ G) (A A' : Finset α) (hA : A ∈ H) (hA' : A' ∈ H) (hsub : A ⊂ A') (hdiff : A' \ A ⊆ D ∪ {b}) (hbA : b ∉ A) (hbA' : b ∈ A') : A' = A ∪ D ∪ {b} ∧ ∃ G ∈ S, b ∈ G ∧ G \ (D ∪ {b}) ⊆ A ∧ A ∪ G = A' ∧ ∀ B ∈ H, A ⊆ B → B ∪ D ∪ {b} ∈ H := by
    obtain ⟨R, hRS, hR⟩ := (hgen A').mp hA'
    have hbR : b ∈ R.biUnion id := by
      rw [hR]
      exact hbA'
    obtain ⟨G, hGR, hbG⟩ := Finset.mem_biUnion.mp hbR
    change b ∈ G at hbG
    have hGS : G ∈ S := hRS hGR
    have hGA' : G ⊆ A' := by
      intro y hy
      rw [← hR]
      exact Finset.mem_biUnion.mpr ⟨G, hGR, hy⟩
    have hDG : D ∪ {b} ⊆ G := by
      intro y hy
      rcases Finset.mem_union.mp hy with hyD | hyb
      · exact hancestor G hGS hbG hyD
      · rw [Finset.mem_singleton.mp hyb]
        exact hbG
    have hrest : G \ (D ∪ {b}) ⊆ A := by
      intro y hy
      obtain ⟨hyG, hyn⟩ := Finset.mem_sdiff.mp hy
      by_contra hyA
      exact hyn (hdiff (Finset.mem_sdiff.mpr ⟨hGA' hyG, hyA⟩))
    have hAG : A ∪ G = A' := by
      apply Finset.Subset.antisymm
      · intro y hy
        rcases Finset.mem_union.mp hy with hyA | hyG
        · exact hsub.1 hyA
        · exact hGA' hyG
      · intro y hy
        by_cases hyA : y ∈ A
        · exact Finset.mem_union.mpr (Or.inl hyA)
        · have hyD := hdiff (Finset.mem_sdiff.mpr ⟨hy, hyA⟩)
          exact Finset.mem_union.mpr (Or.inr (hDG hyD))
    have hsat : ∀ B : Finset α, A ⊆ B → B ∪ G = B ∪ D ∪ {b} := by
      intro B hAB
      rw [Finset.union_assoc]
      apply Finset.Subset.antisymm
      · intro y hy
        rcases Finset.mem_union.mp hy with hyB | hyG
        · exact Finset.mem_union.mpr (Or.inl hyB)
        · by_cases hyD : y ∈ D ∪ {b}
          · exact Finset.mem_union.mpr (Or.inr hyD)
          · have hyA := hrest (Finset.mem_sdiff.mpr ⟨hyG, hyD⟩)
            exact Finset.mem_union.mpr (Or.inl (hAB hyA))
      · intro y hy
        rcases Finset.mem_union.mp hy with hyB | hyD
        · exact Finset.mem_union.mpr (Or.inl hyB)
        · exact Finset.mem_union.mpr (Or.inr (hDG hyD))
    refine ⟨hAG.symm.trans (hsat A (fun _ hy => hy)), G, hGS, hbG, hrest, hAG, ?_⟩
    intro B hB hAB
    obtain ⟨K, hKS, hK⟩ := (hgen B).mp hB
    apply (hgen (B ∪ D ∪ {b})).mpr
    refine ⟨insert G K, Finset.insert_subset hGS hKS, ?_⟩
    rw [Finset.biUnion_insert, hK]
    change G ∪ B = B ∪ D ∪ {b}
    rw [Finset.union_comm G B]
    exact hsat B hAB

theorem boundary_collision_generator_dichotomy (H S : Finset (Finset α)) (D : Finset α) (b : α) (hgen : ∀ A, A ∈ H ↔ ∃ R ⊆ S, R.biUnion id = A) (hancestor : ∀ G ∈ S, b ∈ G → D ⊆ G) (A A' : Finset α) (hA : A ∈ H) (hA' : A' ∈ H) (hsub : A ⊂ A') (hdiff : A' \ A ⊆ D ∪ {b}) : b ∉ A ∧ ((b ∉ A' ∧ ∃ G ∈ S, (G \ A).Nonempty ∧ G \ A ⊆ D ∧ A ∪ G ⊆ A' ∧ A ∪ G ∈ H) ∨ (b ∈ A' ∧ A' = A ∪ D ∪ {b} ∧ ∃ G ∈ S, b ∈ G ∧ G \ (D ∪ {b}) ⊆ A ∧ A ∪ G = A' ∧ ∀ B ∈ H, A ⊆ B → B ∪ D ∪ {b} ∈ H)) := by
    obtain ⟨x, hxA', hxA⟩ := (Finset.ssubset_iff_of_subset hsub.1).mp hsub
    obtain ⟨K, hKS, hK⟩ := (hgen A).mp hA
    have hbA : b ∉ A := by
      intro hb
      have hbK : b ∈ K.biUnion id := by
        rw [hK]
        exact hb
      obtain ⟨G, hGK, hbG⟩ := Finset.mem_biUnion.mp hbK
      change b ∈ G at hbG
      have hxD := hdiff (Finset.mem_sdiff.mpr ⟨hxA', hxA⟩)
      apply hxA
      rcases Finset.mem_union.mp hxD with hxD | hxb
      · rw [← hK]
        exact Finset.mem_biUnion.mpr ⟨G, hGK, hancestor G (hKS hGK) hbG hxD⟩
      · rw [Finset.mem_singleton.mp hxb]
        exact hb
    refine ⟨hbA, ?_⟩
    by_cases hbA' : b ∈ A'
    · right
      exact ⟨hbA', boundary_collision_forces_saturating_generator H S D b hgen hancestor A A' hA hA' hsub hdiff hbA hbA'⟩
    · left
      obtain ⟨R, hRS, hR⟩ := (hgen A').mp hA'
      have hxR : x ∈ R.biUnion id := by
        rw [hR]
        exact hxA'
      obtain ⟨G, hGR, hxG⟩ := Finset.mem_biUnion.mp hxR
      change x ∈ G at hxG
      have hGS : G ∈ S := hRS hGR
      have hGA' : G ⊆ A' := by
        intro y hy
        rw [← hR]
        exact Finset.mem_biUnion.mpr ⟨G, hGR, hy⟩
      have hGD : G \ A ⊆ D := by
        intro y hy
        obtain ⟨hyG, hyA⟩ := Finset.mem_sdiff.mp hy
        have hyA' := hGA' hyG
        have hyD := hdiff (Finset.mem_sdiff.mpr ⟨hyA', hyA⟩)
        rcases Finset.mem_union.mp hyD with hyD | hyb
        · exact hyD
        · rw [Finset.mem_singleton.mp hyb] at hyA'
          exact False.elim (hbA' hyA')
      refine ⟨hbA', G, hGS, ⟨x, Finset.mem_sdiff.mpr ⟨hxG, hxA⟩⟩, hGD, Finset.union_subset hsub.1 hGA', ?_⟩
      apply (hgen (A ∪ G)).mpr
      refine ⟨insert G K, Finset.insert_subset hGS hKS, ?_⟩
      rw [Finset.biUnion_insert, hK]
      change G ∪ A = A ∪ G
      exact Finset.union_comm G A

theorem collision_free_losing_projection_requires_both_boundary_traces (H C P : Finset (Finset α)) (D U Q : Finset α) (b x : α) (hc : UC H) (hxD : x ∉ D) (hxb : x ≠ b) (hP : ∀ Y, Y ∈ P ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))) (hwin : Abundant H x) (hloss : ¬ Abundant P x) (hnocollision : ¬ ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) : (∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ b ∉ R.biUnion id) ∧ (∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ b ∈ R.biUnion id) := by
    have hpos : 0 < P.card := by
      unfold Abundant at hloss
      omega
    obtain ⟨Y₀, hY₀⟩ := Finset.card_pos.mp hpos
    obtain ⟨R₀, hR₀, hQ₀, _⟩ := (hP Y₀).mp hY₀
    have hvar : ¬ ∀ R ⊆ C, R.biUnion id ∩ U = Q → (b ∈ R.biUnion id ↔ b ∈ R₀.biUnion id) := by
      intro hall
      have htrace : ∀ R ⊆ C, R.biUnion id ∩ U = Q → R.biUnion id ∩ ({b} : Finset α) = R₀.biUnion id ∩ ({b} : Finset α) := by
        intro R hR hQ
        apply Finset.ext
        intro y
        rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_singleton]
        by_cases hy : y = b
        · subst y
          exact and_congr (hall R hR hQ) Iff.rfl
        · simp [hy]
      let E := D ∪ (R₀.biUnion id ∩ ({b} : Finset α))
      have hE : E ⊆ D ∪ {b} := by
        intro y hy
        rcases Finset.mem_union.mp hy with hyD | hyR
        · exact Finset.mem_union.mpr (Or.inl hyD)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hyR).2)
      have hxE : x ∉ E := by
        intro hx
        rcases Finset.mem_union.mp (hE hx) with hx | hx
        · exact hxD hx
        · exact hxb (Finset.mem_singleton.mp hx)
      have heq : P = H.image (fun A => A ∪ E) := by
        apply Finset.ext
        intro Y
        constructor
        · intro hY
          obtain ⟨R, hR, hQ, A, hA, hYA⟩ := (hP Y).mp hY
          refine Finset.mem_image.mpr ⟨A, hA, ?_⟩
          change A ∪ (D ∪ (R₀.biUnion id ∩ ({b} : Finset α))) = Y
          rw [hYA, Finset.union_assoc, htrace R hR hQ]
        · intro hY
          obtain ⟨A, hA, hAY⟩ := Finset.mem_image.mp hY
          apply (hP Y).mpr
          refine ⟨R₀, hR₀, hQ₀, A, hA, ?_⟩
          change A ∪ E = Y at hAY
          rw [← hAY, Finset.union_assoc]
      have hlossE : ¬ Abundant (H.image (fun A => A ∪ E)) x := by
        rw [← heq]
        exact hloss
      obtain ⟨A, hA, A', hA', hxA, hsub, hdiff⟩ := strict_collision_of_abundance_loss_under_saturation H E x hc hxE hwin hlossE
      apply hnocollision
      exact ⟨A, hA, A', hA', hxA, hsub, fun _ hy => hE (hdiff hy)⟩
    constructor
    · by_contra h
      have hall : ∀ R ⊆ C, R.biUnion id ∩ U = Q → b ∈ R.biUnion id := by
        intro R hR hQ
        by_contra hb
        exact h ⟨R, hR, hQ, hb⟩
      apply hvar
      intro R hR hQ
      exact ⟨fun _ => hall R₀ hR₀ hQ₀, fun _ => hall R hR hQ⟩
    · by_contra h
      apply hvar
      intro R hR hQ
      constructor
      · intro hb
        exact False.elim (h ⟨R, hR, hQ, hb⟩)
      · intro hb
        exact False.elim (h ⟨R₀, hR₀, hQ₀, hb⟩)

theorem mixed_boundary_projection_exact_winner_frequency (H C P : Finset (Finset α)) (D U Q : Finset α) (b x : α) (hc : UC H) (hbD : b ∉ D) (hxD : x ∉ D) (hxb : x ≠ b) (hP : ∀ Y, Y ∈ P ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))) (hoff : ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ b ∉ R.biUnion id) (hon : ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ b ∈ R.biUnion id) (hnocollision : ¬ ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) : P = (H.image (fun A => A ∪ D)) ∪ (H.image (fun A => A ∪ D ∪ {b})) ∧ freq P x = freq H x + freq (H.filter fun A => b ∉ A) x := by
    obtain ⟨R₀, hR₀, hQ₀, hb₀⟩ := hoff
    obtain ⟨R₁, hR₁, hQ₁, hb₁⟩ := hon
    have hzero : ∀ V : Finset α, b ∉ V → V ∩ ({b} : Finset α) = ∅ := by
      intro V hbV
      apply Finset.ext
      intro y
      by_cases hy : y = b
      · subst y
        simp [hbV]
      · simp [hy]
    have hone : ∀ V : Finset α, b ∈ V → V ∩ ({b} : Finset α) = {b} := by
      intro V hbV
      apply Finset.ext
      intro y
      by_cases hy : y = b
      · subst y
        simp [hbV]
      · simp [hy]
    have heq : P = (H.image (fun A => A ∪ D)) ∪ (H.image (fun A => A ∪ D ∪ {b})) := by
      apply Finset.ext
      intro Y
      constructor
      · intro hY
        obtain ⟨R, hR, hQ, A, hA, hYA⟩ := (hP Y).mp hY
        by_cases hbR : b ∈ R.biUnion id
        · rw [hone _ hbR] at hYA
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨A, hA, hYA.symm⟩))
        · rw [hzero _ hbR, Finset.union_empty] at hYA
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨A, hA, hYA.symm⟩))
      · intro hY
        apply (hP Y).mpr
        rcases Finset.mem_union.mp hY with hY | hY
        · obtain ⟨A, hA, hAY⟩ := Finset.mem_image.mp hY
          refine ⟨R₀, hR₀, hQ₀, A, hA, ?_⟩
          rw [hzero _ hb₀, Finset.union_empty]
          exact hAY.symm
        · obtain ⟨A, hA, hAY⟩ := Finset.mem_image.mp hY
          refine ⟨R₁, hR₁, hQ₁, A, hA, ?_⟩
          rw [hone _ hb₁]
          exact hAY.symm
    refine ⟨heq, ?_⟩
    let X := H.filter fun A => x ∈ A
    let Z := (H.filter fun A => b ∉ A).filter fun A => x ∈ A
    have hZX : Z ⊆ X := by
      intro A hA
      obtain ⟨hA, hxA⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, hxA⟩
    have hsub : ∀ A ∈ X, ∀ B ∈ H, B ⊆ A ∪ D ∪ {b} → B ⊆ A := by
      intro A hA B hB hBA
      obtain ⟨hAH, hxA⟩ := Finset.mem_filter.mp hA
      have he : A = A ∪ B := by
        by_contra hne
        apply hnocollision
        refine ⟨A, hAH, A ∪ B, hc A hAH B hB, hxA, ?_, ?_⟩
        · apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨?_, hne⟩
          intro y hy
          exact Finset.mem_union.mpr (Or.inl hy)
        · intro y hy
          obtain ⟨hyAB, hyA⟩ := Finset.mem_sdiff.mp hy
          have hyB := (Finset.mem_union.mp hyAB).resolve_left hyA
          rcases Finset.mem_union.mp (hBA hyB) with hyAD | hyb
          · exact Finset.mem_union.mpr (Or.inl ((Finset.mem_union.mp hyAD).resolve_left hyA))
          · exact Finset.mem_union.mpr (Or.inr hyb)
      intro y hy
      rw [he]
      exact Finset.mem_union.mpr (Or.inr hy)
    have hinj : Set.InjOn (fun A : Finset α => A ∪ D ∪ {b}) (↑X : Set (Finset α)) := by
      intro A hA B hB h
      change A ∈ X at hA
      change B ∈ X at hB
      change A ∪ D ∪ {b} = B ∪ D ∪ {b} at h
      apply Finset.Subset.antisymm
      · apply hsub B hB A (Finset.mem_filter.mp hA).1
        rw [← h]
        intro y hy
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hy)))
      · apply hsub A hA B (Finset.mem_filter.mp hB).1
        rw [h]
        intro y hy
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hy)))
    have hinjZ : Set.InjOn (fun A : Finset α => A ∪ D) (↑Z : Set (Finset α)) := by
      intro A hA B hB h
      change A ∪ D = B ∪ D at h
      apply hinj (hZX hA) (hZX hB)
      change A ∪ D ∪ {b} = B ∪ D ∪ {b}
      rw [h]
    have hsplit : (P.filter fun A => x ∈ A) = (X.image (fun A => A ∪ D ∪ {b})) ∪ (Z.image (fun A => A ∪ D)) := by
      apply Finset.ext
      intro Y
      constructor
      · intro hY
        obtain ⟨hYP, hxY⟩ := Finset.mem_filter.mp hY
        rw [heq] at hYP
        rcases Finset.mem_union.mp hYP with hY | hY
        · obtain ⟨A, hA, hAY⟩ := Finset.mem_image.mp hY
          change A ∪ D = Y at hAY
          subst Y
          have hxA := (Finset.mem_union.mp hxY).resolve_right hxD
          by_cases hbA : b ∈ A
          · apply Finset.mem_union.mpr
            left
            refine Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩, ?_⟩
            change A ∪ D ∪ {b} = A ∪ D
            apply Finset.ext
            intro y
            by_cases hy : y = b
            · subst y
              simp [hbA]
            · simp [hy]
          · apply Finset.mem_union.mpr
            right
            exact Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA, hbA⟩, hxA⟩, rfl⟩
        · obtain ⟨A, hA, hAY⟩ := Finset.mem_image.mp hY
          change A ∪ D ∪ {b} = Y at hAY
          subst Y
          have hxA : x ∈ A := by
            rcases Finset.mem_union.mp hxY with hxAD | hxb'
            · exact (Finset.mem_union.mp hxAD).resolve_right hxD
            · exact False.elim (hxb (Finset.mem_singleton.mp hxb'))
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hxA⟩, rfl⟩))
      · intro hY
        rcases Finset.mem_union.mp hY with hY | hY
        · obtain ⟨A, hA, hAY⟩ := Finset.mem_image.mp hY
          change A ∪ D ∪ {b} = Y at hAY
          subst Y
          obtain ⟨hAH, hxA⟩ := Finset.mem_filter.mp hA
          apply Finset.mem_filter.mpr
          constructor
          · rw [heq]
            exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨A, hAH, rfl⟩))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hxA)))
        · obtain ⟨A, hA, hAY⟩ := Finset.mem_image.mp hY
          change A ∪ D = Y at hAY
          subst Y
          obtain ⟨hAH, hxA⟩ := Finset.mem_filter.mp (hZX hA)
          apply Finset.mem_filter.mpr
          constructor
          · rw [heq]
            exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨A, hAH, rfl⟩))
          · exact Finset.mem_union.mpr (Or.inl hxA)
    have hdisj : Disjoint (X.image (fun A => A ∪ D ∪ {b})) (Z.image (fun A => A ∪ D)) := by
      apply Finset.disjoint_left.mpr
      intro Y hY₁ hY₂
      obtain ⟨A, hA, hAY⟩ := Finset.mem_image.mp hY₁
      obtain ⟨B, hB, hBY⟩ := Finset.mem_image.mp hY₂
      change A ∪ D ∪ {b} = Y at hAY
      change B ∪ D = Y at hBY
      have hbB : b ∉ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2
      have hbBD : b ∈ B ∪ D := by
        rw [hBY, ← hAY]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr rfl))
      exact hbB ((Finset.mem_union.mp hbBD).resolve_right hbD)
    change (P.filter fun A => x ∈ A).card = X.card + Z.card
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, Finset.card_image_of_injOn hinjZ]

theorem collision_free_projection_loss_requires_excess_boundary_deficit (H C P : Finset (Finset α)) (D U Q : Finset α) (b x : α) (hc : UC H) (hbD : b ∉ D) (hxD : x ∉ D) (hxb : x ≠ b) (hP : ∀ Y, Y ∈ P ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))) (hwin : Abundant H x) (hloss : ¬ Abundant P x) (hnocollision : ¬ ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) : 2 * freq H x - H.card < (H.filter fun A => b ∉ A).card - 2 * freq (H.filter fun A => b ∉ A) x := by
    obtain ⟨hoff, hon⟩ := collision_free_losing_projection_requires_both_boundary_traces H C P D U Q b x hc hxD hxb hP hwin hloss hnocollision
    obtain ⟨heq, hfreq⟩ := mixed_boundary_projection_exact_winner_frequency H C P D U Q b x hc hbD hxD hxb hP hoff hon hnocollision
    let I := H.image (fun A => A ∪ D)
    let J := (H.filter fun A => b ∉ A).image (fun A => A ∪ D ∪ {b})
    have hsub : P ⊆ I ∪ J := by
      intro Y hY
      rw [heq] at hY
      rcases Finset.mem_union.mp hY with hY | hY
      · exact Finset.mem_union.mpr (Or.inl hY)
      · obtain ⟨A, hA, hAY⟩ := Finset.mem_image.mp hY
        change A ∪ D ∪ {b} = Y at hAY
        by_cases hbA : b ∈ A
        · have hred : A ∪ D ∪ {b} = A ∪ D := by
            apply Finset.ext
            intro y
            by_cases hy : y = b
            · subst y
              simp [hbA]
            · simp [hy]
          rw [hred] at hAY
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨A, hA, hAY⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨A, Finset.mem_filter.mpr ⟨hA, hbA⟩, hAY⟩))
    have hI : I.card ≤ H.card := Finset.card_image_le
    have hJ : J.card ≤ (H.filter fun A => b ∉ A).card := Finset.card_image_le
    have hcard : P.card ≤ H.card + (H.filter fun A => b ∉ A).card := by
      calc
        P.card ≤ (I ∪ J).card := Finset.card_le_card hsub
        _ ≤ I.card + J.card := Finset.card_union_le I J
        _ ≤ H.card + (H.filter fun A => b ∉ A).card := Nat.add_le_add hI hJ
    unfold Abundant at hwin hloss
    rw [hfreq] at hloss
    omega

theorem collision_free_loss_bounds_boundary_saturable_off_sets (H C P : Finset (Finset α)) (D U Q : Finset α) (b x : α) (hc : UC H) (hbD : b ∉ D) (hxD : x ∉ D) (hxb : x ≠ b) (hP : ∀ Y, Y ∈ P ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))) (hwin : Abundant H x) (hloss : ¬ Abundant P x) (hnocollision : ¬ ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) : (2 * freq H x - H.card) + (H.filter fun A => b ∉ A ∧ x ∉ A ∧ A ∪ D ∪ {b} ∈ H).card < (H.filter fun A => b ∉ A).card - 2 * freq (H.filter fun A => b ∉ A) x := by
    obtain ⟨hoff, hon⟩ := collision_free_losing_projection_requires_both_boundary_traces H C P D U Q b x hc hxD hxb hP hwin hloss hnocollision
    obtain ⟨heq, hfreq⟩ := mixed_boundary_projection_exact_winner_frequency H C P D U Q b x hc hbD hxD hxb hP hoff hon hnocollision
    let O := H.filter fun A => b ∉ A
    let K := O.filter fun A => A ∪ D ∪ {b} ∉ H
    let I := H.image (fun A => A ∪ D)
    let J := K.image (fun A => A ∪ D ∪ {b})
    have hsub : P ⊆ I ∪ J := by
      intro Y hY
      rw [heq] at hY
      rcases Finset.mem_union.mp hY with hY | hY
      · exact Finset.mem_union.mpr (Or.inl hY)
      · obtain ⟨A, hA, hAY⟩ := Finset.mem_image.mp hY
        change A ∪ D ∪ {b} = Y at hAY
        by_cases hbA : b ∈ A
        · have hred : A ∪ D ∪ {b} = A ∪ D := by
            apply Finset.ext
            intro y
            by_cases hy : y = b
            · subst y
              simp [hbA]
            · simp [hy]
          rw [hred] at hAY
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨A, hA, hAY⟩))
        · by_cases hsat : A ∪ D ∪ {b} ∈ H
          · have hred : (A ∪ D ∪ {b}) ∪ D = A ∪ D ∪ {b} := by
              apply Finset.ext
              intro y
              by_cases hy : y ∈ D
              · simp [hy]
              · simp [hy]
            exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨A ∪ D ∪ {b}, hsat, hred.trans hAY⟩))
          · have hAK : A ∈ K := by
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hA, hbA⟩, hsat⟩
            exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨A, hAK, hAY⟩))
    have hI : I.card ≤ H.card := Finset.card_image_le
    have hJ : J.card ≤ K.card := Finset.card_image_le
    have hcard : P.card ≤ H.card + K.card := by
      calc
        P.card ≤ (I ∪ J).card := Finset.card_le_card hsub
        _ ≤ I.card + J.card := Finset.card_union_le I J
        _ ≤ H.card + K.card := Nat.add_le_add hI hJ
    have hcharge : (H.filter fun A => b ∉ A ∧ x ∉ A ∧ A ∪ D ∪ {b} ∈ H) ⊆ (O.filter fun A => A ∪ D ∪ {b} ∈ H) := by
      intro A hA
      obtain ⟨hAH, hbA, hxA, hsat⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hAH, hbA⟩, hsat⟩
    have hpart : (O.filter fun A => A ∪ D ∪ {b} ∈ H).card + K.card = O.card := by
      exact Finset.card_filter_add_card_filter_not (s := O) (fun A => A ∪ D ∪ {b} ∈ H)
    have hbudget : (H.filter fun A => b ∉ A ∧ x ∉ A ∧ A ∪ D ∪ {b} ∈ H).card + K.card ≤ (H.filter fun A => b ∉ A).card := by
      calc
        _ ≤ (O.filter fun A => A ∪ D ∪ {b} ∈ H).card + K.card := Nat.add_le_add_right (Finset.card_le_card hcharge) K.card
        _ = O.card := hpart
    unfold Abundant at hwin hloss
    rw [hfreq] at hloss
    omega

theorem collision_free_loss_bounds_boundary_generator_cone (H C P : Finset (Finset α)) (D U Q G : Finset α) (b x : α) (hc : UC H) (hbD : b ∉ D) (hxD : x ∉ D) (hxb : x ≠ b) (hP : ∀ Y, Y ∈ P ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))) (hwin : Abundant H x) (hloss : ¬ Abundant P x) (hnocollision : ¬ ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) (hG : G ∈ H) (hbG : b ∈ G) (hDG : D ⊆ G) : (2 * freq H x - H.card) + (H.filter fun A => b ∉ A ∧ G \ (D ∪ {b}) ⊆ A).card < (H.filter fun A => b ∉ A).card - 2 * freq (H.filter fun A => b ∉ A) x := by
    have hbound := collision_free_loss_bounds_boundary_saturable_off_sets H C P D U Q b x hc hbD hxD hxb hP hwin hloss hnocollision
    have hsub : (H.filter fun A => b ∉ A ∧ G \ (D ∪ {b}) ⊆ A) ⊆ (H.filter fun A => b ∉ A ∧ x ∉ A ∧ A ∪ D ∪ {b} ∈ H) := by
      intro A hA
      obtain ⟨hAH, hbA, hcone⟩ := Finset.mem_filter.mp hA
      have hAG : A ∪ G ∈ H := hc A hAH G hG
      have hdiff : (A ∪ G) \ A ⊆ D ∪ {b} := by
        intro y hy
        obtain ⟨hyAG, hyA⟩ := Finset.mem_sdiff.mp hy
        have hyG : y ∈ G := (Finset.mem_union.mp hyAG).resolve_left hyA
        by_contra hyD
        exact hyA (hcone (Finset.mem_sdiff.mpr ⟨hyG, hyD⟩))
      have hstrict : A ⊂ A ∪ G := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro y hy
          exact Finset.mem_union.mpr (Or.inl hy)
        · intro heq
          apply hbA
          rw [heq]
          exact Finset.mem_union.mpr (Or.inr hbG)
      have hxA : x ∉ A := by
        intro hxA
        exact hnocollision ⟨A, hAH, A ∪ G, hAG, hxA, hstrict, hdiff⟩
      have heq : A ∪ D ∪ {b} = A ∪ G := by
        rw [Finset.union_assoc]
        apply Finset.Subset.antisymm
        · intro y hy
          rcases Finset.mem_union.mp hy with hyA | hyD
          · exact Finset.mem_union.mpr (Or.inl hyA)
          · apply Finset.mem_union.mpr
            right
            rcases Finset.mem_union.mp hyD with hyD | hyb
            · exact hDG hyD
            · have hyb' : y = b := Finset.mem_singleton.mp hyb
              rw [hyb']
              exact hbG
        · intro y hy
          apply Finset.mem_union.mpr
          by_cases hyA : y ∈ A
          · exact Or.inl hyA
          · exact Or.inr (hdiff (Finset.mem_sdiff.mpr ⟨hy, hyA⟩))
      have hsat : A ∪ D ∪ {b} ∈ H := by
        rw [heq]
        exact hAG
      exact Finset.mem_filter.mpr ⟨hAH, hbA, hxA, hsat⟩
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (Finset.card_le_card hsub)) hbound

theorem collision_free_loss_bounds_union_of_boundary_generator_cones (H C P S : Finset (Finset α)) (D U Q : Finset α) (b x : α) (hc : UC H) (hbD : b ∉ D) (hxD : x ∉ D) (hxb : x ≠ b) (hP : ∀ Y, Y ∈ P ↔ ∃ R ⊆ C, R.biUnion id ∩ U = Q ∧ ∃ A ∈ H, Y = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))) (hwin : Abundant H x) (hloss : ¬ Abundant P x) (hnocollision : ¬ ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) (hS : S ⊆ H) (hancestor : ∀ G ∈ S, b ∈ G → D ⊆ G) : (2 * freq H x - H.card) + (H.filter fun A => b ∉ A ∧ ∃ G ∈ S, b ∈ G ∧ G \ (D ∪ {b}) ⊆ A).card < (H.filter fun A => b ∉ A).card - 2 * freq (H.filter fun A => b ∉ A) x := by
    have hbound := collision_free_loss_bounds_boundary_saturable_off_sets H C P D U Q b x hc hbD hxD hxb hP hwin hloss hnocollision
    have hsub : (H.filter fun A => b ∉ A ∧ ∃ G ∈ S, b ∈ G ∧ G \ (D ∪ {b}) ⊆ A) ⊆ (H.filter fun A => b ∉ A ∧ x ∉ A ∧ A ∪ D ∪ {b} ∈ H) := by
      intro A hA
      obtain ⟨hAH, hbA, G, hGS, hbG, hcone⟩ := Finset.mem_filter.mp hA
      have hG : G ∈ H := hS hGS
      have hDG : D ⊆ G := hancestor G hGS hbG
      have hAG : A ∪ G ∈ H := hc A hAH G hG
      have hdiff : (A ∪ G) \ A ⊆ D ∪ {b} := by
        intro y hy
        obtain ⟨hyAG, hyA⟩ := Finset.mem_sdiff.mp hy
        have hyG : y ∈ G := (Finset.mem_union.mp hyAG).resolve_left hyA
        by_contra hyD
        exact hyA (hcone (Finset.mem_sdiff.mpr ⟨hyG, hyD⟩))
      have hstrict : A ⊂ A ∪ G := by
        apply Finset.ssubset_iff_subset_ne.mpr
        constructor
        · intro y hy
          exact Finset.mem_union.mpr (Or.inl hy)
        · intro heq
          apply hbA
          rw [heq]
          exact Finset.mem_union.mpr (Or.inr hbG)
      have hxA : x ∉ A := by
        intro hxA
        exact hnocollision ⟨A, hAH, A ∪ G, hAG, hxA, hstrict, hdiff⟩
      have heq : A ∪ D ∪ {b} = A ∪ G := by
        rw [Finset.union_assoc]
        apply Finset.Subset.antisymm
        · intro y hy
          rcases Finset.mem_union.mp hy with hyA | hyD
          · exact Finset.mem_union.mpr (Or.inl hyA)
          · apply Finset.mem_union.mpr
            right
            rcases Finset.mem_union.mp hyD with hyD | hyb
            · exact hDG hyD
            · have hyb' : y = b := Finset.mem_singleton.mp hyb
              rw [hyb']
              exact hbG
        · intro y hy
          apply Finset.mem_union.mpr
          by_cases hyA : y ∈ A
          · exact Or.inl hyA
          · exact Or.inr (hdiff (Finset.mem_sdiff.mpr ⟨hy, hyA⟩))
      have hsat : A ∪ D ∪ {b} ∈ H := by
        rw [heq]
        exact hAG
      exact Finset.mem_filter.mpr ⟨hAH, hbA, hxA, hsat⟩
    exact lt_of_le_of_lt (Nat.add_le_add (Nat.le_refl _) (Finset.card_le_card hsub)) hbound

theorem nonempty_boundary_cone_forces_winner_support_containment (H : Finset (Finset α)) (D : Finset α) (b x : α) (hc : UC H) (hnocollision : ¬ ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) (hcone : ∃ A ∈ H, b ∉ A ∧ ∃ G ∈ H, b ∈ G ∧ G \ (D ∪ {b}) ⊆ A) : ∀ B ∈ H, x ∈ B → b ∈ B := by
    obtain ⟨A, hA, hbA, G, hG, hbG, hres⟩ := hcone
    intro B hB hxB
    by_contra hbB
    have hAB : A ∪ B ∈ H := hc A hA B hB
    have hABG : (A ∪ B) ∪ G ∈ H := hc (A ∪ B) hAB G hG
    have hxAB : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hxB)
    have hbAB : b ∉ A ∪ B := by
      intro h
      exact (Finset.mem_union.mp h).elim hbA hbB
    have hstrict : A ∪ B ⊂ (A ∪ B) ∪ G := by
      apply (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
      exact ⟨b, Finset.mem_union.mpr (Or.inr hbG), hbAB⟩
    have hdiff : ((A ∪ B) ∪ G) \ (A ∪ B) ⊆ D ∪ {b} := by
      intro y hy
      obtain ⟨hyABG, hyAB⟩ := Finset.mem_sdiff.mp hy
      have hyG : y ∈ G := (Finset.mem_union.mp hyABG).resolve_left hyAB
      by_contra hyD
      have hyA : y ∈ A := hres (Finset.mem_sdiff.mpr ⟨hyG, hyD⟩)
      exact hyAB (Finset.mem_union.mpr (Or.inl hyA))
    exact hnocollision ⟨A ∪ B, hAB, (A ∪ B) ∪ G, hABG, hxAB, hstrict, hdiff⟩

theorem collision_free_retained_winner_excludes_boundary_cones (F H C L : Finset (Finset α)) (D U : Finset α) (b x : α) (hc : UC H) (hL : L ⊆ F) (hH : H = F \ L) (hbU : b ∉ U) (hbD : b ∉ D) (hsep : ∀ A ∈ H, Disjoint A U) (hDU : Disjoint D U) (hancestor : ∀ A ∈ H, b ∈ A → D ⊆ A) (hbij : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) {p | p.1.Nonempty ∧ ∃ R ⊆ C, R.biUnion id ∩ U = p.1 ∧ ∃ A ∈ H, p.2 = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))} (↑L : Set (Finset α))) (hnowin : ¬ Winner F) (hwin : Abundant H x) (hnocollision : ¬ ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) : (∃ B ∈ H, x ∈ B ∧ b ∉ B) ∧ ∀ G ∈ H, b ∈ G → ∀ A ∈ H, b ∉ A → ¬ G \ (D ∪ {b}) ⊆ A := by
    have hoff : ∃ B ∈ H, x ∈ B ∧ b ∉ B := by
      by_contra hnone
      have hsub : (H.filter fun A => x ∈ A) ⊆ (H.filter fun A => b ∈ A) := by
        intro A hA
        obtain ⟨hAH, hxA⟩ := Finset.mem_filter.mp hA
        refine Finset.mem_filter.mpr ⟨hAH, ?_⟩
        by_contra hbA
        exact hnone ⟨A, hAH, hxA, hbA⟩
      have hfreq : freq H x ≤ freq H b := Finset.card_le_card hsub
      have hwinH : Abundant H b := by
        unfold Abundant at hwin ⊢
        omega
      have hwinL : Abundant L b :=
        boundary_abundance_on_lost_family H C L D U b hbU hbD hsep hDU hancestor hbij hwinH
      have hcard : H.card + L.card = F.card := by
        rw [hH]
        exact Finset.card_sdiff_add_card_eq_card hL
      have hfilter : (H.filter fun A => b ∈ A) =
          (F.filter fun A => b ∈ A) \ (L.filter fun A => b ∈ A) := by
        rw [hH]
        ext A
        simp only [Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hAF, hAL⟩, hbA⟩
          exact ⟨⟨hAF, hbA⟩, fun h => hAL h.1⟩
        · rintro ⟨⟨hAF, hbA⟩, hn⟩
          exact ⟨⟨hAF, fun hAL => hn ⟨hAL, hbA⟩⟩, hbA⟩
      have hsum : freq H b + freq L b = freq F b := by
        unfold freq
        rw [hfilter]
        exact Finset.card_sdiff_add_card_eq_card
          (Finset.filter_subset_filter (fun A => b ∈ A) hL)
      apply hnowin
      refine ⟨b, ?_⟩
      unfold Abundant at hwinH hwinL ⊢
      omega
    refine ⟨hoff, ?_⟩
    intro G hG hbG A hA hbA hres
    have hcone : ∃ Y ∈ H, b ∉ Y ∧ ∃ Z ∈ H, b ∈ Z ∧ Z \ (D ∪ {b}) ⊆ Y :=
      ⟨A, hA, hbA, G, hG, hbG, hres⟩
    have hcontain := nonempty_boundary_cone_forces_winner_support_containment H D b x hc hnocollision hcone
    obtain ⟨B, hB, hxB, hbB⟩ := hoff
    exact hbB (hcontain B hB hxB)

theorem empty_boundary_cones_force_private_residual_support (H : Finset (Finset α)) (D : Finset α) (b : α) (hc : UC H) (hoff : ∃ A ∈ H, b ∉ A) (hempty : ∀ G ∈ H, b ∈ G → ∀ A ∈ H, b ∉ A → ¬ G \ (D ∪ {b}) ⊆ A) : ∀ G ∈ H, b ∈ G → ∃ y ∈ G \ (D ∪ {b}), ∀ A ∈ H, y ∈ A → b ∈ A := by
    obtain ⟨B, hB, hbB⟩ := hoff
    have hclosed : ∀ S : Finset (Finset α), S ⊆ H → S.biUnion id ∪ B ∈ H := by
      intro S
      refine Finset.induction_on S ?_ ?_
      · intro hS
        rw [Finset.biUnion_empty, Finset.empty_union]
        exact hB
      · intro A R hAR ih hS
        have hA : A ∈ H := hS (Finset.mem_insert_self A R)
        have hR : R ⊆ H := by
          intro X hX
          exact hS (Finset.mem_insert_of_mem hX)
        rw [Finset.biUnion_insert, Finset.union_assoc]
        exact hc A hA (R.biUnion id ∪ B) (ih hR)
    have hsub : (H.filter fun A => b ∉ A) ⊆ H := Finset.filter_subset _ _
    have hM : (H.filter fun A => b ∉ A).biUnion id ∪ B ∈ H :=
      hclosed _ hsub
    have hbM : b ∉ (H.filter fun A => b ∉ A).biUnion id ∪ B := by
      intro hb
      rcases Finset.mem_union.mp hb with hu | hu
      · obtain ⟨A, hA, hbA⟩ := Finset.mem_biUnion.mp hu
        exact (Finset.mem_filter.mp hA).2 hbA
      · exact hbB hu
    intro G hG hbG
    obtain ⟨y, hyG, hyM⟩ := Finset.not_subset.mp (hempty G hG hbG _ hM hbM)
    refine ⟨y, hyG, ?_⟩
    intro A hA hyA
    by_contra hbA
    have hAS : A ∈ H.filter fun X => b ∉ X := Finset.mem_filter.mpr ⟨hA, hbA⟩
    apply hyM
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨A, hAS, hyA⟩))

theorem collision_free_retained_winner_forces_private_boundary_cover (F H C L : Finset (Finset α)) (D U : Finset α) (b x : α) (hc : UC H) (hL : L ⊆ F) (hH : H = F \ L) (hbU : b ∉ U) (hbD : b ∉ D) (hsep : ∀ A ∈ H, Disjoint A U) (hDU : Disjoint D U) (hancestor : ∀ A ∈ H, b ∈ A → D ⊆ A) (hbij : Set.BijOn (fun p : Finset α × Finset α => p.1 ∪ p.2) {p | p.1.Nonempty ∧ ∃ R ⊆ C, R.biUnion id ∩ U = p.1 ∧ ∃ A ∈ H, p.2 = A ∪ D ∪ (R.biUnion id ∩ ({b} : Finset α))} (↑L : Set (Finset α))) (hnowin : ¬ Winner F) (hwin : Abundant H x) (hnocollision : ¬ ∃ A ∈ H, ∃ A' ∈ H, x ∈ A ∧ A ⊂ A' ∧ A' \ A ⊆ D ∪ {b}) : ∃ W ⊆ H.biUnion id, Disjoint W (D ∪ U ∪ {b, x}) ∧ ∀ A ∈ H, (b ∈ A ↔ (A ∩ W).Nonempty) := by
    classical
    obtain ⟨⟨B, hB, hxB, hbB⟩, hempty⟩ :=
      collision_free_retained_winner_excludes_boundary_cones F H C L D U b x hc hL hH hbU hbD hsep hDU hancestor hbij hnowin hwin hnocollision
    have hprivate := empty_boundary_cones_force_private_residual_support H D b hc ⟨B, hB, hbB⟩ hempty
    let W := (H.biUnion id).filter (fun y => y ∉ D ∪ {b} ∧ ∀ A ∈ H, y ∈ A → b ∈ A)
    refine ⟨W, Finset.filter_subset _ _, ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro y hyW hy
      obtain ⟨hyH, hyDb, hpriv⟩ := Finset.mem_filter.mp hyW
      obtain ⟨G, hG, hyG⟩ := Finset.mem_biUnion.mp hyH
      rcases Finset.mem_union.mp hy with hyDU | hybx
      · rcases Finset.mem_union.mp hyDU with hyD | hyU
        · exact hyDb (Finset.mem_union.mpr (Or.inl hyD))
        · exact Finset.disjoint_left.mp (hsep G hG) hyG hyU
      · rcases Finset.mem_insert.mp hybx with hyb | hyx
        · exact hyDb (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr hyb)))
        · have heq : y = x := Finset.mem_singleton.mp hyx
          have hyB : y ∈ B := by
            rw [heq]
            exact hxB
          exact hbB (hpriv B hB hyB)
    · intro A hA
      constructor
      · intro hbA
        obtain ⟨y, hy, hpriv⟩ := hprivate A hA hbA
        obtain ⟨hyA, hyDb⟩ := Finset.mem_sdiff.mp hy
        have hyH : y ∈ H.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hyA⟩
        have hyW : y ∈ W := Finset.mem_filter.mpr ⟨hyH, hyDb, hpriv⟩
        exact ⟨y, Finset.mem_inter.mpr ⟨hyA, hyW⟩⟩
      · rintro ⟨y, hy⟩
        obtain ⟨hyA, hyW⟩ := Finset.mem_inter.mp hy
        exact (Finset.mem_filter.mp hyW).2.2 A hA hyA

theorem private_boundary_cover_has_irredundant_generator_subcover (H S : Finset (Finset α)) (W : Finset α) (b : α) (hS : S ⊆ H) (hgen : ∀ A, A ∈ H ↔ ∃ R ⊆ S, R.biUnion id = A) (hW : W ⊆ H.biUnion id) (hcover : ∀ A ∈ H, b ∈ A ↔ (A ∩ W).Nonempty) : ∃ V ⊆ W, (∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) ∧ ∀ y ∈ V, ∃ G ∈ S, b ∈ G ∧ G ∩ V = {y} := by
    classical
    let covers : Finset α → Prop := fun V => ∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty
    have hex : ∃ n : ℕ, ∃ V ⊆ W, V.card = n ∧ covers V := by
      exact ⟨W.card, W, Finset.Subset.refl W, rfl, hcover⟩
    obtain ⟨V, hVW, hcard, hV⟩ := Nat.find_spec hex
    refine ⟨V, hVW, hV, ?_⟩
    intro y hyV
    by_contra hbad
    have herase : covers (V.erase y) := by
      intro A hA
      constructor
      · intro hbA
        obtain ⟨R, hRS, hRA⟩ := (hgen A).mp hA
        have hbR : b ∈ R.biUnion id := by
          rw [hRA]
          exact hbA
        obtain ⟨G, hGR, hbG⟩ := Finset.mem_biUnion.mp hbR
        change b ∈ G at hbG
        have hGS := hRS hGR
        have hGA : G ⊆ A := by
          rw [← hRA]
          intro z hz
          exact Finset.mem_biUnion.mpr ⟨G, hGR, hz⟩
        by_contra hempty
        have honly : ∀ z ∈ G ∩ V, z = y := by
          intro z hz
          obtain ⟨hzG, hzV⟩ := Finset.mem_inter.mp hz
          by_contra hne
          exact hempty ⟨z, Finset.mem_inter.mpr ⟨hGA hzG, Finset.mem_erase.mpr ⟨hne, hzV⟩⟩⟩
        obtain ⟨z, hz⟩ := (hV G (hS hGS)).mp hbG
        have hyGV : y ∈ G ∩ V := by
          rw [← honly z hz]
          exact hz
        have heq : G ∩ V = {y} := by
          apply Finset.ext
          intro t
          constructor
          · intro ht
            exact Finset.mem_singleton.mpr (honly t ht)
          · intro ht
            rw [Finset.mem_singleton.mp ht]
            exact hyGV
        exact hbad ⟨G, hGS, hbG, heq⟩
      · rintro ⟨z, hz⟩
        obtain ⟨hzA, hzE⟩ := Finset.mem_inter.mp hz
        exact (hV A hA).mpr ⟨z, Finset.mem_inter.mpr ⟨hzA, (Finset.mem_erase.mp hzE).2⟩⟩
    have hEW : V.erase y ⊆ W := by
      intro z hz
      exact hVW (Finset.mem_erase.mp hz).2
    have hmin : Nat.find hex ≤ (V.erase y).card :=
      Nat.find_min' hex ⟨V.erase y, hEW, rfl, herase⟩
    have hlt := Finset.card_erase_lt_of_mem hyV
    omega

theorem irredundant_boundary_cover_embeds_boolean_cube (H S : Finset (Finset α)) (V : Finset α) (b : α) (hc : UC H) (hS : S ⊆ H) (hempty : (∅ : Finset α) ∈ H) (hwitness : ∀ y ∈ V, ∃ G ∈ S, b ∈ G ∧ G ∩ V = {y}) : ∃ f : Finset α → Finset α, (∀ A ⊆ V, f A ∈ H ∧ f A ∩ V = A ∧ (b ∈ f A ↔ A.Nonempty)) ∧ (∀ A ⊆ V, ∀ B ⊆ V, f (A ∪ B) = f A ∪ f B) ∧ (∀ y ∈ V, f {y} ∈ S) := by
    classical
    have hex : ∀ y : α, ∃ G : Finset α, y ∈ V → G ∈ S ∧ b ∈ G ∧ G ∩ V = {y} := by
      intro y
      by_cases hy : y ∈ V
      · obtain ⟨G, hG, hbG, htrace⟩ := hwitness y hy
        exact ⟨G, fun _ => ⟨hG, hbG, htrace⟩⟩
      · exact ⟨∅, fun h => (hy h).elim⟩
    let g : α → Finset α := fun y => Classical.choose (hex y)
    have hg : ∀ y ∈ V, g y ∈ S ∧ b ∈ g y ∧ g y ∩ V = {y} := by
      intro y hy
      exact Classical.choose_spec (hex y) hy
    have hsingle : ∀ y : α, ({y} : Finset α).biUnion g = g y := by
      intro y
      apply Finset.ext
      intro z
      simp [Finset.mem_biUnion]
    have hmem : ∀ A : Finset α, A ⊆ V → A.biUnion g ∈ H := by
      intro A
      refine Finset.induction_on (motive := fun B => B ⊆ V → B.biUnion g ∈ H) A ?_ ?_
      · intro _
        have he : (∅ : Finset α).biUnion g = ∅ := by
          apply Finset.ext
          intro z
          simp [Finset.mem_biUnion]
        rw [he]
        exact hempty
      · intro y B _ ih hsub
        have hy : y ∈ V := hsub (Finset.mem_insert_self y B)
        have hBV : B ⊆ V := by
          intro z hz
          exact hsub (Finset.mem_insert_of_mem hz)
        have he : insert y B = ({y} : Finset α) ∪ B := by
          apply Finset.ext
          intro z
          simp
        rw [he, Finset.union_biUnion, hsingle]
        exact hc (g y) (hS (hg y hy).1) (B.biUnion g) (ih hBV)
    refine ⟨fun A => A.biUnion g, ?_, ?_, ?_⟩
    · intro A hAV
      refine ⟨hmem A hAV, ?_, ?_⟩
      · apply Finset.ext
        intro z
        constructor
        · intro hz
          obtain ⟨hzU, hzV⟩ := Finset.mem_inter.mp hz
          obtain ⟨y, hyA, hzy⟩ := Finset.mem_biUnion.mp hzU
          have ht := (hg y (hAV hyA)).2.2
          have hzsingle : z ∈ ({y} : Finset α) := by
            rw [← ht]
            exact Finset.mem_inter.mpr ⟨hzy, hzV⟩
          rw [Finset.mem_singleton.mp hzsingle]
          exact hyA
        · intro hzA
          have hzV := hAV hzA
          have hz : z ∈ g z ∩ V := by
            rw [(hg z hzV).2.2]
            exact Finset.mem_singleton_self z
          exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨z, hzA, (Finset.mem_inter.mp hz).1⟩, hzV⟩
      · constructor
        · intro hb
          obtain ⟨y, hyA, _⟩ := Finset.mem_biUnion.mp hb
          exact ⟨y, hyA⟩
        · rintro ⟨y, hyA⟩
          exact Finset.mem_biUnion.mpr ⟨y, hyA, (hg y (hAV hyA)).2.1⟩
    · intro A _ B _
      exact Finset.union_biUnion
    · intro y hy
      change ({y} : Finset α).biUnion g ∈ S
      rw [hsingle]
      exact (hg y hy).1

theorem translated_boundary_cube_trace_product_inclusion (H : Finset (Finset α)) (V Q : Finset α) (b : α) (f : Finset α → Finset α) (hc : UC H) (hcover : ∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hQ : ∀ I ⊆ V, f I ⊆ Q) : ((((H.image (fun A => A ∩ V)).erase ∅).product ((H.filter fun A => b ∉ A).image (fun A => A \ Q)))) ⊆ (H.filter fun A => b ∈ A).image (fun A => (A ∩ V, A \ Q)) := by
    rintro ⟨I, R⟩ hp
    obtain ⟨hi, hr⟩ := Finset.mem_product.mp hp
    change I ∈ (H.image (fun A => A ∩ V)).erase ∅ at hi
    change R ∈ (H.filter fun A => b ∉ A).image (fun A => A \ Q) at hr
    obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
    obtain ⟨B, _, hB⟩ := Finset.mem_image.mp him
    obtain ⟨A, hAf, hR⟩ := Finset.mem_image.mp hr
    obtain ⟨hA, hbA⟩ := Finset.mem_filter.mp hAf
    have hIV : I ⊆ V := by
      intro z hz
      rw [← hB] at hz
      exact (Finset.mem_inter.mp hz).2
    obtain ⟨hf, ht, hb⟩ := hcube I hIV
    have hbI : b ∈ f I := hb.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hdis : ¬ (A ∩ V).Nonempty := by
      intro h
      exact hbA ((hcover A hA).mpr h)
    have htrace : (f I ∪ A) ∩ V = I := by
      apply Finset.ext
      intro z
      constructor
      · intro hz
        obtain ⟨hzu, hzV⟩ := Finset.mem_inter.mp hz
        rcases Finset.mem_union.mp hzu with hzf | hzA
        · rw [← ht]
          exact Finset.mem_inter.mpr ⟨hzf, hzV⟩
        · exact (hdis ⟨z, Finset.mem_inter.mpr ⟨hzA, hzV⟩⟩).elim
      · intro hz
        rw [← ht] at hz
        obtain ⟨hzf, hzV⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hzf), hzV⟩
    have hres : (f I ∪ A) \ Q = R := by
      rw [← hR]
      apply Finset.ext
      intro z
      constructor
      · intro hz
        obtain ⟨hzu, hzQ⟩ := Finset.mem_sdiff.mp hz
        rcases Finset.mem_union.mp hzu with hzf | hzA
        · exact (hzQ (hQ I hIV hzf)).elim
        · exact Finset.mem_sdiff.mpr ⟨hzA, hzQ⟩
      · intro hz
        obtain ⟨hzA, hzQ⟩ := Finset.mem_sdiff.mp hz
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hzA), hzQ⟩
    refine Finset.mem_image.mpr ⟨f I ∪ A, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hc (f I) hf A hA, Finset.mem_union.mpr (Or.inl hbI)⟩
    · change ((f I ∪ A) ∩ V, (f I ∪ A) \ Q) = (I, R)
      rw [htrace, hres]

theorem selective_erasure_freq_exact (F E : Finset (Finset α)) (x : α) (hE : E ⊆ F.filter (fun A => x ∈ A)) (hfree : ∀ A ∈ E, A.erase x ∉ F) (y : α) : freq ((F \ E) ∪ E.image (fun A => A.erase x)) y + (if y = x then E.card else 0) = freq F y := by
    have hsub : E ⊆ F := by
      intro A hA
      exact (Finset.mem_filter.mp (hE hA)).1
    have hx : ∀ A ∈ E, x ∈ A := by
      intro A hA
      exact (Finset.mem_filter.mp (hE hA)).2
    have hadd (S : Finset (Finset α)) (hd : Disjoint (F \ E) S) :
        freq ((F \ E) ∪ S) y = freq (F \ E) y + freq S y := by
      unfold freq
      rw [Finset.filter_union]
      apply Finset.card_union_of_disjoint
      apply Finset.disjoint_left.mpr
      intro A hA hB
      exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hB).1
    have hold : freq F y = freq (F \ E) y + freq E y := by
      have h := hadd E Finset.disjoint_sdiff.symm
      rw [Finset.sdiff_union_of_subset hsub] at h
      exact h
    have hd : Disjoint (F \ E) (E.image (fun A => A.erase x)) := by
      apply Finset.disjoint_left.mpr
      intro A hA hB
      obtain ⟨B, hBE, rfl⟩ := Finset.mem_image.mp hB
      exact hfree B hBE (Finset.mem_sdiff.mp hA).1
    have hpart : freq (E.image (fun A => A.erase x)) y +
        (if y = x then E.card else 0) = freq E y := by
      unfold freq
      by_cases hy : y = x
      · subst y
        have hz : (E.image (fun A => A.erase x)).filter (fun A => x ∈ A) = ∅ := by
          ext A
          constructor
          · intro hA
            obtain ⟨hB, hmem⟩ := Finset.mem_filter.mp hA
            obtain ⟨B, hBE, rfl⟩ := Finset.mem_image.mp hB
            exact False.elim ((Finset.mem_erase.mp hmem).1 rfl)
          · simp
        have hone : E.filter (fun A => x ∈ A) = E := by
          ext A
          constructor
          · intro hA
            exact (Finset.mem_filter.mp hA).1
          · intro hA
            exact Finset.mem_filter.mpr ⟨hA, hx A hA⟩
        rw [hz, hone, if_pos rfl, Finset.card_empty, Nat.zero_add]
      · have him : (E.image (fun A => A.erase x)).filter (fun A => y ∈ A) =
            (E.filter (fun A => y ∈ A)).image (fun A => A.erase x) := by
          ext A
          constructor
          · intro hA
            obtain ⟨hB, hmem⟩ := Finset.mem_filter.mp hA
            obtain ⟨B, hBE, rfl⟩ := Finset.mem_image.mp hB
            exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hBE, (Finset.mem_erase.mp hmem).2⟩, rfl⟩
          · intro hA
            obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
            obtain ⟨hBE, hmem⟩ := Finset.mem_filter.mp hB
            exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨B, hBE, rfl⟩, Finset.mem_erase.mpr ⟨hy, hmem⟩⟩
        rw [if_neg hy, Nat.add_zero, him]
        apply Finset.card_image_of_injOn
        intro A hA B hB h
        change A.erase x = B.erase x at h
        have hxA := hx A (Finset.mem_filter.mp hA).1
        have hxB := hx B (Finset.mem_filter.mp hB).1
        calc
          A = insert x (A.erase x) := (Finset.insert_erase hxA).symm
          _ = insert x (B.erase x) := by rw [h]
          _ = B := Finset.insert_erase hxB
    rw [hadd _ hd, hold, Nat.add_assoc, hpart]

theorem selective_erasure_incidence_exact (F E : Finset (Finset α)) (x : α) (hE : E ⊆ F.filter (fun A => x ∈ A)) (hfree : ∀ A ∈ E, A.erase x ∉ F) : (∑ A ∈ ((F \ E) ∪ E.image (fun A => A.erase x)), A.card) + E.card = ∑ A ∈ F, A.card := by
    have hsub : E ⊆ F := by
      intro A hA
      exact (Finset.mem_filter.mp (hE hA)).1
    have hx : ∀ A ∈ E, x ∈ A := by
      intro A hA
      exact (Finset.mem_filter.mp (hE hA)).2
    have hd : Disjoint (F \ E) (E.image (fun A => A.erase x)) := by
      apply Finset.disjoint_left.mpr
      intro A hA hB
      obtain ⟨B, hBE, rfl⟩ := Finset.mem_image.mp hB
      exact hfree B hBE (Finset.mem_sdiff.mp hA).1
    have hinj : Set.InjOn (fun A : Finset α => A.erase x) ↑E := by
      intro A hA B hB h
      change A.erase x = B.erase x at h
      calc
        A = insert x (A.erase x) := (Finset.insert_erase (hx A hA)).symm
        _ = insert x (B.erase x) := by rw [h]
        _ = B := Finset.insert_erase (hx B hB)
    have hone : (∑ _A ∈ E, (1 : ℕ)) = E.card := by
      simp
    have hpart : (∑ A ∈ E, (A.erase x).card) + E.card = ∑ A ∈ E, A.card := by
      rw [← hone, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro A hA
      exact Finset.card_erase_add_one (hx A hA)
    rw [Finset.sum_union hd, Finset.sum_image hinj, Nat.add_assoc, hpart]
    exact Finset.sum_sdiff hsub

theorem selective_erasure_preserves_small_nonempty_row (F E : Finset (Finset α)) (x : α) (hno : ∀ y : α, ({y} : Finset α) ∉ F) (T : Finset α) (hT : T ∈ F) (hne : T.Nonempty) (hsize : T.card ≤ 3) : ∃ A ∈ ((F \ E) ∪ E.image (fun A => A.erase x)), A.Nonempty ∧ A.card ≤ 3 := by
    by_cases hE : T ∈ E
    · refine ⟨T.erase x, ?_, ?_, Finset.card_erase_le.trans hsize⟩
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨T, hE, rfl⟩))
      · apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        rcases (Finset.erase_eq_empty_iff T x).mp he with h | h
        · exact (Finset.nonempty_iff_ne_empty.mp hne) h
        · rw [h] at hT
          exact hno x hT
    · exact ⟨T, Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hT, hE⟩)), hne, hsize⟩

theorem minimal_counterexample_selective_erasure_collision (F : Finset (Finset α)) (hc : UC F) (hbad : ¬ Winner F) (hsmall : ∃ T ∈ F, T.Nonempty ∧ T.card ≤ 3) (hmin : ∀ G : Finset (Finset α), UC G → (∃ T ∈ G, T.Nonempty ∧ T.card ≤ 3) → ¬ Winner G → (∑ A ∈ F, A.card) ≤ ∑ A ∈ G, A.card) (x : α) (E : Finset (Finset α)) (hne : E.Nonempty) (hE : E ⊆ F.filter (fun A => x ∈ A)) (hu : UC ((F \ E) ∪ E.image (fun A => A.erase x))) : ∃ A ∈ E, A.erase x ∈ F := by
    by_contra h
    have hfree : ∀ A ∈ E, A.erase x ∉ F := by
      intro A hA ha
      exact h ⟨A, hA, ha⟩
    have hcard := (selective_erasure_card_iff_no_collision F E x hE).mpr hfree
    have hno : ∀ y : α, ({y} : Finset α) ∉ F := by
      intro y hy
      exact hbad ⟨y, singleton_abundant F hc y hy⟩
    obtain ⟨T, hT, htne, hsize⟩ := hsmall
    have hsmall' := selective_erasure_preserves_small_nonempty_row F E x hno T hT htne hsize
    have hbad' : ¬ Winner ((F \ E) ∪ E.image (fun A => A.erase x)) := by
      rintro ⟨y, hy⟩
      apply hbad
      refine ⟨y, ?_⟩
      unfold Abundant at hy ⊢
      have hfreq := selective_erasure_freq_exact F E x hE hfree y
      omega
    have hle := hmin _ hu hsmall' hbad'
    have hinc := selective_erasure_incidence_exact F E x hE hfree
    have hpos := Finset.card_pos.mpr hne
    omega

theorem residual_fibre_translated_cube_section (H : Finset (Finset α)) (V Q r : Finset α) (b : α) (f : Finset α → Finset α) (hc : UC H) (hcover : ∀ A ∈ H, b ∈ A ↔ (A ∩ V).Nonempty) (hcube : ∀ I ⊆ V, f I ∈ H ∧ f I ∩ V = I ∧ (b ∈ f I ↔ I.Nonempty)) (hQ : ∀ I ⊆ V, f I ⊆ Q) (hr : ∃ A ∈ H, b ∉ A ∧ A \ Q = r) : ∃ A ∈ H, b ∉ A ∧ A \ Q = r ∧ ∀ I ⊆ V, I.Nonempty → A ∪ f I ∈ H ∧ b ∈ A ∪ f I ∧ (A ∪ f I) \ Q = r ∧ (A ∪ f I) ∩ V = I := by
    obtain ⟨A, hA, hbA, hAr⟩ := hr
    refine ⟨A, hA, hbA, hAr, ?_⟩
    intro I hIV hne
    obtain ⟨hf, ht, hb⟩ := hcube I hIV
    have hbI : b ∈ f I := hb.mpr hne
    have hdis : ¬ (A ∩ V).Nonempty := by
      intro h
      exact hbA ((hcover A hA).mpr h)
    refine ⟨hc A hA (f I) hf, Finset.mem_union.mpr (Or.inr hbI), ?_, ?_⟩
    · rw [← hAr]
      apply Finset.ext
      intro z
      constructor
      · intro hz
        obtain ⟨hzu, hzQ⟩ := Finset.mem_sdiff.mp hz
        rcases Finset.mem_union.mp hzu with hzA | hzf
        · exact Finset.mem_sdiff.mpr ⟨hzA, hzQ⟩
        · exact (hzQ (hQ I hIV hzf)).elim
      · intro hz
        obtain ⟨hzA, hzQ⟩ := Finset.mem_sdiff.mp hz
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hzA), hzQ⟩
    · apply Finset.ext
      intro z
      constructor
      · intro hz
        obtain ⟨hzu, hzV⟩ := Finset.mem_inter.mp hz
        rcases Finset.mem_union.mp hzu with hzA | hzf
        · exact (hdis ⟨z, Finset.mem_inter.mpr ⟨hzA, hzV⟩⟩).elim
        · rw [← ht]
          exact Finset.mem_inter.mpr ⟨hzf, hzV⟩
      · intro hz
        rw [← ht] at hz
        obtain ⟨hzf, hzV⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hzf), hzV⟩

theorem minimal_counterexample_seed_horn_collision (F : Finset (Finset α)) (hc : UC F) (hbad : ¬ Winner F) (hsmall : ∃ T ∈ F, T.Nonempty ∧ T.card ≤ 3) (hmin : ∀ G : Finset (Finset α), UC G → (∃ T ∈ G, T.Nonempty ∧ T.card ≤ 3) → ¬ Winner G → (∑ A ∈ F, A.card) ≤ ∑ A ∈ G, A.card) (x : α) (P : Finset α) (hP : P ∈ F) (hx : x ∈ P) (H : Finset (Finset α) → Prop) (hH : ∀ E, H E ↔ E ⊆ F.filter (fun A => x ∈ A) ∧ P ∈ E ∧ (∀ B ∈ E, ∀ A ∈ F, x ∈ A → A ⊆ B → A ∈ E) ∧ (∀ A ∈ E, ∀ B ∈ F, (B ∈ E ∨ x ∉ B) → (A ∪ B).erase x ∉ F → A ∪ B ∈ E)) [DecidablePred (fun A => ∀ E, H E → A ∈ E)] : ∃ A ∈ F, x ∈ A ∧ A.erase x ∈ F ∧ ∀ E, H E → A ∈ E := by
    let D := (F.filter (fun A => x ∈ A)).filter (fun A => ∀ E, H E → A ∈ E)
    have hD : H D := seed_horn_closure_closed F x P hP hx H hH hc
    obtain ⟨hsub, hseed, hdown, hforce⟩ := (hH D).mp hD
    have hne : D.Nonempty := ⟨P, hseed⟩
    have hu := selective_erasure_uc_of_horn F D x hc hsub hdown hforce
    obtain ⟨A, hA, hpair⟩ := minimal_counterexample_selective_erasure_collision F hc hbad hsmall hmin x D hne hsub hu
    obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp (hsub hA)
    have hall : ∀ E, H E → A ∈ E := (Finset.mem_filter.mp hA).2
    exact ⟨A, hAF, hxA, hpair, hall⟩

theorem deficient_residual_fibre_has_simultaneous_strict_extensions (H : Finset (Finset α)) (Q r : Finset α) (b : α) (hc : UC H) (hdef : (H.filter (fun A => b ∈ A ∧ A \ Q = r)).card < (H.filter (fun A => b ∉ A ∧ A \ Q = r)).card) : ∃ A ∈ H, b ∉ A ∧ A \ Q = r ∧ ∀ W ∈ H, b ∈ W → W ⊆ Q → ∃ B ∈ H, b ∉ B ∧ B \ Q = r ∧ A ⊂ B ∧ B \ A ⊆ W := by
    classical
    let S := H.filter (fun A => b ∉ A ∧ A \ Q = r)
    let T := H.filter (fun A => b ∈ A ∧ A \ Q = r)
    have htrace : ∀ A B : Finset α, A \ Q = r → A ⊆ B → B \ A ⊆ Q → B \ Q = r := by
      intro A B hA hAB hd
      rw [← hA]
      apply Finset.Subset.antisymm
      · intro z hz
        obtain ⟨hzB, hzQ⟩ := Finset.mem_sdiff.mp hz
        refine Finset.mem_sdiff.mpr ⟨?_, hzQ⟩
        by_contra hzA
        exact hzQ (hd (Finset.mem_sdiff.mpr ⟨hzB, hzA⟩))
      · intro z hz
        obtain ⟨hzA, hzQ⟩ := Finset.mem_sdiff.mp hz
        exact Finset.mem_sdiff.mpr ⟨hAB hzA, hzQ⟩
    by_contra hn
    have hex : ∀ A : Finset α, ∃ Y : Finset α, A ∈ S → Y ∈ T ∧ A ⊆ Y ∧ ∀ C ∈ S, C ⊆ Y → C ⊆ A := by
      intro A
      by_cases hAS : A ∈ S
      · obtain ⟨hA, hbA, hrA⟩ := Finset.mem_filter.mp hAS
        have hw : ∃ W ∈ H, b ∈ W ∧ W ⊆ Q ∧ ¬ ∃ B ∈ H, b ∉ B ∧ B \ Q = r ∧ A ⊂ B ∧ B \ A ⊆ W := by
          by_contra hnone
          apply hn
          refine ⟨A, hA, hbA, hrA, ?_⟩
          intro W hW hbW hWQ
          by_contra hno
          exact hnone ⟨W, hW, hbW, hWQ, hno⟩
        obtain ⟨W, hW, hbW, hWQ, hmax⟩ := hw
        have hAY : A ⊆ A ∪ W := by
          intro z hz
          exact Finset.mem_union.mpr (Or.inl hz)
        have hdY : (A ∪ W) \ A ⊆ W := by
          intro z hz
          obtain ⟨hzu, hza⟩ := Finset.mem_sdiff.mp hz
          exact (Finset.mem_union.mp hzu).resolve_left hza
        refine ⟨A ∪ W, ?_⟩
        intro _
        refine ⟨Finset.mem_filter.mpr ⟨hc A hA W hW, Finset.mem_union.mpr (Or.inr hbW), htrace A (A ∪ W) hrA hAY (fun _ hz => hWQ (hdY hz))⟩, hAY, ?_⟩
        intro C hCS hCY
        obtain ⟨hC, hbC, _⟩ := Finset.mem_filter.mp hCS
        have hAU : A ⊆ A ∪ C := by
          intro z hz
          exact Finset.mem_union.mpr (Or.inl hz)
        have hUY : A ∪ C ⊆ A ∪ W := Finset.union_subset hAY hCY
        have hdU : (A ∪ C) \ A ⊆ W := by
          intro z hz
          obtain ⟨hzu, hza⟩ := Finset.mem_sdiff.mp hz
          exact hdY (Finset.mem_sdiff.mpr ⟨hUY hzu, hza⟩)
        have heq : A = A ∪ C := by
          by_contra hne
          apply hmax
          refine ⟨A ∪ C, hc A hA C hC, ?_, htrace A (A ∪ C) hrA hAU (fun _ hz => hWQ (hdU hz)), Finset.ssubset_iff_subset_ne.mpr ⟨hAU, hne⟩, hdU⟩
          intro hb
          rcases Finset.mem_union.mp hb with ha | hc'
          · exact hbA ha
          · exact hbC hc'
        intro z hz
        rw [heq]
        exact Finset.mem_union.mpr (Or.inr hz)
      · exact ⟨∅, fun h => (hAS h).elim⟩
    let f : Finset α → Finset α := fun A => Classical.choose (hex A)
    have hf : ∀ A ∈ S, f A ∈ T ∧ A ⊆ f A ∧ ∀ C ∈ S, C ⊆ f A → C ⊆ A := by
      intro A hA
      exact Classical.choose_spec (hex A) hA
    have hle : S.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn f
      · intro A hA
        exact (hf A hA).1
      · intro A hA C hC heq
        apply Finset.Subset.antisymm
        · apply (hf C hC).2.2 A hA
          rw [← heq]
          exact (hf A hA).2.1
        · apply (hf A hA).2.2 C hC
          rw [heq]
          exact (hf C hC).2.1
    exact (Nat.not_le_of_lt hdef) hle

theorem triple_seed_downward_collision_normal_form (F : Finset (Finset α)) (hc : UC F) (T B A : Finset α) (x : α) (hT : T ∈ F) (ht : T.card = 3) (hx : x ∈ T) (hB : B ∈ F) (hxb : x ∉ B) (hmiss : (T ∪ B).erase x ∉ F) (hA : A ∈ F) (hxa : x ∈ A) (hsub : A ⊆ T ∪ B) (hpair : A.erase x ∈ F) : ∃ C ∈ F, x ∉ C ∧ B ⊆ C ∧ C ⊆ (T ∪ B).erase x ∧ insert x C ∈ F ∧ (T ∪ C).erase x ∉ F ∧ ((T.erase x) \ C).Nonempty ∧ (C \ B).card ≤ 1 := by
    let C := B ∪ A.erase x
    have hCF : C ∈ F := hc B hB (A.erase x) hpair
    have hxC : x ∉ C := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact hxb h
      · exact (Finset.mem_erase.mp h).1 rfl
    have hBC : B ⊆ C := by
      intro y hy
      exact Finset.mem_union.mpr (Or.inl hy)
    have hCU : C ⊆ (T ∪ B).erase x := by
      intro y hy
      have hyx : y ≠ x := by
        intro heq
        subst y
        exact hxC hy
      apply Finset.mem_erase.mpr
      refine ⟨hyx, ?_⟩
      rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.mem_union.mpr (Or.inr hy)
      · exact hsub (Finset.mem_erase.mp hy).2
    have hins : insert x C = B ∪ A := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        rcases Finset.mem_insert.mp hy with hy | hy
        · subst y
          exact Finset.mem_union.mpr (Or.inr hxa)
        · rcases Finset.mem_union.mp hy with hy | hy
          · exact Finset.mem_union.mpr (Or.inl hy)
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mp hy).2)
      · intro hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact Finset.mem_insert.mpr (Or.inr (hBC hy))
        · by_cases heq : y = x
          · exact Finset.mem_insert.mpr (Or.inl heq)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨heq, hy⟩))))
    have hpairC : insert x C ∈ F := by
      rw [hins]
      exact hc B hB A hA
    have hUnion : T ∪ C = T ∪ B := by
      apply Finset.ext
      intro y
      constructor
      · intro hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact Finset.mem_union.mpr (Or.inl hy)
        · exact (Finset.mem_erase.mp (hCU hy)).2
      · intro hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact Finset.mem_union.mpr (Or.inl hy)
        · exact Finset.mem_union.mpr (Or.inr (hBC hy))
    have hmissC : (T ∪ C).erase x ∉ F := by
      rw [hUnion]
      exact hmiss
    have hgap : ((T.erase x) \ C).Nonempty := by
      by_contra hn
      have heq : (T ∪ B).erase x = C := by
        apply Finset.ext
        intro y
        constructor
        · intro hy
          obtain ⟨hyx, hyU⟩ := Finset.mem_erase.mp hy
          rcases Finset.mem_union.mp hyU with hyT | hyB
          · by_contra hyC
            exact hn ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyx, hyT⟩, hyC⟩⟩
          · exact hBC hyB
        · exact fun hy => hCU hy
      exact hmiss (heq.symm ▸ hCF)
    have hdiff : C \ B ⊆ T.erase x := by
      intro y hy
      obtain ⟨hyC, hyB⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨hyx, hyU⟩ := Finset.mem_erase.mp (hCU hyC)
      exact Finset.mem_erase.mpr ⟨hyx, (Finset.mem_union.mp hyU).resolve_right hyB⟩
    have hstrict : C \ B ⊂ T.erase x := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hdiff, ?_⟩
      intro heq
      obtain ⟨y, hy⟩ := hgap
      obtain ⟨hyT, hyC⟩ := Finset.mem_sdiff.mp hy
      have hyd : y ∈ C \ B := by
        rw [heq]
        exact hyT
      exact hyC (Finset.mem_sdiff.mp hyd).1
    have hlt := Finset.card_lt_card hstrict
    rw [Finset.card_erase_of_mem hx, ht] at hlt
    exact ⟨C, hCF, hxC, hBC, hCU, hpairC, hmissC, hgap, by omega⟩

theorem off_cover_realizers_below_boundary_generator_label (T : Finset α) (S : Finset (Finset α)) (A B G : Finset α) (b : α) (hb : b ∈ T) (hG : G ∈ S) (hbG : b ∈ G) (hbB : b ∉ B) (hdiff : B \ A ⊆ G) (hout : ((B \ A) \ T).Nonempty) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∀ K ∈ S, K ⊆ B → B ⊆ A ∪ K → K ∩ T ⊂ G ∩ T := by
    intro K hK hKB hBAK
    have hbK : b ∉ K := fun h => hbB (hKB h)
    obtain ⟨z, hz⟩ := hout
    obtain ⟨hzBA, hzT⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hzB, hzA⟩ := Finset.mem_sdiff.mp hzBA
    have hzG : z ∈ G := hdiff hzBA
    have hzK : z ∈ K := (Finset.mem_union.mp (hBAK hzB)).resolve_left hzA
    have hadj : ((K ∩ G) \ T).Nonempty := by
      exact ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hzK, hzG⟩, hzT⟩⟩
    apply Finset.ssubset_iff_subset_ne.mpr
    constructor
    · intro a ha
      obtain ⟨haK, haT⟩ := Finset.mem_inter.mp ha
      refine Finset.mem_inter.mpr ⟨?_, haT⟩
      by_contra haG
      have hab : a ≠ b := by
        intro heq
        subst a
        exact hbK haK
      apply hsep a haT b hb hab K hK G hG haK hbK hbG haG
      exact Relation.ReflTransGen.single ⟨hK, hG, hadj, Or.inr hbK, Or.inl haG⟩
    · intro heq
      have hmem : b ∈ K ∩ T := by
        rw [heq]
        exact Finset.mem_inter.mpr ⟨hbG, hb⟩
      exact hbK (Finset.mem_inter.mp hmem).1

theorem deficient_residual_fibre_bounds_simultaneous_anchor_count (H : Finset (Finset α)) (Q r : Finset α) (b : α) (hc : UC H) : (H.filter (fun A => b ∉ A ∧ A \ Q = r)).card ≤ (H.filter (fun A => b ∈ A ∧ A \ Q = r)).card + (H.filter (fun A => b ∉ A ∧ A \ Q = r ∧ ∀ W ∈ H, b ∈ W → W ⊆ Q → ∃ B ∈ H, b ∉ B ∧ B \ Q = r ∧ A ⊂ B ∧ B \ A ⊆ W)).card := by
    classical
    let O := H.filter (fun A => b ∉ A ∧ A \ Q = r)
    let I := H.filter (fun A => b ∈ A ∧ A \ Q = r)
    let K := H.filter (fun A => b ∉ A ∧ A \ Q = r ∧ ∀ W ∈ H, b ∈ W → W ⊆ Q → ∃ B ∈ H, b ∉ B ∧ B \ Q = r ∧ A ⊂ B ∧ B \ A ⊆ W)
    let N := O.filter (fun A => A ∉ K)
    change O.card ≤ I.card + K.card
    have hblock : ∀ A : Finset α, ∃ Y : Finset α, A ∈ N → Y ∈ I ∧ A ⊆ Y ∧ ∀ B ∈ O, B ⊆ Y → B ⊆ A := by
      intro A
      by_cases hA : A ∈ N
      · obtain ⟨hAO, hAK⟩ := Finset.mem_filter.mp hA
        obtain ⟨hAH, hbA, hAr⟩ := Finset.mem_filter.mp hAO
        by_contra hnone
        apply hAK
        refine Finset.mem_filter.mpr ⟨hAH, hbA, hAr, ?_⟩
        intro W hW hbW hWQ
        by_contra hstop
        have hAW : A ⊆ A ∪ W := by
          intro x hx
          exact Finset.mem_union.mpr (Or.inl hx)
        have hres : ∀ C : Finset α, A ⊆ C → C ⊆ A ∪ W → C \ Q = r := by
          intro C hAC hCW
          rw [← hAr]
          ext x
          constructor
          · intro hx
            obtain ⟨hxC, hxQ⟩ := Finset.mem_sdiff.mp hx
            have hxA : x ∈ A := (Finset.mem_union.mp (hCW hxC)).resolve_right (fun hxW => hxQ (hWQ hxW))
            exact Finset.mem_sdiff.mpr ⟨hxA, hxQ⟩
          · intro hx
            obtain ⟨hxA, hxQ⟩ := Finset.mem_sdiff.mp hx
            exact Finset.mem_sdiff.mpr ⟨hAC hxA, hxQ⟩
        apply hnone
        refine ⟨A ∪ W, fun _ => ⟨?_, hAW, ?_⟩⟩
        · exact Finset.mem_filter.mpr ⟨hc A hAH W hW, Finset.mem_union.mpr (Or.inr hbW), hres (A ∪ W) hAW (fun _ h => h)⟩
        · intro B hB hBY
          obtain ⟨hBH, hbB, _⟩ := Finset.mem_filter.mp hB
          by_contra hnot
          have hleft : A ⊆ A ∪ B := by
            intro x hx
            exact Finset.mem_union.mpr (Or.inl hx)
          have hright : A ∪ B ⊆ A ∪ W := by
            intro x hx
            rcases Finset.mem_union.mp hx with hxA | hxB
            · exact hAW hxA
            · exact hBY hxB
          apply hstop
          refine ⟨A ∪ B, hc A hAH B hBH, ?_, hres (A ∪ B) hleft hright, ?_, ?_⟩
          · intro h
            exact hbB ((Finset.mem_union.mp h).resolve_left hbA)
          · refine Finset.ssubset_iff_subset_ne.mpr ⟨hleft, ?_⟩
            intro heq
            apply hnot
            intro x hx
            have hxAB : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hx)
            rw [← heq] at hxAB
            exact hxAB
          · intro x hx
            obtain ⟨hxAB, hxA⟩ := Finset.mem_sdiff.mp hx
            exact (Finset.mem_union.mp (hright hxAB)).resolve_left hxA
      · exact ⟨∅, fun h => (hA h).elim⟩
    let f (A : Finset α) := Classical.choose (hblock A)
    have hf : ∀ A ∈ N, f A ∈ I ∧ A ⊆ f A ∧ ∀ B ∈ O, B ⊆ f A → B ⊆ A := by
      intro A hA
      exact Classical.choose_spec (hblock A) hA
    have hn : N.card ≤ I.card := by
      apply Finset.card_le_card_of_injOn f
      · intro A hA
        exact (hf A hA).1
      · intro A hA B hB heq
        change f A = f B at heq
        have hAO : A ∈ O := (Finset.mem_filter.mp (show A ∈ N from hA)).1
        have hBO : B ∈ O := (Finset.mem_filter.mp (show B ∈ N from hB)).1
        apply Finset.Subset.antisymm
        · apply (hf B hB).2.2 A hAO
          rw [← heq]
          exact (hf A hA).2.1
        · apply (hf A hA).2.2 B hBO
          rw [heq]
          exact (hf B hB).2.1
    have hk : (O.filter (fun A => A ∈ K)).card ≤ K.card := by
      apply Finset.card_le_card
      intro A hA
      exact (Finset.mem_filter.mp hA).2
    have hsum : (O.filter (fun A => A ∈ K)).card + N.card = O.card :=
      Finset.card_filter_add_card_filter_not (s := O) (fun A => A ∈ K)
    omega

theorem missing_saturation_cover_collision_or_escape (F E : Finset (Finset α)) (T : Finset α) (x : α) (hc : UC F) (hbad : ¬ Winner F) (hT : T ∈ F) (ht : T.card = 3) (hx : x ∈ T) (hmiss : T.erase x ∉ F) (hmin : ∀ G : Finset (Finset α), UC G → (∃ T ∈ G, T.Nonempty ∧ T.card ≤ 3) → ¬ Winner G → (∑ A ∈ F, A.card) ≤ ∑ A ∈ G, A.card) (hE : ∀ A, A ∈ E ↔ A ∈ F ∧ x ∈ A ∧ ∃ D ∈ insert ∅ F, x ∉ D ∧ A ⊆ T ∪ D ∧ (T ∪ D).erase x ∉ F) : (∃ A ∈ E, A.erase x ∈ F) ∨ ∃ A ∈ E, ∃ B ∈ F, (B ∈ E ∨ x ∉ B) ∧ (A ∪ B).erase x ∉ F ∧ A ∪ B ∉ E ∧ ∃ D ∈ insert ∅ F, ∃ C ∈ insert ∅ F, x ∉ D ∧ x ∉ C ∧ A ⊆ T ∪ D ∧ B ⊆ T ∪ C ∧ (T ∪ D).erase x ∉ F ∧ (T ∪ (D ∪ C)).erase x ∈ F ∧ (A ∪ B).erase x ⊂ (T ∪ (D ∪ C)).erase x := by
    have hsub : E ⊆ F.filter (fun A => x ∈ A) := by
      intro A hA
      obtain ⟨hAF, hxA, _⟩ := (hE A).mp hA
      exact Finset.mem_filter.mpr ⟨hAF, hxA⟩
    have hseed : T ∈ E := by
      apply (hE T).mpr
      refine ⟨hT, hx, ∅, Finset.mem_insert.mpr (Or.inl rfl), ?_, ?_, ?_⟩
      · simp
      · simp
      · simpa using hmiss
    have hdown : ∀ B ∈ E, ∀ A ∈ F, x ∈ A → A ⊆ B → A ∈ E := by
      intro B hB A hA hxA hAB
      obtain ⟨_, _, D, hD, hxD, hBD, hDmiss⟩ := (hE B).mp hB
      apply (hE A).mpr
      refine ⟨hA, hxA, D, hD, hxD, ?_, hDmiss⟩
      intro y hy
      exact hBD (hAB hy)
    by_cases hescape : ∃ A ∈ E, ∃ B ∈ F, (B ∈ E ∨ x ∉ B) ∧ (A ∪ B).erase x ∉ F ∧ A ∪ B ∉ E
    · right
      obtain ⟨A, hA, B, hB, hperm, hgap, hout⟩ := hescape
      obtain ⟨hAF, hxA, D, hD, hxD, hAD, hDmiss⟩ := (hE A).mp hA
      have hctx : ∃ C ∈ insert ∅ F, x ∉ C ∧ B ⊆ T ∪ C := by
        rcases hperm with hBE | hxB
        · obtain ⟨_, _, C, hC, hxC, hBC, _⟩ := (hE B).mp hBE
          exact ⟨C, hC, hxC, hBC⟩
        · refine ⟨B, Finset.mem_insert.mpr (Or.inr hB), hxB, ?_⟩
          intro y hy
          exact Finset.mem_union.mpr (Or.inr hy)
      obtain ⟨C, hC, hxC, hBC⟩ := hctx
      have hDC : D ∪ C ∈ insert ∅ F := by
        rcases Finset.mem_insert.mp hD with hd | hd
        · rw [hd, Finset.empty_union]
          exact hC
        · rcases Finset.mem_insert.mp hC with he | he
          · rw [he, Finset.union_empty]
            exact hD
          · exact Finset.mem_insert.mpr (Or.inr (hc D hd C he))
      have hxDC : x ∉ D ∪ C := by
        intro h
        exact (Finset.mem_union.mp h).elim hxD hxC
      have hcov : A ∪ B ⊆ T ∪ (D ∪ C) := by
        intro y hy
        apply Finset.mem_union.mpr
        rcases Finset.mem_union.mp hy with hy | hy
        · rcases Finset.mem_union.mp (hAD hy) with hyT | hyD
          · exact Or.inl hyT
          · exact Or.inr (Finset.mem_union.mpr (Or.inl hyD))
        · rcases Finset.mem_union.mp (hBC hy) with hyT | hyC
          · exact Or.inl hyT
          · exact Or.inr (Finset.mem_union.mpr (Or.inr hyC))
      have hpresent : (T ∪ (D ∪ C)).erase x ∈ F := by
        by_contra hn
        apply hout
        apply (hE (A ∪ B)).mpr
        exact ⟨hc A hAF B hB, Finset.mem_union.mpr (Or.inl hxA), D ∪ C, hDC, hxDC, hcov, hn⟩
      have hstrict : (A ∪ B).erase x ⊂ (T ∪ (D ∪ C)).erase x := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.erase_subset_erase x hcov, ?_⟩
        intro heq
        apply hgap
        rw [heq]
        exact hpresent
      exact ⟨A, hA, B, hB, hperm, hgap, hout, D, hD, C, hC, hxD, hxC, hAD, hBC, hDmiss, hpresent, hstrict⟩
    · left
      have hforce : ∀ A ∈ E, ∀ B ∈ F, (B ∈ E ∨ x ∉ B) → (A ∪ B).erase x ∉ F → A ∪ B ∈ E := by
        intro A hA B hB hperm hgap
        by_contra hout
        exact hescape ⟨A, hA, B, hB, hperm, hgap, hout⟩
      have hu := selective_erasure_uc_of_horn F E x hc hsub hdown hforce
      have hsmall : ∃ U ∈ F, U.Nonempty ∧ U.card ≤ 3 := by
        exact ⟨T, hT, ⟨x, hx⟩, le_of_eq ht⟩
      exact minimal_counterexample_selective_erasure_collision F hc hbad hsmall hmin x E ⟨T, hseed⟩ hsub hu

theorem incomparable_triple_anchors_force_full_blocker_label (H : Finset (Finset α)) (T Q r A C B W : Finset α) (b : α) (hc : UC H) (ht : T.card = 3) (hb : b ∈ T) (hB : B ∈ H) (hbB : b ∉ B) (hrB : B \ Q = r) (hW : W ∈ H) (hbW : b ∈ W) (hWQ : W ⊆ Q) (hAB : A ⊆ B) (hCB : C ⊆ B) (hAC : ¬ A ⊆ C) (hCA : ¬ C ⊆ A) (hTA : B \ A ⊆ T) (hTC : B \ C ⊆ T) (hextA : ∃ X ∈ H, b ∉ X ∧ X \ Q = r ∧ A ⊂ X ∧ X \ A ⊆ W) (hextC : ∃ Y ∈ H, b ∉ Y ∧ Y \ Q = r ∧ C ⊂ Y ∧ Y \ C ⊆ W) (hblock : ¬ ∃ Z ∈ H, b ∉ Z ∧ Z \ Q = r ∧ B ⊂ Z ∧ Z \ B ⊆ W) : T ⊆ W := by
    have hconf : ∀ Z ∈ H, b ∉ Z → Z \ Q = r → Z \ B ⊆ W → Z ⊆ B := by
      intro Z hZ hbZ hrZ hdiff
      by_contra hn
      obtain ⟨z, hzZ, hzB⟩ := Finset.not_subset.mp hn
      have hsub : B ⊆ B ∪ Z := by
        intro t htB
        exact Finset.mem_union.mpr (Or.inl htB)
      apply hblock
      refine ⟨B ∪ Z, hc B hB Z hZ, ?_, ?_, ?_, ?_⟩
      · intro h
        exact hbZ ((Finset.mem_union.mp h).resolve_left hbB)
      · simp [Finset.union_sdiff_distrib, hrB, hrZ]
      · exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨z, Finset.mem_union.mpr (Or.inr hzZ), hzB⟩
      · intro t ht
        obtain ⟨htU, htB⟩ := Finset.mem_sdiff.mp ht
        exact hdiff (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp htU).resolve_left htB, htB⟩)
    obtain ⟨X, hX, hbX, hrX, hAX, hdX⟩ := hextA
    obtain ⟨Y, hY, hbY, hrY, hCY, hdY⟩ := hextC
    have hXB : X ⊆ B := by
      apply hconf X hX hbX hrX
      intro t ht
      obtain ⟨htX, htB⟩ := Finset.mem_sdiff.mp ht
      exact hdX (Finset.mem_sdiff.mpr ⟨htX, fun htA => htB (hAB htA)⟩)
    have hYB : Y ⊆ B := by
      apply hconf Y hY hbY hrY
      intro t ht
      obtain ⟨htY, htB⟩ := Finset.mem_sdiff.mp ht
      exact hdY (Finset.mem_sdiff.mpr ⟨htY, fun htC => htB (hCB htC)⟩)
    obtain ⟨p, hpA, hpC⟩ := Finset.not_subset.mp hAC
    obtain ⟨q, hqC, hqA⟩ := Finset.not_subset.mp hCA
    have hpT : p ∈ T := hTC (Finset.mem_sdiff.mpr ⟨hAB hpA, hpC⟩)
    have hqT : q ∈ T := hTA (Finset.mem_sdiff.mpr ⟨hCB hqC, hqA⟩)
    have hbp : b ≠ p := by
      intro e
      apply hbB
      rw [e]
      exact hAB hpA
    have hbq : b ≠ q := by
      intro e
      apply hbB
      rw [e]
      exact hCB hqC
    have hpq : p ≠ q := by
      intro e
      apply hpC
      rw [e]
      exact hqC
    have hsub : ({b, p, q} : Finset α) ⊆ T := by
      intro t htmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
      rcases htmem with h | h | h
      · rw [h]
        exact hb
      · rw [h]
        exact hpT
      · rw [h]
        exact hqT
    have hcard : ({b, p, q} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (show b ∉ ({p, q} : Finset α) by simp [hbp, hbq])]
      rw [Finset.card_insert_of_notMem (show p ∉ ({q} : Finset α) by simp [hpq])]
      rw [Finset.card_singleton]
    have heq : ({b, p, q} : Finset α) = T := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [ht, hcard]
    obtain ⟨x, hxX, hxA⟩ := (Finset.ssubset_iff_of_subset hAX.1).mp hAX
    obtain ⟨y, hyY, hyC⟩ := (Finset.ssubset_iff_of_subset hCY.1).mp hCY
    have hxT : x ∈ T := hTA (Finset.mem_sdiff.mpr ⟨hXB hxX, hxA⟩)
    have hyT : y ∈ T := hTC (Finset.mem_sdiff.mpr ⟨hYB hyY, hyC⟩)
    have hxW : x ∈ W := hdX (Finset.mem_sdiff.mpr ⟨hxX, hxA⟩)
    have hyW : y ∈ W := hdY (Finset.mem_sdiff.mpr ⟨hyY, hyC⟩)
    rw [← heq] at hxT hyT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyT
    have hqW : q ∈ W := by
      rcases hxT with e | e | e
      · rw [e] at hxX
        exact (hbX hxX).elim
      · rw [e] at hxA
        exact (hxA hpA).elim
      · rw [e] at hxW
        exact hxW
    have hpW : p ∈ W := by
      rcases hyT with e | e | e
      · rw [e] at hyY
        exact (hbY hyY).elim
      · rw [e] at hyW
        exact hyW
      · rw [e] at hyC
        exact (hyC hqC).elim
    rw [← heq]
    intro t htmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
    rcases htmem with h | h | h
    · rw [h]
      exact hbW
    · rw [h]
      exact hpW
    · rw [h]
      exact hqW

theorem escaping_join_supported_singleton_or_unsupported_point (F E : Finset (Finset α)) (T J : Finset α) (x : α) (hc : UC F) (ht : T.card = 3) (hx : x ∈ T) (hseed : T.erase x ∉ F) (hJ : J ∈ F) (hxJ : x ∈ J) (hmiss : J.erase x ∉ F) (hesc : J ∉ E) (hE : ∀ A, A ∈ E ↔ A ∈ F ∧ x ∈ A ∧ ∃ D ∈ insert ∅ F, x ∉ D ∧ A ⊆ T ∪ D ∧ (T ∪ D).erase x ∉ F) : (∃ L ∈ F, L ⊆ J.erase x ∧ (∀ D ∈ F, D ⊆ J.erase x → D ⊆ L) ∧ (T ∪ L).erase x ∈ F ∧ ∃ y ∈ T.erase x, y ∉ L ∧ J.erase x = insert y L) ∨ ∃ p ∈ J \ T, ∀ D ∈ F, D ⊆ J.erase x → p ∉ D := by
    have hbound : ∀ S : Finset (Finset α), S ⊆ F → ∃ L ∈ insert (∅ : Finset α) F, L ⊆ J.erase x ∧ ∀ D ∈ S, D ⊆ J.erase x → D ⊆ L := by
      intro S
      refine Finset.induction_on S ?_ ?_
      · intro hs
        refine ⟨∅, Finset.mem_insert.mpr (Or.inl rfl), Finset.empty_subset _, ?_⟩
        intro D hD
        simp at hD
      · intro D R hDR ih hs
        have hDF : D ∈ F := hs (Finset.mem_insert_self D R)
        have hRF : R ⊆ F := by
          intro A hA
          exact hs (Finset.mem_insert.mpr (Or.inr hA))
        obtain ⟨L, hL, hsub, hall⟩ := ih hRF
        by_cases hd : D ⊆ J.erase x
        · have hu : D ∪ L ∈ insert (∅ : Finset α) F := by
            apply Finset.mem_insert.mpr
            right
            rcases Finset.mem_insert.mp hL with he | hf
            · rw [he, Finset.union_empty]
              exact hDF
            · exact hc D hDF L hf
          refine ⟨D ∪ L, hu, Finset.union_subset hd hsub, ?_⟩
          intro A hA ha z hz
          apply Finset.mem_union.mpr
          rcases Finset.mem_insert.mp hA with he | hm
          · subst A
            exact Or.inl hz
          · exact Or.inr (hall A hm ha hz)
        · refine ⟨L, hL, hsub, ?_⟩
          intro A hA ha
          rcases Finset.mem_insert.mp hA with he | hm
          · subst A
            exact (hd ha).elim
          · exact hall A hm ha
    have hFF : F ⊆ F := by
      intro A hA
      exact hA
    obtain ⟨L, hL, hsub, hall⟩ := hbound F hFF
    by_cases hcov : J ⊆ T ∪ L
    · left
      have hxL : x ∉ L := by
        intro h
        exact (Finset.mem_erase.mp (hsub h)).1 rfl
      have hpresent : (T ∪ L).erase x ∈ F := by
        by_contra hn
        apply hesc
        apply (hE J).mpr
        exact ⟨hJ, hxJ, L, hL, hxL, hcov, hn⟩
      have hLF : L ∈ F := by
        rcases Finset.mem_insert.mp hL with he | hf
        · rw [he, Finset.union_empty] at hpresent
          exact (hseed hpresent).elim
        · exact hf
      have hstrict : L ⊂ J.erase x := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨hsub, ?_⟩
        intro he
        apply hmiss
        rw [← he]
        exact hLF
      have hupper : J.erase x ⊂ (T ∪ L).erase x := by
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨Finset.erase_subset_erase x hcov, ?_⟩
        intro he
        apply hmiss
        rw [he]
        exact hpresent
      have hcupper := Finset.card_lt_card hupper
      have hsize : ((T ∪ L).erase x).card ≤ 2 + L.card := by
        have hxu : x ∈ T ∪ L := Finset.mem_union.mpr (Or.inl hx)
        rw [Finset.card_erase_of_mem hxu]
        have hu := Finset.card_sdiff_add_card T L
        have hi := Finset.card_sdiff_add_card_inter T L
        omega
      obtain ⟨y, hyL, hyJ⟩ := Finset.ssubset_iff.mp hstrict
      have hy : y ∈ J.erase x := hyJ (Finset.mem_insert_self y L)
      have hyT : y ∈ T := by
        rcases Finset.mem_union.mp (hcov (Finset.mem_erase.mp hy).2) with hyt | hyl
        · exact hyt
        · exact (hyL hyl).elim
      refine ⟨L, hLF, hsub, hall, hpresent, y, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hyT⟩, hyL, ?_⟩
      have hinc : L ⊂ insert y L := by
        apply Finset.ssubset_iff.mpr
        refine ⟨y, hyL, ?_⟩
        intro z hz
        exact hz
      have hlt := Finset.card_lt_card hinc
      by_contra hne
      have hmore : insert y L ⊂ J.erase x := Finset.ssubset_iff_subset_ne.mpr ⟨hyJ, Ne.symm hne⟩
      have hltmore := Finset.card_lt_card hmore
      omega
    · right
      by_contra hn
      apply hcov
      intro p hp
      apply Finset.mem_union.mpr
      by_cases hpT : p ∈ T
      · exact Or.inl hpT
      · right
        by_contra hpL
        apply hn
        refine ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpT⟩, ?_⟩
        intro D hD hd hpd
        exact hpL (hall D hD hd hpd)

theorem nested_triple_anchors_force_opposite_blocked_corner (H : Finset (Finset α)) (T Q r A C B W : Finset α) (b : α) (hc : UC H) (ht : T.card = 3) (hb : b ∈ T) (hB : B ∈ H) (hbB : b ∉ B) (hrB : B \ Q = r) (hW : W ∈ H) (hbW : b ∈ W) (hWQ : W ⊆ Q) (hproper : ¬ T ⊆ W) (hAC : A ⊂ C) (hCB : C ⊂ B) (hTA : B \ A ⊆ T) (hextA : ∃ X ∈ H, b ∉ X ∧ X \ Q = r ∧ A ⊂ X ∧ X \ A ⊆ W) (hextC : ∃ Y ∈ H, b ∉ Y ∧ Y \ Q = r ∧ C ⊂ Y ∧ Y \ C ⊆ W) (hblock : ¬ ∃ Z ∈ H, b ∉ Z ∧ Z \ Q = r ∧ B ⊂ Z ∧ Z \ B ⊆ W) : ∃ D ∈ H, b ∉ D ∧ D \ Q = r ∧ A ⊂ D ∧ D ⊂ B ∧ C ∩ D = A ∧ C ∪ D = B ∧ D \ A ⊆ W ∧ ¬ ∃ Z ∈ H, b ∉ Z ∧ Z \ Q = r ∧ D ⊂ Z ∧ Z \ D ⊆ W := by
    have hconf : ∀ Z ∈ H, b ∉ Z → Z \ Q = r → Z \ B ⊆ W → Z ⊆ B := by
      intro Z hZ hbZ hrZ hdiff
      by_contra hn
      obtain ⟨z, hzZ, hzB⟩ := Finset.not_subset.mp hn
      have hsub : B ⊆ B ∪ Z := by
        intro t htB
        exact Finset.mem_union.mpr (Or.inl htB)
      apply hblock
      refine ⟨B ∪ Z, hc B hB Z hZ, ?_, ?_, ?_, ?_⟩
      · intro h
        exact hbZ ((Finset.mem_union.mp h).resolve_left hbB)
      · simp [Finset.union_sdiff_distrib, hrB, hrZ]
      · exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨z, Finset.mem_union.mpr (Or.inr hzZ), hzB⟩
      · intro t ht
        obtain ⟨htU, htB⟩ := Finset.mem_sdiff.mp ht
        exact hdiff (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp htU).resolve_left htB, htB⟩)
    obtain ⟨X, hX, hbX, hrX, hAX, hdX⟩ := hextA
    obtain ⟨Y, hY, hbY, hrY, hCY, hdY⟩ := hextC
    have hAB : A ⊆ B := Finset.Subset.trans hAC.1 hCB.1
    have hXB : X ⊆ B := by
      apply hconf X hX hbX hrX
      intro t ht
      obtain ⟨htX, htB⟩ := Finset.mem_sdiff.mp ht
      exact hdX (Finset.mem_sdiff.mpr ⟨htX, fun htA => htB (hAB htA)⟩)
    have hYB : Y ⊆ B := by
      apply hconf Y hY hbY hrY
      intro t ht
      obtain ⟨htY, htB⟩ := Finset.mem_sdiff.mp ht
      exact hdY (Finset.mem_sdiff.mpr ⟨htY, fun htC => htB (hCB.1 htC)⟩)
    obtain ⟨p, hpC, hpA⟩ := (Finset.ssubset_iff_of_subset hAC.1).mp hAC
    obtain ⟨y, hyY, hyC⟩ := (Finset.ssubset_iff_of_subset hCY.1).mp hCY
    have hpB : p ∈ B := hCB.1 hpC
    have hyB : y ∈ B := hYB hyY
    have hyA : y ∉ A := fun h => hyC (hAC.1 h)
    have hpT : p ∈ T := hTA (Finset.mem_sdiff.mpr ⟨hpB, hpA⟩)
    have hyT : y ∈ T := hTA (Finset.mem_sdiff.mpr ⟨hyB, hyA⟩)
    have hyW : y ∈ W := hdY (Finset.mem_sdiff.mpr ⟨hyY, hyC⟩)
    have hbp : b ≠ p := by
      intro e
      apply hbB
      rw [e]
      exact hpB
    have hby : b ≠ y := by
      intro e
      apply hbB
      rw [e]
      exact hyB
    have hpy : p ≠ y := by
      intro e
      apply hyC
      rw [← e]
      exact hpC
    have hsub : ({b, p, y} : Finset α) ⊆ T := by
      intro t htmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
      rcases htmem with e | e | e
      · rw [e]
        exact hb
      · rw [e]
        exact hpT
      · rw [e]
        exact hyT
    have hcard : ({b, p, y} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (show b ∉ ({p, y} : Finset α) by simp [hbp, hby])]
      rw [Finset.card_insert_of_notMem (show p ∉ ({y} : Finset α) by simp [hpy])]
      rw [Finset.card_singleton]
    have heq : ({b, p, y} : Finset α) = T := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [ht, hcard]
    have hpW : p ∉ W := by
      intro hp
      apply hproper
      rw [← heq]
      intro t htmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at htmem
      rcases htmem with e | e | e
      · rw [e]
        exact hbW
      · rw [e]
        exact hp
      · rw [e]
        exact hyW
    have hshape : ∀ t ∈ B, t ∉ A → t = p ∨ t = y := by
      intro t htB htA
      have htT := hTA (Finset.mem_sdiff.mpr ⟨htB, htA⟩)
      rw [← heq] at htT
      simp only [Finset.mem_insert, Finset.mem_singleton] at htT
      rcases htT with e | e | e
      · rw [e] at htB
        exact (hbB htB).elim
      · exact Or.inl e
      · exact Or.inr e
    have hforced : ∀ t ∈ B, t ∉ A → t ∈ W → t = y := by
      intro t htB htA htW
      rcases hshape t htB htA with e | e
      · rw [e] at htW
        exact (hpW htW).elim
      · exact e
    obtain ⟨x, hxX, hxA⟩ := (Finset.ssubset_iff_of_subset hAX.1).mp hAX
    have hxy : x = y := hforced x (hXB hxX) hxA (hdX (Finset.mem_sdiff.mpr ⟨hxX, hxA⟩))
    have hyX : y ∈ X := by
      rw [← hxy]
      exact hxX
    have hpX : p ∉ X := by
      intro hp
      exact hpW (hdX (Finset.mem_sdiff.mpr ⟨hp, hpA⟩))
    refine ⟨X, hX, hbX, hrX, hAX, ?_, ?_, ?_, hdX, ?_⟩
    · exact (Finset.ssubset_iff_of_subset hXB).mpr ⟨p, hpB, hpX⟩
    · ext t
      constructor
      · intro h
        obtain ⟨htC, htX⟩ := Finset.mem_inter.mp h
        by_contra htA
        have e := hforced t (hXB htX) htA (hdX (Finset.mem_sdiff.mpr ⟨htX, htA⟩))
        rw [e] at htC
        exact hyC htC
      · intro htA
        exact Finset.mem_inter.mpr ⟨hAC.1 htA, hAX.1 htA⟩
    · ext t
      constructor
      · intro h
        rcases Finset.mem_union.mp h with htC | htX
        · exact hCB.1 htC
        · exact hXB htX
      · intro htB
        apply Finset.mem_union.mpr
        by_cases htA : t ∈ A
        · exact Or.inl (hAC.1 htA)
        · rcases hshape t htB htA with e | e
          · rw [e]
            exact Or.inl hpC
          · rw [e]
            exact Or.inr hyX
    · rintro ⟨Z, hZ, hbZ, hrZ, hXZ, hdZ⟩
      have hZB : Z ⊆ B := by
        apply hconf Z hZ hbZ hrZ
        intro t ht
        obtain ⟨htZ, htB⟩ := Finset.mem_sdiff.mp ht
        exact hdZ (Finset.mem_sdiff.mpr ⟨htZ, fun htX => htB (hXB htX)⟩)
      obtain ⟨z, hzZ, hzX⟩ := (Finset.ssubset_iff_of_subset hXZ.1).mp hXZ
      have hzA : z ∉ A := fun h => hzX (hAX.1 h)
      have hzW : z ∈ W := hdZ (Finset.mem_sdiff.mpr ⟨hzZ, hzX⟩)
      have e := hforced z (hZB hzZ) hzA hzW
      rw [e] at hzX
      exact hzX hyX

theorem supported_escape_reduces_to_free_parent (F E : Finset (Finset α)) (T A B L : Finset α) (x y : α) (ht : T.card = 3) (hx : x ∈ T) (hA : A ∈ E) (hB : B ∈ F) (hperm : B ∈ E ∨ x ∉ B) (hE : E ⊆ F.filter (fun C => x ∈ C)) (hesc : A ∪ B ∉ E) (hmiss : (A ∪ B).erase x ∉ F) (hL : L ∈ F) (hgreat : ∀ D ∈ F, D ⊆ (A ∪ B).erase x → D ⊆ L) (hsat : (T ∪ L).erase x ∈ F) (hy : y ∈ T.erase x) (hyL : y ∉ L) (heq : (A ∪ B).erase x = insert y L) : L ∩ T = ∅ ∧ ∃ C ∈ E, (C = A ∨ C = B) ∧ y ∈ C ∧ A ∪ B = C ∪ L ∧ ((L \ T) \ C).Nonempty := by
    have hLsub : L ⊆ (A ∪ B).erase x := by
      rw [heq]
      intro z hz
      exact Finset.mem_insert.mpr (Or.inr hz)
    have hlower : L ⊂ insert y L := by
      apply Finset.ssubset_iff.mpr
      exact ⟨y, hyL, fun _ hz => hz⟩
    have hupper : insert y L ⊂ (T ∪ L).erase x := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨?_, ?_⟩
      · intro z hz
        apply Finset.mem_erase.mpr
        rcases Finset.mem_insert.mp hz with he | hzL
        · subst z
          exact ⟨(Finset.mem_erase.mp hy).1, Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mp hy).2)⟩
        · exact ⟨(Finset.mem_erase.mp (hLsub hzL)).1, Finset.mem_union.mpr (Or.inr hzL)⟩
      · intro he
        apply hmiss
        rw [heq, he]
        exact hsat
    have hdis : L ∩ T = ∅ := by
      rw [Finset.inter_comm]
      apply Finset.card_eq_zero.mp
      have h1 := Finset.card_lt_card hlower
      have h2 := Finset.card_lt_card hupper
      have hxu : x ∈ T ∪ L := Finset.mem_union.mpr (Or.inl hx)
      rw [Finset.card_erase_of_mem hxu] at h2
      have hu := Finset.card_sdiff_add_card T L
      have hi := Finset.card_sdiff_add_card_inter T L
      omega
    have hyJ : y ∈ (A ∪ B).erase x := by
      rw [heq]
      exact Finset.mem_insert_self y L
    have hp : ∃ C ∈ E, (C = A ∨ C = B) ∧ y ∈ C := by
      rcases Finset.mem_union.mp (Finset.mem_erase.mp hyJ).2 with hyA | hyB
      · exact ⟨A, hA, Or.inl rfl, hyA⟩
      · rcases hperm with hBE | hxB
        · exact ⟨B, hBE, Or.inr rfl, hyB⟩
        · have hBs : B ⊆ (A ∪ B).erase x := by
            intro z hz
            apply Finset.mem_erase.mpr
            refine ⟨?_, Finset.mem_union.mpr (Or.inr hz)⟩
            intro he
            subst z
            exact hxB hz
          exact (hyL (hgreat B hB hBs hyB)).elim
    obtain ⟨C, hC, hcase, hyC⟩ := hp
    have hxC : x ∈ C := (Finset.mem_filter.mp (hE hC)).2
    have hCsub : C ⊆ A ∪ B := by
      rcases hcase with he | he
      · rw [he]
        intro z hz
        exact Finset.mem_union.mpr (Or.inl hz)
      · rw [he]
        intro z hz
        exact Finset.mem_union.mpr (Or.inr hz)
    have hjoin : A ∪ B = C ∪ L := by
      apply Finset.ext
      intro z
      constructor
      · intro hz
        apply Finset.mem_union.mpr
        by_cases hzx : z = x
        · subst z
          exact Or.inl hxC
        · have hze : z ∈ (A ∪ B).erase x := Finset.mem_erase.mpr ⟨hzx, hz⟩
          rw [heq] at hze
          rcases Finset.mem_insert.mp hze with he | hzL
          · subst z
            exact Or.inl hyC
          · exact Or.inr hzL
      · intro hz
        rcases Finset.mem_union.mp hz with hzC | hzL
        · exact hCsub hzC
        · exact (Finset.mem_erase.mp (hLsub hzL)).2
    refine ⟨hdis, C, hC, hcase, hyC, hjoin, ?_⟩
    have hstrict : C ⊂ A ∪ B := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hCsub, ?_⟩
      intro he
      apply hesc
      rw [← he]
      exact hC
    obtain ⟨z, hz, hzC⟩ := (Finset.ssubset_iff_of_subset hCsub).mp hstrict
    rw [hjoin] at hz
    have hzL : z ∈ L := by
      rcases Finset.mem_union.mp hz with hm | hm
      · exact (hzC hm).elim
      · exact hm
    have hzT : z ∉ T := by
      intro hm
      have hi : z ∈ L ∩ T := Finset.mem_inter.mpr ⟨hzL, hm⟩
      rw [hdis] at hi
      simp at hi
    exact ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzL, hzT⟩, hzC⟩⟩

theorem proper_boundary_class_greatest_and_triple_predecessor (H : Finset (Finset α)) (T W A : Finset α) (b : α) (hc : UC H) (ht : T.card = 3) (hb : b ∈ T) (hW : W ∈ H) (hbW : b ∈ W) (hproper : ¬ T ⊆ W) (hA : A ∈ H) (hbA : b ∉ A) : ∃ M ∈ H, b ∉ M ∧ M ∪ W = A ∪ W ∧ (∀ B ∈ H, b ∉ B → B ∪ W = A ∪ W → B ⊆ M) ∧ ∀ B ∈ H, b ∉ B → B ∪ W = A ∪ W → B ≠ M → ((M \ B) \ T).Nonempty ∨ B = M \ ((W ∩ T).erase b) := by
    have hbuild : ∀ S : Finset (Finset α), (∀ X ∈ S, X ∈ H ∧ b ∉ X ∧ X ∪ W = A ∪ W) → ∃ M ∈ H, b ∉ M ∧ M ∪ W = A ∪ W ∧ ∀ B ∈ S, B ⊆ M := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro hS
        refine ⟨A, hA, hbA, rfl, ?_⟩
        intro B hB
        simp at hB
      | insert X S hXS ih =>
        intro hS
        obtain ⟨hX, hbX, heX⟩ := hS X (Finset.mem_insert_self X S)
        have hrest : ∀ Y ∈ S, Y ∈ H ∧ b ∉ Y ∧ Y ∪ W = A ∪ W := by
          intro Y hY
          exact hS Y (Finset.mem_insert.mpr (Or.inr hY))
        obtain ⟨M, hM, hbM, heM, hmax⟩ := ih hrest
        refine ⟨X ∪ M, hc X hX M hM, ?_, ?_, ?_⟩
        · intro h
          exact hbM ((Finset.mem_union.mp h).resolve_left hbX)
        · rw [Finset.union_assoc, heM, ← heX, ← Finset.union_assoc]
          simp
        · intro B hB t htB
          rcases Finset.mem_insert.mp hB with e | hBS
          · subst B
            exact Finset.mem_union.mpr (Or.inl htB)
          · exact Finset.mem_union.mpr (Or.inr (hmax B hBS htB))
    have hclass : ∀ X ∈ H.filter (fun Y => b ∉ Y ∧ Y ∪ W = A ∪ W), X ∈ H ∧ b ∉ X ∧ X ∪ W = A ∪ W := by
      intro X hX
      exact Finset.mem_filter.mp hX
    obtain ⟨M, hM, hbM, heM, hgreat⟩ := hbuild (H.filter (fun Y => b ∉ Y ∧ Y ∪ W = A ∪ W)) hclass
    have htop : ∀ B ∈ H, b ∉ B → B ∪ W = A ∪ W → B ⊆ M := by
      intro B hB hbB heB
      exact hgreat B (Finset.mem_filter.mpr ⟨hB, hbB, heB⟩)
    refine ⟨M, hM, hbM, heM, htop, ?_⟩
    have hlt : W ∩ T ⊂ T := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro t htI
        exact (Finset.mem_inter.mp htI).2
      · intro he
        apply hproper
        intro t htT
        have htI : t ∈ W ∩ T := by
          rw [he]
          exact htT
        exact (Finset.mem_inter.mp htI).1
    have hbI : b ∈ W ∩ T := Finset.mem_inter.mpr ⟨hbW, hb⟩
    have hsmall : ((W ∩ T).erase b).card ≤ 1 := by
      have hi := Finset.card_lt_card hlt
      rw [Finset.card_erase_of_mem hbI]
      omega
    intro B hB hbB heB hne
    have hBM := htop B hB hbB heB
    by_cases hout : ((M \ B) \ T).Nonempty
    · exact Or.inl hout
    right
    have hd : M \ B ⊆ (W ∩ T).erase b := by
      intro t htD
      obtain ⟨htM, htB⟩ := Finset.mem_sdiff.mp htD
      have htBW : t ∈ B ∪ W := by
        rw [heB, ← heM]
        exact Finset.mem_union.mpr (Or.inl htM)
      have htW : t ∈ W := (Finset.mem_union.mp htBW).resolve_left htB
      have htT : t ∈ T := by
        by_contra hn
        exact hout ⟨t, Finset.mem_sdiff.mpr ⟨htD, hn⟩⟩
      have htb : t ≠ b := by
        intro e
        apply hbM
        rw [← e]
        exact htM
      exact Finset.mem_erase.mpr ⟨htb, Finset.mem_inter.mpr ⟨htW, htT⟩⟩
    have hstrict : B ⊂ M := Finset.ssubset_iff_subset_ne.mpr ⟨hBM, hne⟩
    obtain ⟨y, hyM, hyB⟩ := (Finset.ssubset_iff_of_subset hBM).mp hstrict
    have hy : y ∈ (W ∩ T).erase b := hd (Finset.mem_sdiff.mpr ⟨hyM, hyB⟩)
    apply Finset.Subset.antisymm
    · intro t htB
      apply Finset.mem_sdiff.mpr
      refine ⟨hBM htB, ?_⟩
      intro htD
      have e : t = y := Finset.card_le_one.mp hsmall t htD y hy
      apply hyB
      rw [← e]
      exact htB
    · intro t htD
      obtain ⟨htM, htN⟩ := Finset.mem_sdiff.mp htD
      by_contra hn
      exact htN (hd (Finset.mem_sdiff.mpr ⟨htM, hn⟩))

theorem supported_escape_normalizes_comparable_context (F E : Finset (Finset α)) (T C L D : Finset α) (x y : α) (hc : UC F) (hC : C ∈ E) (hL : L ∈ F) (hLT : L ∩ T = ∅) (hy : y ∈ T.erase x) (hyC : y ∈ C) (hjoin : (C ∪ L).erase x = insert y L) (hmiss : (C ∪ L).erase x ∉ F) (hD : D ∈ insert ∅ F) (hxD : x ∉ D) (hcover : C ⊆ T ∪ D) (hsat : (T ∪ D).erase x ∉ F) (hDL : D ⊆ L) (hE : ∀ A, A ∈ E ↔ A ∈ F ∧ x ∈ A ∧ ∃ W ∈ insert ∅ F, x ∉ W ∧ A ⊆ T ∪ W ∧ (T ∪ W).erase x ∉ F) : C ∪ D = insert x (insert y D) ∧ insert x (insert y D) ∈ E ∧ insert y D ∉ F := by
    have hCF : C ∈ F := ((hE C).mp hC).1
    have hxC : x ∈ C := ((hE C).mp hC).2.1
    have heq : C ∪ D = insert x (insert y D) := by
      apply Finset.ext
      intro z
      constructor
      · intro hz
        apply Finset.mem_insert.mpr
        by_cases hzx : z = x
        · exact Or.inl hzx
        right
        apply Finset.mem_insert.mpr
        rcases Finset.mem_union.mp hz with hzC | hzD
        · have hze : z ∈ (C ∪ L).erase x := by
            exact Finset.mem_erase.mpr ⟨hzx, Finset.mem_union.mpr (Or.inl hzC)⟩
          rw [hjoin] at hze
          rcases Finset.mem_insert.mp hze with hzy | hzL
          · exact Or.inl hzy
          rcases Finset.mem_union.mp (hcover hzC) with hzT | hzD
          · have hi : z ∈ L ∩ T := Finset.mem_inter.mpr ⟨hzL, hzT⟩
            rw [hLT] at hi
            simp at hi
          · exact Or.inr hzD
        · exact Or.inr hzD
      · intro hz
        apply Finset.mem_union.mpr
        rcases Finset.mem_insert.mp hz with hzx | hz
        · subst z
          exact Or.inl hxC
        rcases Finset.mem_insert.mp hz with hzy | hzD
        · subst z
          exact Or.inl hyC
        · exact Or.inr hzD
    have hCD : C ∪ D ∈ F := by
      rcases Finset.mem_insert.mp hD with hd | hd
      · rw [hd, Finset.union_empty]
        exact hCF
      · exact hc C hCF D hd
    refine ⟨heq, ?_, ?_⟩
    · rw [← heq]
      apply (hE (C ∪ D)).mpr
      refine ⟨hCD, Finset.mem_union.mpr (Or.inl hxC), D, hD, hxD, ?_, hsat⟩
      intro z hz
      rcases Finset.mem_union.mp hz with hzC | hzD
      · exact hcover hzC
      · exact Finset.mem_union.mpr (Or.inr hzD)
    · intro hyD
      have hu : insert y D ∪ L = insert y L := by
        apply Finset.ext
        intro z
        constructor
        · intro hz
          apply Finset.mem_insert.mpr
          rcases Finset.mem_union.mp hz with hzD | hzL
          · rcases Finset.mem_insert.mp hzD with hzy | hzD
            · exact Or.inl hzy
            · exact Or.inr (hDL hzD)
          · exact Or.inr hzL
        · intro hz
          apply Finset.mem_union.mpr
          rcases Finset.mem_insert.mp hz with hzy | hzL
          · exact Or.inl (Finset.mem_insert.mpr (Or.inl hzy))
          · exact Or.inr hzL
      apply hmiss
      rw [hjoin, ← hu]
      exact hc (insert y D) hyD L hL

theorem off_triple_boundary_predecessor_has_lower_label_extension (H S : Finset (Finset α)) (T W B M : Finset α) (b : α) (hc : UC H) (hS : S ⊆ H) (hgen : ∀ A, A ∈ H ↔ ∃ R ⊆ S, R.biUnion id = A) (hb : b ∈ T) (hW : W ∈ S) (hbW : b ∈ W) (hB : B ∈ H) (hM : M ∈ H) (hbM : b ∉ M) (hBM : B ⊆ M) (hclass : B ∪ W = M ∪ W) (hoff : ((M \ B) \ T).Nonempty) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∃ K ∈ S, K ⊆ M ∧ K ∩ T ⊂ W ∩ T ∧ B ∪ K ∈ H ∧ B ⊂ B ∪ K ∧ B ∪ K ⊆ M ∧ (B ∪ K) ∪ W = B ∪ W ∧ (((B ∪ K) \ B) \ T).Nonempty := by
    obtain ⟨p, hp⟩ := hoff
    obtain ⟨hpD, hpT⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpM, hpB⟩ := Finset.mem_sdiff.mp hpD
    obtain ⟨R, hRS, hRM⟩ := (hgen M).mp hM
    have hpR : p ∈ R.biUnion id := by
      rw [hRM]
      exact hpM
    obtain ⟨K, hKR, hpK⟩ := Finset.mem_biUnion.mp hpR
    have hKS : K ∈ S := hRS hKR
    have hKM : K ⊆ M := by
      intro y hy
      rw [← hRM]
      exact Finset.mem_biUnion.mpr ⟨K, hKR, hy⟩
    have hJM : B ∪ K ⊆ M := Finset.union_subset hBM hKM
    have hBJ : B ⊆ B ∪ K := by
      intro y hy
      exact Finset.mem_union.mpr (Or.inl hy)
    have hKJ : K ⊆ B ∪ K := by
      intro y hy
      exact Finset.mem_union.mpr (Or.inr hy)
    have hpJ : p ∈ B ∪ K := hKJ hpK
    have hbJ : b ∉ B ∪ K := by
      intro h
      exact hbM (hJM h)
    have hMW : M ⊆ B ∪ W := by
      intro y hy
      rw [hclass]
      exact Finset.mem_union.mpr (Or.inl hy)
    have hdiff : (B ∪ K) \ B ⊆ W := by
      intro y hy
      obtain ⟨hyJ, hyB⟩ := Finset.mem_sdiff.mp hy
      exact (Finset.mem_union.mp (hMW (hJM hyJ))).resolve_left hyB
    have hout : (((B ∪ K) \ B) \ T).Nonempty := by
      exact ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hpJ, hpB⟩, hpT⟩⟩
    have hlabel : K ∩ T ⊂ W ∩ T := by
      apply off_cover_realizers_below_boundary_generator_label T S B (B ∪ K) W b hb hW hbW hbJ hdiff hout hsep K hKS hKJ
      intro y hy
      exact hy
    have hstrict : B ⊂ B ∪ K := by
      exact (Finset.ssubset_iff_of_subset hBJ).mpr ⟨p, hpJ, hpB⟩
    have heq : (B ∪ K) ∪ W = B ∪ W := by
      apply Finset.Subset.antisymm
      · intro y hy
        rcases Finset.mem_union.mp hy with hyJ | hyW
        · exact hMW (hJM hyJ)
        · exact Finset.mem_union.mpr (Or.inr hyW)
      · intro y hy
        rcases Finset.mem_union.mp hy with hyB | hyW
        · exact Finset.mem_union.mpr (Or.inl (hBJ hyB))
        · exact Finset.mem_union.mpr (Or.inr hyW)
    exact ⟨K, hKS, hKM, hlabel, hc B hB K (hS hKS), hstrict, hJM, heq, hout⟩

theorem normalized_pair_excludes_complementary_missing_context (F : Finset (Finset α)) (T D K : Finset α) (x y z : α) (hc : UC F) (ht : T.card = 3) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hDT : D ∩ T = ∅) (hpair : insert x (insert y D) ∈ F) (hK : K ∈ insert ∅ F) (hzK : z ∉ K) (hmiss : (T ∪ K).erase z ∉ F) : (D \ (T ∪ K)).Nonempty := by
    by_contra hn
    have hsub : D ⊆ T ∪ K :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hn)
    have hDK : D ⊆ K := by
      intro a ha
      rcases Finset.mem_union.mp (hsub ha) with haT | haK
      · have hi : a ∈ D ∩ T := Finset.mem_inter.mpr ⟨ha, haT⟩
        rw [hDT] at hi
        simp at hi
      · exact haK
    have hxyz : ({x, y, z} : Finset α) ⊆ T := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with hax | hay | haz
      · rw [hax]
        exact hx
      · rw [hay]
        exact hy
      · rw [haz]
        exact hz
    have hxn : x ∉ ({y, z} : Finset α) := by
      simp [hxy, hxz]
    have hyn : y ∉ ({z} : Finset α) := by
      simp [hyz]
    have hsize : T.card ≤ ({x, y, z} : Finset α).card := by
      rw [ht, Finset.card_insert_of_notMem hxn, Finset.card_insert_of_notMem hyn,
        Finset.card_singleton] <;> omega
    have heq : ({x, y, z} : Finset α) = T :=
      (Finset.subset_iff_eq_of_card_le hsize).mp hxyz
    have hu : insert x (insert y D) ∪ K ∈ F := by
      rcases Finset.mem_insert.mp hK with hk | hk
      · rw [hk, Finset.union_empty]
        exact hpair
      · exact hc (insert x (insert y D)) hpair K hk
    have hid : (T ∪ K).erase z = insert x (insert y D) ∪ K := by
      apply Finset.ext
      intro a
      constructor
      · intro ha
        obtain ⟨haz, ham⟩ := Finset.mem_erase.mp ha
        apply Finset.mem_union.mpr
        rcases Finset.mem_union.mp ham with haT | haK
        · rw [← heq] at haT
          simp only [Finset.mem_insert, Finset.mem_singleton] at haT
          left
          rcases haT with hax | hay | haz'
          · exact Finset.mem_insert.mpr (Or.inl hax)
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hay)))
          · exact False.elim (haz haz')
        · exact Or.inr haK
      · intro ha
        have hk : a ∈ K → a ∈ (T ∪ K).erase z := by
          intro haK
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_union.mpr (Or.inr haK)⟩
          intro haz
          rw [haz] at haK
          exact hzK haK
        rcases Finset.mem_union.mp ha with haP | haK
        · rcases Finset.mem_insert.mp haP with hax | haY
          · rw [hax]
            exact Finset.mem_erase.mpr ⟨hxz, Finset.mem_union.mpr (Or.inl hx)⟩
          · rcases Finset.mem_insert.mp haY with hay | haD
            · rw [hay]
              exact Finset.mem_erase.mpr ⟨hyz, Finset.mem_union.mpr (Or.inl hy)⟩
            · exact hk (hDK haD)
        · exact hk haK
    apply hmiss
    rw [hid]
    exact hu

theorem empty_label_saturated_row_dominates_t_free_class (H S : Finset (Finset α)) (T W A : Finset α) (b t : α) (hc : UC H) (hS : S ⊆ H) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hb : b ∈ T) (hW : W ∈ S) (hbW : b ∈ W) (hlabel : (W ∩ T).erase b = {t}) (hA : A ∈ H) (hbA : b ∉ A) (htA : t ∉ A) (hsat : ∀ K ∈ S, K ∩ T = ∅ → (A ∪ K) ∪ W = A ∪ W → K ⊆ A) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∀ B ∈ H, b ∉ B → t ∉ B → B ∪ W = A ∪ W → B ⊆ A := by
    intro B hB hbB htB hclass
    have hM : A ∪ B ∈ H := hc A hA B hB
    have hbM : b ∉ A ∪ B := by
      intro h
      exact (Finset.mem_union.mp h).elim hbA hbB
    have htM : t ∉ A ∪ B := by
      intro h
      exact (Finset.mem_union.mp h).elim htA htB
    have havoid : ∀ y ∈ A ∪ B, y ∉ W ∩ T := by
      intro y hy hyWT
      have hyb : y ≠ b := by
        intro heq
        subst y
        exact hbM hy
      have hye : y ∈ (W ∩ T).erase b := Finset.mem_erase.mpr ⟨hyb, hyWT⟩
      rw [hlabel] at hye
      have heq := Finset.mem_singleton.mp hye
      subst y
      exact htM hy
    have hAM : A ⊆ A ∪ B := by
      intro y hy
      exact Finset.mem_union.mpr (Or.inl hy)
    have hMW : A ∪ W = (A ∪ B) ∪ W := by
      rw [Finset.union_assoc, hclass, ← Finset.union_assoc, Finset.union_idempotent]
    intro p hpB
    by_contra hpA
    have hpM : p ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hpB)
    have hpAW : p ∈ A ∪ W := by
      rw [← hclass]
      exact Finset.mem_union.mpr (Or.inl hpB)
    have hpW : p ∈ W := (Finset.mem_union.mp hpAW).resolve_left hpA
    have hpT : p ∉ T := by
      intro h
      exact havoid p hpM (Finset.mem_inter.mpr ⟨hpW, h⟩)
    have hoff : (((A ∪ B) \ A) \ T).Nonempty := by
      exact ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hpM, hpA⟩, hpT⟩⟩
    obtain ⟨K, hKS, hKM, hlow, _, hstrict, _, heq, _⟩ :=
      off_triple_boundary_predecessor_has_lower_label_extension H S T W A (A ∪ B) b hc hS hgen hb hW hbW hA hM hbM hAM hMW hoff hsep
    have hempty : K ∩ T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact havoid y (hKM (Finset.mem_inter.mp hy).1) (hlow.1 hy)
    have hKA : K ⊆ A := hsat K hKS hempty heq
    apply hstrict.2
    intro y hy
    exact (Finset.mem_union.mp hy).elim (fun h => h) (fun h => hKA h)

theorem saturated_free_rows_reflect_boundary_join_order (H S : Finset (Finset α)) (T W : Finset α) (b t : α) (hc : UC H) (hS : S ⊆ H) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hb : b ∈ T) (hW : W ∈ S) (hbW : b ∈ W) (hlabel : (W ∩ T).erase b = {t}) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∀ B ∈ H, b ∉ B → t ∉ B → (∀ K ∈ S, K ∩ T = ∅ → (B ∪ K) ∪ W = B ∪ W → K ⊆ B) → ∀ A ∈ H, b ∉ A → t ∉ A → (A ∪ W ⊆ B ∪ W ↔ A ⊆ B) := by
    intro B hB hbB htB hsat A hA hbA htA
    constructor
    · intro hjoin
      have hAB : A ∪ B ∈ H := hc A hA B hB
      have hbAB : b ∉ A ∪ B := by
        intro h
        exact (Finset.mem_union.mp h).elim hbA hbB
      have htAB : t ∉ A ∪ B := by
        intro h
        exact (Finset.mem_union.mp h).elim htA htB
      have hsub : A ⊆ B ∪ W := by
        intro y hy
        exact hjoin (Finset.mem_union.mpr (Or.inl hy))
      have hclass : (A ∪ B) ∪ W = B ∪ W := by
        rw [Finset.union_assoc]
        exact Finset.union_eq_right.mpr hsub
      have hdom : A ∪ B ⊆ B :=
        empty_label_saturated_row_dominates_t_free_class H S T W B b t hc hS hgen hb hW hbW hlabel hB hbB htB hsat hsep (A ∪ B) hAB hbAB htAB hclass
      intro y hy
      exact hdom (Finset.mem_union.mpr (Or.inl hy))
    · intro hsub
      exact Finset.union_subset_union hsub (fun _ h => h)

theorem normalized_pair_two_generators_uniform_residual (F R : Finset (Finset α)) (T D : Finset α) (x y z : α) (hc : UC F) (ht : T.card = 3) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hDT : D ∩ T = ∅) (hR : R ⊆ F) (hrep : R.biUnion id = insert x (insert y D)) : ∃ X ∈ R, ∃ Y ∈ R, x ∈ X ∧ y ∈ Y ∧ (X ∪ Y) ∩ T = T.erase z ∧ ∀ K ∈ insert ∅ F, z ∉ K → (T ∪ K).erase z ∉ F → ((X ∪ Y) \ (T ∪ K)).Nonempty := by
    have hxR : x ∈ R.biUnion id := by
      rw [hrep]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    have hyR : y ∈ R.biUnion id := by
      rw [hrep]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
    obtain ⟨X, hX, hxX⟩ := Finset.mem_biUnion.mp hxR
    obtain ⟨Y, hY, hyY⟩ := Finset.mem_biUnion.mp hyR
    change x ∈ X at hxX
    change y ∈ Y at hyY
    have hzD : z ∉ D := by
      intro hd
      have hi : z ∈ D ∩ T := Finset.mem_inter.mpr ⟨hd, hz⟩
      rw [hDT] at hi
      simp at hi
    have hzU : z ∉ X ∪ Y := by
      intro hu
      have hm : z ∈ R.biUnion id := by
        rcases Finset.mem_union.mp hu with h | h
        · exact Finset.mem_biUnion.mpr ⟨X, hX, h⟩
        · exact Finset.mem_biUnion.mpr ⟨Y, hY, h⟩
      rw [hrep] at hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hxz h.symm
      · rcases Finset.mem_insert.mp h with h | h
        · exact hyz h.symm
        · exact hzD h
    have htrace : (X ∪ Y) ∩ T = T.erase z := by
      have hsmall : ({x, y} : Finset α) ⊆ (X ∪ Y) ∩ T := by
        intro a ha
        rcases Finset.mem_insert.mp ha with h | h
        · rw [h]
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl hxX), hx⟩
        · have he : a = y := Finset.mem_singleton.mp h
          rw [he]
          exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr hyY), hy⟩
      have hsize : (T.erase z).card ≤ ((X ∪ Y) ∩ T).card := by
        have hle := Finset.card_le_card hsmall
        have hn : x ∉ ({y} : Finset α) := by
          simp [hxy]
        rw [Finset.card_insert_of_notMem hn, Finset.card_singleton] at hle
        rw [Finset.card_erase_of_mem hz, ht]
        omega
      apply (Finset.subset_iff_eq_of_card_le hsize).mp
      intro a ha
      obtain ⟨haU, haT⟩ := Finset.mem_inter.mp ha
      refine Finset.mem_erase.mpr ⟨?_, haT⟩
      intro he
      rw [he] at haU
      exact hzU haU
    refine ⟨X, hX, Y, hY, hxX, hyY, htrace, ?_⟩
    intro K hK hzK hmiss
    by_contra hn
    have hsub : X ∪ Y ⊆ T ∪ K :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hn)
    have heq : (T ∪ K).erase z = (X ∪ Y) ∪ K := by
      apply Finset.ext
      intro a
      constructor
      · intro ha
        obtain ⟨haz, ham⟩ := Finset.mem_erase.mp ha
        apply Finset.mem_union.mpr
        rcases Finset.mem_union.mp ham with haT | haK
        · have hi : a ∈ T.erase z := Finset.mem_erase.mpr ⟨haz, haT⟩
          rw [← htrace] at hi
          exact Or.inl (Finset.mem_inter.mp hi).1
        · exact Or.inr haK
      · intro ha
        rcases Finset.mem_union.mp ha with haU | haK
        · refine Finset.mem_erase.mpr ⟨?_, hsub haU⟩
          intro he
          rw [he] at haU
          exact hzU haU
        · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_union.mpr (Or.inr haK)⟩
          intro he
          rw [he] at haK
          exact hzK haK
    apply hmiss
    rw [heq]
    have hu : X ∪ Y ∈ F := hc X (hR hX) Y (hR hY)
    rcases Finset.mem_insert.mp hK with hk | hk
    · rw [hk, Finset.union_empty]
      exact hu
    · exact hc (X ∪ Y) hu K hk

theorem saturated_free_rows_card_le_boundary_frequency (H S : Finset (Finset α)) (T W : Finset α) (b t : α) (hc : UC H) (hS : S ⊆ H) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hb : b ∈ T) (hW : W ∈ S) (hbW : b ∈ W) (hlabel : (W ∩ T).erase b = {t}) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : (H.filter (fun A => b ∉ A ∧ t ∉ A ∧ ∀ K ∈ S, K ∩ T = ∅ → (A ∪ K) ∪ W = A ∪ W → K ⊆ A)).card ≤ freq H b := by
    have href := saturated_free_rows_reflect_boundary_join_order H S T W b t hc hS hgen hb hW hbW hlabel hsep
    unfold freq
    apply Finset.card_le_card_of_injOn (fun A : Finset α => A ∪ W)
    · intro A hA
      have hAH := (Finset.mem_filter.mp hA).1
      exact Finset.mem_filter.mpr ⟨hc A hAH W (hS hW), Finset.mem_union.mpr (Or.inr hbW)⟩
    · intro A hA B hB heq
      change A ∪ W = B ∪ W at heq
      rcases Finset.mem_filter.mp hA with ⟨hAH, hbA, htA, hsA⟩
      rcases Finset.mem_filter.mp hB with ⟨hBH, hbB, htB, hsB⟩
      apply Finset.Subset.antisymm
      · apply (href B hBH hbB htB hsB A hAH hbA htA).mp
        intro y hy
        rw [← heq]
        exact hy
      · apply (href A hAH hbA htA hsA B hBH hbB htB).mp
        intro y hy
        rw [heq]
        exact hy

theorem missing_singleton_extension_forces_pair_label (F : Finset (Finset α)) (D : Finset α) (x y : α) (hc : UC F) (hD : D ∈ insert ∅ F) (hmiss : insert y D ∉ F) : ∀ Y ∈ F, Y ⊆ insert x (insert y D) → y ∈ Y → x ∈ Y := by
    intro Y hY hsub hyY
    by_contra hxY
    have hsmall : Y ⊆ insert y D :=
      (Finset.subset_insert_iff_of_notMem hxY).mp hsub
    have heq : Y ∪ D = insert y D := by
      apply Finset.ext
      intro a
      constructor
      · intro ha
        rcases Finset.mem_union.mp ha with haY | haD
        · exact hsmall haY
        · exact Finset.mem_insert.mpr (Or.inr haD)
      · intro ha
        rcases Finset.mem_insert.mp ha with hay | haD
        · rw [hay]
          exact Finset.mem_union.mpr (Or.inl hyY)
        · exact Finset.mem_union.mpr (Or.inr haD)
    apply hmiss
    rw [← heq]
    rcases Finset.mem_insert.mp hD with hd | hd
    · rw [hd, Finset.union_empty]
      exact hY
    · exact hc Y hY D hd

theorem free_boundary_class_unique_saturated_maximum (H S : Finset (Finset α)) (T W A : Finset α) (b t : α) (hc : UC H) (hS : S ⊆ H) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hb : b ∈ T) (hW : W ∈ S) (hbW : b ∈ W) (hlabel : (W ∩ T).erase b = {t}) (hA : A ∈ H) (hbA : b ∉ A) (htA : t ∉ A) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∃ M ∈ H, b ∉ M ∧ t ∉ M ∧ M ∪ W = A ∪ W ∧ (∀ B ∈ H, b ∉ B → t ∉ B → B ∪ W = A ∪ W → B ⊆ M) ∧ ∀ B ∈ H, b ∉ B → t ∉ B → B ∪ W = A ∪ W → ((∀ K ∈ S, K ∩ T = ∅ → (B ∪ K) ∪ W = B ∪ W → K ⊆ B) ↔ B = M) := by
    let C := H.filter (fun B => b ∉ B ∧ t ∉ B ∧ B ∪ W = A ∪ W)
    have hAC : A ∈ C := Finset.mem_filter.mpr ⟨hA, hbA, htA, rfl⟩
    have hbuild : ∀ R : Finset (Finset α), R ⊆ C → ∃ M ∈ C, ∀ B ∈ R, B ⊆ M := by
      intro R
      induction R using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨A, hAC, ?_⟩
        intro B hB
        simp at hB
      | insert B R hBR ih =>
        intro hRC
        have hBC : B ∈ C := hRC (Finset.mem_insert_self B R)
        have hsub : R ⊆ C := by
          intro X hX
          exact hRC (Finset.mem_insert_of_mem hX)
        obtain ⟨M, hMC, hmax⟩ := ih hsub
        rcases Finset.mem_filter.mp hMC with ⟨hMH, hbM, htM, hMW⟩
        rcases Finset.mem_filter.mp hBC with ⟨hBH, hbB, htB, hBW⟩
        refine ⟨M ∪ B, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨hc M hMH B hBH, ?_, ?_, ?_⟩
          · intro h
            exact (Finset.mem_union.mp h).elim hbM hbB
          · intro h
            exact (Finset.mem_union.mp h).elim htM htB
          · rw [Finset.union_assoc, hBW, ← hMW, ← Finset.union_assoc]
            simp
        · intro X hX u hu
          rcases Finset.mem_insert.mp hX with heq | hXR
          · subst X
            exact Finset.mem_union.mpr (Or.inr hu)
          · exact Finset.mem_union.mpr (Or.inl (hmax X hXR hu))
    obtain ⟨M, hMC, hmax⟩ := hbuild C (fun _ h => h)
    rcases Finset.mem_filter.mp hMC with ⟨hMH, hbM, htM, hMW⟩
    have hgreat : ∀ B ∈ H, b ∉ B → t ∉ B → B ∪ W = A ∪ W → B ⊆ M := by
      intro B hB hbB htB hBW
      exact hmax B (Finset.mem_filter.mpr ⟨hB, hbB, htB, hBW⟩)
    have htT : t ∈ T := by
      have ht : t ∈ (W ∩ T).erase b := by
        rw [hlabel]
        simp
      exact (Finset.mem_inter.mp (Finset.mem_erase.mp ht).2).2
    refine ⟨M, hMH, hbM, htM, hMW, hgreat, ?_⟩
    intro B hB hbB htB hBW
    constructor
    · intro hsat
      apply Finset.Subset.antisymm (hgreat B hB hbB htB hBW)
      apply empty_label_saturated_row_dominates_t_free_class H S T W B b t hc hS hgen hb hW hbW hlabel hB hbB htB hsat hsep M hMH hbM htM
      exact hMW.trans hBW.symm
    · intro heq
      subst B
      intro K hK hKT hjoin
      have havoid : ∀ u ∈ T, u ∉ K := by
        intro u hu huK
        have hi : u ∈ K ∩ T := Finset.mem_inter.mpr ⟨huK, hu⟩
        rw [hKT] at hi
        simp at hi
      have hbMK : b ∉ M ∪ K := by
        intro h
        exact (Finset.mem_union.mp h).elim hbM (havoid b hb)
      have htMK : t ∉ M ∪ K := by
        intro h
        exact (Finset.mem_union.mp h).elim htM (havoid t htT)
      have hsub := hgreat (M ∪ K) (hc M hMH K (hS hK)) hbMK htMK (hjoin.trans hMW)
      intro u hu
      exact hsub (Finset.mem_union.mpr (Or.inr hu))

theorem normalized_pair_forced_generator_uniform_residual (F R : Finset (Finset α)) (T D : Finset α) (x y z : α) (hc : UC F) (ht : T.card = 3) (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hD : D ∈ insert ∅ F) (hDT : D ∩ T = ∅) (hmiss : insert y D ∉ F) (hR : R ⊆ F) (hrep : R.biUnion id = insert x (insert y D)) : ∃ Y ∈ R, x ∈ Y ∧ y ∈ Y ∧ Y ∩ T = T.erase z ∧ ∀ K ∈ insert ∅ F, z ∉ K → (T ∪ K).erase z ∉ F → (Y \ (T ∪ K)).Nonempty := by
    have hyrep : y ∈ R.biUnion id := by
      rw [hrep]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
    obtain ⟨Y, hYR, hyY⟩ := Finset.mem_biUnion.mp hyrep
    change y ∈ Y at hyY
    have hsub : Y ⊆ insert x (insert y D) := by
      rw [← hrep]
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨Y, hYR, ha⟩
    have hYF : Y ∈ F := hR hYR
    have hxY : x ∈ Y :=
      missing_singleton_extension_forces_pair_label F D x y hc hD hmiss Y hYF hsub hyY
    have hzY : z ∉ Y := by
      intro hzY
      rcases Finset.mem_insert.mp (hsub hzY) with hzx | hrest
      · exact hxz hzx.symm
      rcases Finset.mem_insert.mp hrest with hzy | hzD
      · exact hyz hzy.symm
      have h : z ∈ D ∩ T := Finset.mem_inter.mpr ⟨hzD, hz⟩
      rw [hDT] at h
      exact Finset.notMem_empty z h
    have htrace : Y ∩ T = T.erase z := by
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨haY, haT⟩ := Finset.mem_inter.mp ha
        exact Finset.mem_erase.mpr ⟨fun e => hzY (e ▸ haY), haT⟩
      · have hsmall : ({x, y} : Finset α) ⊆ Y ∩ T := by
          intro a ha
          rcases Finset.mem_insert.mp ha with hax | hay
          · rw [hax]
            exact Finset.mem_inter.mpr ⟨hxY, hx⟩
          · rw [Finset.mem_singleton.mp hay]
            exact Finset.mem_inter.mpr ⟨hyY, hy⟩
        have hcard := Finset.card_le_card hsmall
        rw [Finset.card_erase_of_mem hz, ht]
        simpa [hxy] using hcard
    refine ⟨Y, hYR, hxY, hyY, htrace, ?_⟩
    intro K hK hzK hmissK
    by_contra hnone
    have heq : Y ∪ K = (T ∪ K).erase z := by
      apply Finset.ext
      intro a
      constructor
      · intro ha
        rcases Finset.mem_union.mp ha with haY | haK
        · have haTK : a ∈ T ∪ K := by
            by_contra hout
            exact hnone ⟨a, Finset.mem_sdiff.mpr ⟨haY, hout⟩⟩
          exact Finset.mem_erase.mpr ⟨fun e => hzY (e ▸ haY), haTK⟩
        · exact Finset.mem_erase.mpr ⟨fun e => hzK (e ▸ haK), Finset.mem_union.mpr (Or.inr haK)⟩
      · intro ha
        obtain ⟨hnez, haTK⟩ := Finset.mem_erase.mp ha
        rcases Finset.mem_union.mp haTK with haT | haK
        · have haYT : a ∈ Y ∩ T := by
            rw [htrace]
            exact Finset.mem_erase.mpr ⟨hnez, haT⟩
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp haYT).1)
        · exact Finset.mem_union.mpr (Or.inr haK)
    apply hmissK
    rw [← heq]
    rcases Finset.mem_insert.mp hK with hk | hk
    · rw [hk, Finset.union_empty]
      exact hYF
    · exact hc Y hYF K hk

theorem third_point_generator_transports_free_class_saturation (H S : Finset (Finset α)) (T W C U : Finset α) (b t z : α) (hc : UC H) (hS : S ⊆ H) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hb : b ∈ T) (hz : z ∈ T) (hW : W ∈ S) (hbW : b ∈ W) (hlabel : (W ∩ T).erase b = {t}) (hzC : z ∉ C) (hWC : W ⊆ C) (hU : U ∈ H) (hbU : b ∉ U) (htU : t ∉ U) (hupper : U ∪ W = insert z C) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun P Q : Finset α => P ∈ S ∧ Q ∈ S ∧ ((P ∩ Q) \ T).Nonempty ∧ (a ∉ P ∨ c ∉ P) ∧ (a ∉ Q ∨ c ∉ Q)) X Y) : ∃ Z ∈ S, z ∈ Z ∧ Z ⊆ U ∧ Z ∩ W = ∅ ∧ ∀ A ∈ H, b ∉ A → t ∉ A → A ∪ W = C → A ∪ Z = insert z A ∧ insert z A ∈ H ∧ insert z A ∪ W = insert z C ∧ ((∀ K ∈ S, K ∩ T = ∅ → (A ∪ K) ∪ W = C → K ⊆ A) ↔ (∀ K ∈ S, K ∩ T = ∅ → (insert z A ∪ K) ∪ W = insert z C → K ⊆ insert z A)) := by
    have hzW : z ∉ W := by
      intro h
      exact hzC (hWC h)
    have hzb : z ≠ b := by
      intro h
      exact hzW (h.symm ▸ hbW)
    have hzU : z ∈ U := by
      have h : z ∈ U ∪ W := by
        rw [hupper]
        exact Finset.mem_insert_self z C
      exact (Finset.mem_union.mp h).resolve_right hzW
    obtain ⟨R, hRS, hR⟩ := (hgen U).mp hU
    have hzR : z ∈ R.biUnion id := by
      rw [hR]
      exact hzU
    obtain ⟨Z, hZR, hzZ⟩ := Finset.mem_biUnion.mp hzR
    change z ∈ Z at hzZ
    have hZS : Z ∈ S := hRS hZR
    have hZU : Z ⊆ U := by
      intro x hx
      rw [← hR]
      exact Finset.mem_biUnion.mpr ⟨Z, hZR, hx⟩
    have hbZ : b ∉ Z := by
      intro h
      exact hbU (hZU h)
    have htZ : t ∉ Z := by
      intro h
      exact htU (hZU h)
    have hdis : ∀ x ∈ Z, x ∉ W := by
      intro x hxZ hxW
      have hxT : x ∉ T := by
        intro hx
        have hxb : x ≠ b := by
          intro heq
          subst x
          exact hbZ hxZ
        have hm : x ∈ (W ∩ T).erase b := by
          exact Finset.mem_erase.mpr ⟨hxb, Finset.mem_inter.mpr ⟨hxW, hx⟩⟩
        rw [hlabel] at hm
        have heq : x = t := Finset.mem_singleton.mp hm
        subst x
        exact htZ hxZ
      apply hsep z hz b hb hzb Z hZS W hW hzZ hbZ hbW hzW
      apply Relation.ReflTransGen.single
      exact ⟨hZS, hW, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxZ, hxW⟩, hxT⟩⟩, Or.inr hbZ, Or.inl hzW⟩
    have hZW : Z ∩ W = ∅ := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨hxZ, hxW⟩ := Finset.mem_inter.mp hx
        exact (hdis x hxZ hxW).elim
      · intro hx
        exact (Finset.notMem_empty x hx).elim
    have hjoin : ∀ X K D : Finset α, X ∪ W = D → ((X ∪ K) ∪ W = D ↔ K ⊆ D) := by
      intro X K D hX
      constructor
      · intro heq x hx
        rw [← heq]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx)))
      · intro hKD
        apply Finset.Subset.antisymm
        · intro x hx
          rcases Finset.mem_union.mp hx with hxXK | hxW
          · rcases Finset.mem_union.mp hxXK with hxX | hxK
            · rw [← hX]
              exact Finset.mem_union.mpr (Or.inl hxX)
            · exact hKD hxK
          · rw [← hX]
            exact Finset.mem_union.mpr (Or.inr hxW)
        · intro x hx
          rw [← hX] at hx
          rcases Finset.mem_union.mp hx with hxX | hxW
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hxX)))
          · exact Finset.mem_union.mpr (Or.inr hxW)
    have hdrop : ∀ K D : Finset α, K ∩ T = ∅ → (K ⊆ insert z D ↔ K ⊆ D) := by
      intro K D hKT
      constructor
      · intro hsub x hx
        rcases Finset.mem_insert.mp (hsub hx) with heq | hxD
        · subst x
          have hm : z ∈ K ∩ T := Finset.mem_inter.mpr ⟨hx, hz⟩
          rw [hKT] at hm
          exact (Finset.notMem_empty z hm).elim
        · exact hxD
      · intro hsub x hx
        exact Finset.mem_insert.mpr (Or.inr (hsub hx))
    refine ⟨Z, hZS, hzZ, hZU, hZW, ?_⟩
    intro A hA hbA htA hAW
    have hAZ : A ∪ Z = insert z A := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxA | hxZ
        · exact Finset.mem_insert.mpr (Or.inr hxA)
        · have hm : x ∈ U ∪ W := Finset.mem_union.mpr (Or.inl (hZU hxZ))
          rw [hupper] at hm
          rcases Finset.mem_insert.mp hm with heq | hxC
          · exact Finset.mem_insert.mpr (Or.inl heq)
          · rw [← hAW] at hxC
            have hxA := (Finset.mem_union.mp hxC).resolve_right (hdis x hxZ)
            exact Finset.mem_insert.mpr (Or.inr hxA)
      · intro hx
        rcases Finset.mem_insert.mp hx with heq | hxA
        · subst x
          exact Finset.mem_union.mpr (Or.inr hzZ)
        · exact Finset.mem_union.mpr (Or.inl hxA)
    have hiH : insert z A ∈ H := by
      rw [← hAZ]
      exact hc A hA Z (hS hZS)
    have hiW : insert z A ∪ W = insert z C := by
      rw [← hAW]
      apply Finset.ext
      intro x
      simp only [Finset.mem_union, Finset.mem_insert, or_assoc]
    refine ⟨hAZ, hiH, hiW, ?_⟩
    constructor
    · intro hsat K hK hKT hKW
      have hKi := (hjoin (insert z A) K (insert z C) hiW).mp hKW
      have hKC := (hdrop K C hKT).mp hKi
      have hlow := (hjoin A K C hAW).mpr hKC
      exact (hdrop K A hKT).mpr (hsat K hK hKT hlow)
    · intro hsat K hK hKT hKW
      have hKC := (hjoin A K C hAW).mp hKW
      have hKi := (hdrop K C hKT).mpr hKC
      have hupp := (hjoin (insert z A) K (insert z C) hiW).mpr hKi
      exact (hdrop K A hKT).mp (hsat K hK hKT hupp)

theorem paired_boundary_classes_force_upper_erasure (H S : Finset (Finset α)) (T W A B : Finset α) (b t z : α) (hc : UC H) (hS : S ⊆ H) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hT : T = {b,t,z}) (hbz : b ≠ z) (htz : t ≠ z) (hW : W ∈ S) (hlabel : W ∩ T = {b,t}) (hA : A ∈ H) (hAT : A ∩ T = ∅) (hB : B ∈ H) (hBT : B ∩ T = {z}) (hjoin : B ∪ W = insert z (A ∪ W)) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : B.erase z ∈ H := by
    have hbT : b ∈ T := by simp [hT]
    have hzT : z ∈ T := by simp [hT]
    have hbW : b ∈ W := by
      have h : b ∈ W ∩ T := by simp [hlabel]
      exact (Finset.mem_inter.mp h).1
    have hzW : z ∉ W := by
      intro h
      have hm : z ∈ W ∩ T := Finset.mem_inter.mpr ⟨h, hzT⟩
      rw [hlabel] at hm
      rcases Finset.mem_insert.mp hm with he | he
      · exact hbz he.symm
      · exact htz (Finset.mem_singleton.mp he).symm
    have hbB : b ∉ B := by
      intro h
      have hm : b ∈ B ∩ T := Finset.mem_inter.mpr ⟨h, hbT⟩
      rw [hBT] at hm
      exact hbz (Finset.mem_singleton.mp hm)
    have houtA : ∀ x ∈ A, x ∉ T := by
      intro x hx hxT
      have hm : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
      rw [hAT] at hm
      exact Finset.notMem_empty x hm
    obtain ⟨RA, hRAS, hRA⟩ := (hgen A).mp hA
    obtain ⟨RB, hRBS, hRB⟩ := (hgen B).mp hB
    apply (hgen (B.erase z)).mpr
    refine ⟨S.filter (fun K => K ⊆ B.erase z), Finset.filter_subset _ _, ?_⟩
    apply Finset.Subset.antisymm
    · apply Finset.biUnion_subset.mpr
      intro K hK
      exact (Finset.mem_filter.mp hK).2
    · intro p hp
      obtain ⟨hpz, hpB⟩ := Finset.mem_erase.mp hp
      have hpT : p ∉ T := by
        intro h
        have hm : p ∈ B ∩ T := Finset.mem_inter.mpr ⟨hpB, h⟩
        rw [hBT] at hm
        exact hpz (Finset.mem_singleton.mp hm)
      have hpRB : p ∈ RB.biUnion id := by
        rw [hRB]
        exact hpB
      obtain ⟨Z, hZRB, hpZ⟩ := Finset.mem_biUnion.mp hpRB
      change p ∈ Z at hpZ
      have hZS : Z ∈ S := hRBS hZRB
      have hZB : Z ⊆ B := by
        rw [← hRB]
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨Z, hZRB, hx⟩
      by_cases hzZ : z ∈ Z
      · have hbZ : b ∉ Z := fun h => hbB (hZB h)
        have hno := hsep z hzT b hbT hbz.symm Z hZS W hW hzZ hbZ hbW hzW
        let r : Finset α → Finset α → Prop := fun U V =>
          U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧
          (z ∉ U ∨ b ∉ U) ∧ (z ∉ V ∨ b ∉ V)
        have hpW : p ∉ W := by
          intro h
          have hedge : r Z W :=
            ⟨hZS, hW, ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpZ, h⟩, hpT⟩⟩,
              Or.inr hbZ, Or.inl hzW⟩
          exact hno (Relation.ReflTransGen.single hedge)
        have hpAW : p ∈ A ∪ W := by
          have hm : p ∈ B ∪ W := Finset.mem_union.mpr (Or.inl hpB)
          rw [hjoin] at hm
          exact (Finset.mem_insert.mp hm).resolve_left hpz
        have hpA : p ∈ A := (Finset.mem_union.mp hpAW).resolve_right hpW
        have hpRA : p ∈ RA.biUnion id := by
          rw [hRA]
          exact hpA
        obtain ⟨K, hKRA, hpK⟩ := Finset.mem_biUnion.mp hpRA
        change p ∈ K at hpK
        have hKS : K ∈ S := hRAS hKRA
        have hKA : K ⊆ A := by
          rw [← hRA]
          intro x hx
          exact Finset.mem_biUnion.mpr ⟨K, hKRA, hx⟩
        have hzK : z ∉ K := fun h => houtA z (hKA h) hzT
        have hZK : r Z K :=
          ⟨hZS, hKS, ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpZ, hpK⟩, hpT⟩⟩,
            Or.inr hbZ, Or.inl hzK⟩
        have hKB : K ⊆ B := by
          intro q hqK
          by_contra hqB
          have hqA : q ∈ A := hKA hqK
          have hqT : q ∉ T := houtA q hqA
          have hqBW : q ∈ B ∪ W := by
            rw [hjoin]
            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hqA)))
          have hqW : q ∈ W := (Finset.mem_union.mp hqBW).resolve_left hqB
          have hKW : r K W :=
            ⟨hKS, hW, ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hqK, hqW⟩, hqT⟩⟩,
              Or.inl hzK, Or.inl hzW⟩
          exact hno (Relation.ReflTransGen.tail (Relation.ReflTransGen.single hZK) hKW)
        have hKer : K ⊆ B.erase z := by
          intro q hq
          exact Finset.mem_erase.mpr ⟨fun e => hzK (e ▸ hq), hKB hq⟩
        exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hKS, hKer⟩, hpK⟩
      · have hZer : Z ⊆ B.erase z := by
          intro q hq
          exact Finset.mem_erase.mpr ⟨fun e => hzZ (e ▸ hq), hZB hq⟩
        exact Finset.mem_biUnion.mpr ⟨Z, Finset.mem_filter.mpr ⟨hZS, hZer⟩, hpZ⟩

theorem upper_generator_uniform_lower_extension (H S : Finset (Finset α)) (T W B : Finset α) (b t z : α) (hc : UC H) (hS : S ⊆ H) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hT : T = {b,t,z}) (hbz : b ≠ z) (htz : t ≠ z) (hW : W ∈ S) (hlabel : W ∩ T = {b,t}) (hB : B ∈ H) (hBT : B ∩ T = {z}) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∃ Z ∈ S, z ∈ Z ∧ Z ⊆ B ∧ Z ∩ W = ∅ ∧ ∀ A ∈ H, A ∩ T = ∅ → B ⊆ insert z (A ∪ W) → A ∪ Z = insert z A ∧ insert z A ∈ H := by
    have hbT : b ∈ T := by simp [hT]
    have hzT : z ∈ T := by simp [hT]
    have hbW : b ∈ W := by
      have hm : b ∈ W ∩ T := by simp [hlabel]
      exact (Finset.mem_inter.mp hm).1
    have hzW : z ∉ W := by
      intro h
      have hm : z ∈ W ∩ T := Finset.mem_inter.mpr ⟨h, hzT⟩
      rw [hlabel] at hm
      rcases Finset.mem_insert.mp hm with he | he
      · exact hbz he.symm
      · exact htz (Finset.mem_singleton.mp he).symm
    have hzB : z ∈ B := by
      have hm : z ∈ B ∩ T := by simp [hBT]
      exact (Finset.mem_inter.mp hm).1
    have hbB : b ∉ B := by
      intro h
      have hm : b ∈ B ∩ T := Finset.mem_inter.mpr ⟨h, hbT⟩
      rw [hBT] at hm
      exact hbz (Finset.mem_singleton.mp hm)
    obtain ⟨R, hRS, hR⟩ := (hgen B).mp hB
    have hzR : z ∈ R.biUnion id := by
      rw [hR]
      exact hzB
    obtain ⟨Z, hZR, hzZ⟩ := Finset.mem_biUnion.mp hzR
    change z ∈ Z at hzZ
    have hZS : Z ∈ S := hRS hZR
    have hZB : Z ⊆ B := by
      rw [← hR]
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨Z, hZR, hx⟩
    have hbZ : b ∉ Z := fun h => hbB (hZB h)
    have hno := hsep z hzT b hbT hbz.symm Z hZS W hW hzZ hbZ hbW hzW
    have hdis : ∀ p ∈ Z, p ∉ W := by
      intro p hpZ hpW
      have hpT : p ∉ T := by
        intro h
        have hm : p ∈ B ∩ T := Finset.mem_inter.mpr ⟨hZB hpZ, h⟩
        rw [hBT] at hm
        have he : p = z := Finset.mem_singleton.mp hm
        exact hzW (he ▸ hpW)
      apply hno
      apply Relation.ReflTransGen.single
      exact ⟨hZS, hW, ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpZ, hpW⟩, hpT⟩⟩, Or.inr hbZ, Or.inl hzW⟩
    have hZW : Z ∩ W = ∅ := by
      apply Finset.ext
      intro p
      constructor
      · intro hp
        obtain ⟨hpZ, hpW⟩ := Finset.mem_inter.mp hp
        exact False.elim (hdis p hpZ hpW)
      · intro hp
        exact False.elim (Finset.notMem_empty p hp)
    refine ⟨Z, hZS, hzZ, hZB, hZW, ?_⟩
    intro A hA hAT hcover
    have heq : A ∪ Z = insert z A := by
      apply Finset.ext
      intro p
      constructor
      · intro hp
        rcases Finset.mem_union.mp hp with hpA | hpZ
        · exact Finset.mem_insert.mpr (Or.inr hpA)
        · rcases Finset.mem_insert.mp (hcover (hZB hpZ)) with he | hpAW
          · exact Finset.mem_insert.mpr (Or.inl he)
          · have hpA : p ∈ A := (Finset.mem_union.mp hpAW).resolve_right (hdis p hpZ)
            exact Finset.mem_insert.mpr (Or.inr hpA)
      · intro hp
        rcases Finset.mem_insert.mp hp with he | hpA
        · subst p
          exact Finset.mem_union.mpr (Or.inr hzZ)
        · exact Finset.mem_union.mpr (Or.inl hpA)
    refine ⟨heq, ?_⟩
    rw [← heq]
    exact hc A hA Z (hS hZS)

theorem paired_free_boundary_upper_erase_generator_cover (H S : Finset (Finset α)) (T W A B : Finset α) (b t z : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hT : T = {b, t, z}) (hbz : b ≠ z) (htz : t ≠ z) (hW : W ∈ S) (hbW : b ∈ W) (hzW : z ∉ W) (hA : A ∈ H) (hzA : z ∉ A) (hbA : b ∉ A) (hB : B ∈ H) (hbB : b ∉ B) (htB : t ∉ B) (hpair : B ∪ W = insert z (A ∪ W)) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∀ x ∈ B.erase z, ∃ K ∈ S, x ∈ K ∧ K ⊆ B.erase z := by
    intro x hx
    obtain ⟨hxz, hxB⟩ := Finset.mem_erase.mp hx
    have hb : b ∈ T := by simp [hT]
    have ht : t ∈ T := by simp [hT]
    have hz : z ∈ T := by simp [hT]
    have hout : ∀ y : α, y ≠ b → y ≠ t → y ≠ z → y ∉ T := by
      intro y hyb hyt hyz
      simp [hT, hyb, hyt, hyz]
    have hxT : x ∉ T := by
      apply hout x _ _ hxz
      · intro e
        subst x
        exact hbB hxB
      · intro e
        subst x
        exact htB hxB
    have hcover : ∀ D ∈ H, x ∈ D → ∃ K ∈ S, x ∈ K ∧ K ⊆ D := by
      intro D hD hxD
      obtain ⟨R, hRS, hR⟩ := (hgen D).mp hD
      have hxR : x ∈ R.biUnion id := by
        rw [hR]
        exact hxD
      obtain ⟨K, hKR, hxK⟩ := Finset.mem_biUnion.mp hxR
      refine ⟨K, hRS hKR, hxK, ?_⟩
      intro y hy
      rw [← hR]
      exact Finset.mem_biUnion.mpr ⟨K, hKR, hy⟩
    obtain ⟨Z, hZS, hxZ, hZB⟩ := hcover B hB hxB
    by_cases hzZ : z ∈ Z
    · have hbZ : b ∉ Z := fun h => hbB (hZB h)
      have htZ : t ∉ Z := fun h => htB (hZB h)
      have hxW : x ∉ W := by
        intro h
        apply hsep z hz b hb hbz.symm Z hZS W hW hzZ hbZ hbW hzW
        apply Relation.ReflTransGen.single
        exact ⟨hZS, hW, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxZ, h⟩, hxT⟩⟩, Or.inr hbZ, Or.inl hzW⟩
      have hxAW : x ∈ A ∪ W := by
        have h : x ∈ B ∪ W := Finset.mem_union.mpr (Or.inl hxB)
        rw [hpair] at h
        exact (Finset.mem_insert.mp h).resolve_left hxz
      have hxA : x ∈ A := (Finset.mem_union.mp hxAW).resolve_right hxW
      obtain ⟨G, hGS, hxG, hGA⟩ := hcover A hA hxA
      have hzG : z ∉ G := fun h => hzA (hGA h)
      have hbG : b ∉ G := fun h => hbA (hGA h)
      have hZG : ((Z ∩ G) \ T).Nonempty := by
        exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxZ, hxG⟩, hxT⟩⟩
      have htG : t ∉ G := by
        intro h
        apply hsep z hz t ht htz.symm Z hZS G hGS hzZ htZ h hzG
        apply Relation.ReflTransGen.single
        exact ⟨hZS, hGS, hZG, Or.inr htZ, Or.inl hzG⟩
      refine ⟨G, hGS, hxG, ?_⟩
      intro y hyG
      have hyz : y ≠ z := by
        intro e
        subst y
        exact hzG hyG
      have hyT : y ∉ T := by
        apply hout y _ _ hyz
        · intro e
          subst y
          exact hbG hyG
        · intro e
          subst y
          exact htG hyG
      have hyBW : y ∈ B ∪ W := by
        rw [hpair]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (hGA hyG))))
      apply Finset.mem_erase.mpr
      refine ⟨hyz, ?_⟩
      rcases Finset.mem_union.mp hyBW with hyB | hyW
      · exact hyB
      · exfalso
        apply hsep z hz b hb hbz.symm Z hZS W hW hzZ hbZ hbW hzW
        refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single (b := G) ?_) ?_
        · exact ⟨hZS, hGS, hZG, Or.inr hbZ, Or.inl hzG⟩
        · exact ⟨hGS, hW, ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hyG, hyW⟩, hyT⟩⟩, Or.inl hzG, Or.inl hzW⟩
    · refine ⟨Z, hZS, hxZ, ?_⟩
      intro y hyZ
      apply Finset.mem_erase.mpr
      refine ⟨?_, hZB hyZ⟩
      intro e
      subst y
      exact hzZ hyZ

theorem unsupported_upper_point_excludes_all_z_free_subrows (H S : Finset (Finset α)) (T W B : Finset α) (b t z p : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hT : T = {b,t,z}) (hbz : b ≠ z) (htz : t ≠ z) (hW : W ∈ S) (hlabel : W ∩ T = {b,t}) (hB : B ∈ H) (hBT : B ∩ T = {z}) (hp : p ∈ B.erase z) (hunsupported : ∀ K ∈ S, K ⊆ B.erase z → p ∉ K) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : p ∉ W ∧ ∀ A ∈ H, z ∉ A → A ⊆ B ∪ W → p ∉ A := by
    obtain ⟨hpz, hpB⟩ := Finset.mem_erase.mp hp
    have hb : b ∈ T := by simp [hT]
    have ht : t ∈ T := by simp [hT]
    have hz : z ∈ T := by simp [hT]
    have hpT : p ∉ T := by
      intro h
      have hm : p ∈ B ∩ T := Finset.mem_inter.mpr ⟨hpB, h⟩
      rw [hBT] at hm
      exact hpz (Finset.mem_singleton.mp hm)
    have hbW : b ∈ W := by
      have hm : b ∈ W ∩ T := by rw [hlabel]; simp
      exact (Finset.mem_inter.mp hm).1
    have hzW : z ∉ W := by
      intro h
      have hm : z ∈ W ∩ T := Finset.mem_inter.mpr ⟨h, hz⟩
      rw [hlabel] at hm
      simp [hbz.symm, htz.symm] at hm
    have hcover : ∀ D ∈ H, p ∈ D → ∃ K ∈ S, p ∈ K ∧ K ⊆ D := by
      intro D hD hpD
      obtain ⟨R, hRS, hR⟩ := (hgen D).mp hD
      have hpR : p ∈ R.biUnion id := by
        rw [hR]
        exact hpD
      obtain ⟨K, hKR, hpK⟩ := Finset.mem_biUnion.mp hpR
      refine ⟨K, hRS hKR, hpK, ?_⟩
      intro y hy
      rw [← hR]
      exact Finset.mem_biUnion.mpr ⟨K, hKR, hy⟩
    obtain ⟨Z, hZS, hpZ, hZB⟩ := hcover B hB hpB
    have hzZ : z ∈ Z := by
      by_contra h
      apply hunsupported Z hZS _ hpZ
      intro y hy
      have hyz : y ≠ z := by
        intro e
        subst y
        exact h hy
      exact Finset.mem_erase.mpr ⟨hyz, hZB hy⟩
    have hbZ : b ∉ Z := by
      intro h
      have hm : b ∈ B ∩ T := Finset.mem_inter.mpr ⟨hZB h, hb⟩
      rw [hBT] at hm
      exact hbz (Finset.mem_singleton.mp hm)
    have htZ : t ∉ Z := by
      intro h
      have hm : t ∈ B ∩ T := Finset.mem_inter.mpr ⟨hZB h, ht⟩
      rw [hBT] at hm
      exact htz (Finset.mem_singleton.mp hm)
    constructor
    · intro hpW
      apply hsep z hz b hb hbz.symm Z hZS W hW hzZ hbZ hbW hzW
      apply Relation.ReflTransGen.single
      exact ⟨hZS, hW, ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpZ, hpW⟩, hpT⟩⟩, Or.inr hbZ, Or.inl hzW⟩
    · intro A hA hzA hABW hpA
      obtain ⟨G, hGS, hpG, hGA⟩ := hcover A hA hpA
      have hzG : z ∉ G := fun h => hzA (hGA h)
      have hZG : ((Z ∩ G) \ T).Nonempty := by
        exact ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpZ, hpG⟩, hpT⟩⟩
      have hbG : b ∉ G := by
        intro h
        apply hsep z hz b hb hbz.symm Z hZS G hGS hzZ hbZ h hzG
        apply Relation.ReflTransGen.single
        exact ⟨hZS, hGS, hZG, Or.inr hbZ, Or.inl hzG⟩
      have htG : t ∉ G := by
        intro h
        apply hsep z hz t ht htz.symm Z hZS G hGS hzZ htZ h hzG
        apply Relation.ReflTransGen.single
        exact ⟨hZS, hGS, hZG, Or.inr htZ, Or.inl hzG⟩
      refine hunsupported G hGS ?_ hpG
      intro y hyG
      have hyz : y ≠ z := by
        intro e
        subst y
        exact hzG hyG
      apply Finset.mem_erase.mpr
      refine ⟨hyz, ?_⟩
      rcases Finset.mem_union.mp (hABW (hGA hyG)) with hyB | hyW
      · exact hyB
      · have hyT : y ∉ T := by
          intro h
          have hm : y ∈ W ∩ T := Finset.mem_inter.mpr ⟨hyW, h⟩
          rw [hlabel] at hm
          rcases Finset.mem_insert.mp hm with e | hm
          · subst y
            exact hbG hyG
          · have e := Finset.mem_singleton.mp hm
            subst y
            exact htG hyG
        exfalso
        apply hsep z hz b hb hbz.symm Z hZS W hW hzZ hbZ hbW hzW
        refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single (b := G) ?_) ?_
        · exact ⟨hZS, hGS, hZG, Or.inr hbZ, Or.inl hzG⟩
        · exact ⟨hGS, hW, ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hyG, hyW⟩, hyT⟩⟩, Or.inl hzG, Or.inl hzW⟩

theorem missing_upper_erasure_uniform_boundary_obstruction (H S : Finset (Finset α)) (T W B : Finset α) (b t z : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hT : T = {b,t,z}) (hbz : b ≠ z) (htz : t ≠ z) (hW : W ∈ S) (hbW : b ∈ W) (hzW : z ∉ W) (hB : B ∈ H) (hbB : b ∉ B) (htB : t ∉ B) (hmiss : B.erase z ∉ H) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∃ p ∈ B \ insert z W, ∀ A ∈ H, z ∉ A → A ⊆ B ∪ W → p ∉ A := by
    let R := S.filter (fun K => K ⊆ B.erase z)
    have huncovered : ∃ p ∈ B.erase z, p ∉ R.biUnion id := by
      by_contra h
      apply hmiss
      apply (hgen (B.erase z)).mpr
      refine ⟨R, ?_, Finset.Subset.antisymm ?_ ?_⟩
      · intro K hK
        exact (Finset.mem_filter.mp hK).1
      · intro x hx
        obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hx
        change x ∈ K at hxK
        exact (Finset.mem_filter.mp hK).2 hxK
      · intro x hx
        by_contra hxR
        exact h ⟨x, hx, hxR⟩
    obtain ⟨p, hp, hpR⟩ := huncovered
    obtain ⟨hpz, hpB⟩ := Finset.mem_erase.mp hp
    have hbT : b ∈ T := by simp [hT]
    have hzT : z ∈ T := by simp [hT]
    have hpT : p ∉ T := by
      intro h
      rw [hT] at h
      rcases Finset.mem_insert.mp h with e | h
      · exact hbB (e ▸ hpB)
      rcases Finset.mem_insert.mp h with e | h
      · exact htB (e ▸ hpB)
      · exact hpz (Finset.mem_singleton.mp h)
    have hthrough : ∀ X ∈ H, p ∈ X → ∃ K ∈ S, p ∈ K ∧ K ⊆ X := by
      intro X hX hpX
      obtain ⟨Q, hQS, hQ⟩ := (hgen X).mp hX
      have hpQ : p ∈ Q.biUnion id := by
        rw [hQ]
        exact hpX
      obtain ⟨K, hKQ, hpK⟩ := Finset.mem_biUnion.mp hpQ
      refine ⟨K, hQS hKQ, hpK, ?_⟩
      rw [← hQ]
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨K, hKQ, hx⟩
    obtain ⟨Z, hZS, hpZ, hZB⟩ := hthrough B hB hpB
    have hzZ : z ∈ Z := by
      by_contra hz
      have hsub : Z ⊆ B.erase z := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨?_, hZB hx⟩
        intro e
        exact hz (e ▸ hx)
      exact hpR (Finset.mem_biUnion.mpr ⟨Z, Finset.mem_filter.mpr ⟨hZS, hsub⟩, hpZ⟩)
    have hbZ : b ∉ Z := fun h => hbB (hZB h)
    have hno := hsep z hzT b hbT hbz.symm Z hZS W hW hzZ hbZ hbW hzW
    have hpW : p ∉ W := by
      intro h
      apply hno
      apply Relation.ReflTransGen.single
      exact ⟨hZS, hW, ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpZ, h⟩, hpT⟩⟩, Or.inr hbZ, Or.inl hzW⟩
    refine ⟨p, Finset.mem_sdiff.mpr ⟨hpB, ?_⟩, ?_⟩
    · intro h
      rcases Finset.mem_insert.mp h with e | h
      · exact hpz e
      · exact hpW h
    · intro A hA hzA hsub hpA
      obtain ⟨K, hKS, hpK, hKA⟩ := hthrough A hA hpA
      have hzK : z ∉ K := fun h => hzA (hKA h)
      have hpZK : ((Z ∩ K) \ T).Nonempty :=
        ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpZ, hpK⟩, hpT⟩⟩
      have hpath : Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (z ∉ U ∨ b ∉ U) ∧ (z ∉ V ∨ b ∉ V)) Z K := by
        apply Relation.ReflTransGen.single
        exact ⟨hZS, hKS, hpZK, Or.inr hbZ, Or.inl hzK⟩
      have hKB : K ⊆ B.erase z := by
        intro x hxK
        have hxz : x ≠ z := by
          intro e
          exact hzK (e ▸ hxK)
        refine Finset.mem_erase.mpr ⟨hxz, ?_⟩
        by_cases hxB : x ∈ B
        · exact hxB
        have hxW : x ∈ W := (Finset.mem_union.mp (hsub (hKA hxK))).resolve_left hxB
        have hxZ : x ∉ Z := fun h => hxB (hZB h)
        have hxT : x ∉ T := by
          intro h
          apply hsep z hzT x h hxz.symm Z hZS K hKS hzZ hxZ hxK hzK
          apply Relation.ReflTransGen.single
          exact ⟨hZS, hKS, hpZK, Or.inr hxZ, Or.inl hzK⟩
        exfalso
        apply hno
        refine Relation.ReflTransGen.tail hpath ?_
        exact ⟨hKS, hW, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxK, hxW⟩, hxT⟩⟩, Or.inl hzK, Or.inl hzW⟩
      exact hpR (Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hKS, hKB⟩, hpK⟩)

theorem failed_upper_erasure_uniform_boundary_obstruction (H S : Finset (Finset α)) (T B : Finset α) (b t z : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hT : T = {b,t,z}) (hbz : b ≠ z) (htz : t ≠ z) (hB : B ∈ H) (hBT : B ∩ T = {z}) (hfail : B.erase z ∉ H) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∃ p ∈ B.erase z, (∀ K ∈ S, K ⊆ B.erase z → p ∉ K) ∧ ∀ W ∈ S, W ∩ T = {b,t} → p ∉ W ∧ ∀ A ∈ H, z ∉ A → A ⊆ B ∪ W → p ∉ A := by
    let R := S.filter (fun K => K ⊆ B.erase z)
    have hRS : R ⊆ S := Finset.filter_subset _ _
    have hpoint : ∃ p ∈ B.erase z, p ∉ R.biUnion id := by
      by_contra hn
      apply hfail
      apply (hgen (B.erase z)).mpr
      refine ⟨R, hRS, Finset.Subset.antisymm ?_ ?_⟩
      · intro p hp
        obtain ⟨K, hKR, hpK⟩ := Finset.mem_biUnion.mp hp
        have hsub : K ⊆ B.erase z := (Finset.mem_filter.mp hKR).2
        exact hsub hpK
      · intro p hp
        by_contra hmiss
        exact hn ⟨p, hp, hmiss⟩
    obtain ⟨p, hp, hmiss⟩ := hpoint
    have hunsupported : ∀ K ∈ S, K ⊆ B.erase z → p ∉ K := by
      intro K hKS hsub hpK
      apply hmiss
      have hKR : K ∈ R := Finset.mem_filter.mpr ⟨hKS, hsub⟩
      exact Finset.mem_biUnion.mpr ⟨K, hKR, hpK⟩
    refine ⟨p, hp, hunsupported, ?_⟩
    intro W hW hlabel
    exact unsupported_upper_point_excludes_all_z_free_subrows H S T W B b t z p hgen hT hbz htz hW hlabel hB hBT hp hunsupported hsep

theorem missing_erasure_selects_boundary_independent_unsupported_point (H S : Finset (Finset α)) (B : Finset α) (z : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hmiss : B.erase z ∉ H) : ∃ p ∈ B.erase z, ∀ K ∈ S, K ⊆ B.erase z → p ∉ K := by
    let R := S.filter (fun K => K ⊆ B.erase z)
    have huncovered : ∃ p ∈ B.erase z, p ∉ R.biUnion id := by
      by_contra h
      apply hmiss
      apply (hgen (B.erase z)).mpr
      refine ⟨R, ?_, Finset.Subset.antisymm ?_ ?_⟩
      · exact Finset.filter_subset _ _
      · intro x hx
        obtain ⟨K, hKR, hxK⟩ := Finset.mem_biUnion.mp hx
        change x ∈ K at hxK
        exact (Finset.mem_filter.mp hKR).2 hxK
      · intro x hx
        by_contra hxR
        exact h ⟨x, hx, hxR⟩
    obtain ⟨p, hp, hpR⟩ := huncovered
    refine ⟨p, hp, ?_⟩
    intro K hKS hKB hpK
    apply hpR
    exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hKS, hKB⟩, hpK⟩

theorem unsupported_point_excludes_z_free_boundary_unions (H S : Finset (Finset α)) (T B : Finset α) (z p : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hB : B ∈ H) (hBT : B ∩ T = {z}) (hp : p ∈ B.erase z) (hunsupported : ∀ K ∈ S, K ⊆ B.erase z → p ∉ K) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∀ R ⊆ S, (∀ W ∈ R, z ∉ W ∧ (W ∩ T).Nonempty) → ∀ A ∈ H, z ∉ A → A ⊆ B ∪ R.biUnion id → p ∉ A := by
    have hcover : ∀ X ∈ H, p ∈ X → ∃ G ∈ S, p ∈ G ∧ G ⊆ X := by
      intro X hX hpX
      obtain ⟨U, hUS, hU⟩ := (hgen X).mp hX
      rw [← hU] at hpX
      obtain ⟨G, hGU, hpG⟩ := Finset.mem_biUnion.mp hpX
      refine ⟨G, hUS hGU, hpG, ?_⟩
      intro x hx
      rw [← hU]
      exact Finset.mem_biUnion.mpr ⟨G, hGU, hx⟩
    have honly : ∀ x ∈ B, x ∈ T → x = z := by
      intro x hxB hxT
      have hx : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hxT⟩
      rw [hBT] at hx
      exact Finset.mem_singleton.mp hx
    have hzT : z ∈ T := by
      have hz : z ∈ B ∩ T := by
        rw [hBT]
        exact Finset.mem_singleton.mpr rfl
      exact (Finset.mem_inter.mp hz).2
    have hpB := (Finset.mem_erase.mp hp).2
    have hpT : p ∉ T := by
      intro hpT
      exact (Finset.mem_erase.mp hp).1 (honly p hpB hpT)
    obtain ⟨Z, hZS, hpZ, hZB⟩ := hcover B hB hpB
    have hzZ : z ∈ Z := by
      by_contra hzZ
      refine hunsupported Z hZS ?_ hpZ
      intro x hx
      apply Finset.mem_erase.mpr
      refine ⟨?_, hZB hx⟩
      intro he
      exact hzZ (he ▸ hx)
    intro R hRS hR A hA hzA hsub hpA
    obtain ⟨K, hKS, hpK, hKA⟩ := hcover A hA hpA
    have hzK : z ∉ K := fun hz => hzA (hKA hz)
    have hmeet : ((Z ∩ K) \ T).Nonempty := by
      exact ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpZ, hpK⟩, hpT⟩⟩
    have hneutral : ∀ x ∈ K, x ∉ T := by
      intro x hxK hxT
      have hzx : z ≠ x := by
        intro he
        exact hzK (he.symm ▸ hxK)
      have hxZ : x ∉ Z := by
        intro hxZ
        exact hzx (honly x (hZB hxZ) hxT).symm
      apply hsep z hzT x hxT hzx Z hZS K hKS hzZ hxZ hxK hzK
      apply Relation.ReflTransGen.single
      exact ⟨hZS, hKS, hmeet, Or.inr hxZ, Or.inl hzK⟩
    refine hunsupported K hKS ?_ hpK
    intro x hxK
    have hxz : x ≠ z := by
      intro he
      exact hzK (he ▸ hxK)
    apply Finset.mem_erase.mpr
    refine ⟨hxz, ?_⟩
    rcases Finset.mem_union.mp (hsub (hKA hxK)) with hxB | hxR
    · exact hxB
    · obtain ⟨W, hWR, hxW⟩ := Finset.mem_biUnion.mp hxR
      have hWS := hRS hWR
      obtain ⟨hzW, htrace⟩ := hR W hWR
      obtain ⟨c, hc⟩ := htrace
      obtain ⟨hcW, hcT⟩ := Finset.mem_inter.mp hc
      have hzc : z ≠ c := by
        intro he
        exact hzW (he.symm ▸ hcW)
      have hcZ : c ∉ Z := by
        intro hcZ
        exact hzc (honly c (hZB hcZ) hcT).symm
      have hmeetKW : ((K ∩ W) \ T).Nonempty := by
        exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxK, hxW⟩, hneutral x hxK⟩⟩
      let E : Finset α → Finset α → Prop := fun U V =>
        U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧
        (z ∉ U ∨ c ∉ U) ∧ (z ∉ V ∨ c ∉ V)
      have hZK : E Z K := ⟨hZS, hKS, hmeet, Or.inr hcZ, Or.inl hzK⟩
      have hKW : E K W := ⟨hKS, hWS, hmeetKW, Or.inl hzK, Or.inl hzW⟩
      have hpath : Relation.ReflTransGen E Z W :=
        Relation.ReflTransGen.tail (Relation.ReflTransGen.single hZK) hKW
      exact False.elim (hsep z hzT c hcT hzc Z hZS W hWS hzZ hcZ hcW hzW hpath)

theorem singleton_trace_overlap_forces_boundary_union_disjoint (S R : Finset (Finset α)) (T Z K : Finset α) (z p : α) (hZ : Z ∈ S) (hZT : Z ∩ T = {z}) (hK : K ∈ S) (hzK : z ∉ K) (hpZ : p ∈ Z) (hpK : p ∈ K) (hpT : p ∉ T) (hR : R ⊆ S) (hboundary : ∀ W ∈ R, z ∉ W ∧ (W ∩ T).Nonempty) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : K ∩ T = ∅ ∧ K ∩ R.biUnion id = ∅ := by
    have hzZT : z ∈ Z ∩ T := by
      rw [hZT]
      exact Finset.mem_singleton.mpr rfl
    obtain ⟨hzZ, hzT⟩ := Finset.mem_inter.mp hzZT
    have haway : ∀ a ∈ T, z ≠ a → a ∉ Z := by
      intro a haT hza haZ
      have ha : a ∈ Z ∩ T := Finset.mem_inter.mpr ⟨haZ, haT⟩
      rw [hZT] at ha
      exact hza (Finset.mem_singleton.mp ha).symm
    have hpath : ∀ a : α, a ∉ Z → Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (z ∉ U ∨ a ∉ U) ∧ (z ∉ V ∨ a ∉ V)) Z K := by
      intro a haZ
      apply Relation.ReflTransGen.single
      exact ⟨hZ, hK, ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpZ, hpK⟩, hpT⟩⟩, Or.inr haZ, Or.inl hzK⟩
    have hKT : ∀ a ∈ K, a ∉ T := by
      intro a haK haT
      have hza : z ≠ a := by
        intro heq
        exact hzK (heq.symm ▸ haK)
      have haZ := haway a haT hza
      exact hsep z hzT a haT hza Z hZ K hK hzZ haZ haK hzK (hpath a haZ)
    constructor
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨haK, haT⟩ := Finset.mem_inter.mp ha
      exact hKT a haK haT
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxK, hxR⟩ := Finset.mem_inter.mp hx
      obtain ⟨W, hWR, hxW⟩ := Finset.mem_biUnion.mp hxR
      change x ∈ W at hxW
      obtain ⟨hzW, a, ha⟩ := hboundary W hWR
      obtain ⟨haW, haT⟩ := Finset.mem_inter.mp ha
      have hza : z ≠ a := by
        intro heq
        exact hzW (heq.symm ▸ haW)
      have haZ := haway a haT hza
      apply hsep z hzT a haT hza Z hZ W (hR hWR) hzZ haZ haW hzW
      exact (hpath a haZ).tail ⟨hK, hR hWR, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxK, hxW⟩, hKT x hxK⟩⟩, Or.inl hzK, Or.inl hzW⟩

theorem pointwise_boundary_cover_recovers_upper_erasure (H S : Finset (Finset α)) (T B : Finset α) (z : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hB : B ∈ H) (hBT : B ∩ T = {z}) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) (hcover : ∀ p ∈ B.erase z, ∃ R ⊆ S, (∀ W ∈ R, z ∉ W ∧ (W ∩ T).Nonempty) ∧ ∃ A ∈ H, z ∉ A ∧ A ⊆ B ∪ R.biUnion id ∧ p ∈ A) : B.erase z ∈ H := by
    by_contra hmiss
    obtain ⟨p, hp, hunsupported⟩ :=
      missing_erasure_selects_boundary_independent_unsupported_point H S B z hgen hmiss
    obtain ⟨R, hRS, hboundary, A, hA, hzA, hsub, hpA⟩ := hcover p hp
    exact unsupported_point_excludes_z_free_boundary_unions H S T B z p hgen hB hBT hp hunsupported hsep R hRS hboundary A hA hzA hsub hpA

theorem failed_erasure_simultaneous_generator_and_row_obstruction (H S : Finset (Finset α)) (T B : Finset α) (z : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hB : B ∈ H) (hBT : B ∩ T = {z}) (hfail : B.erase z ∉ H) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∃ p ∈ B.erase z, (∀ K ∈ S, K ⊆ B.erase z → p ∉ K) ∧ ∀ R ⊆ S, (∀ W ∈ R, z ∉ W ∧ (W ∩ T).Nonempty) → (∀ K ∈ S, z ∉ K → p ∈ K → K ∩ T = ∅ ∧ K ∩ R.biUnion id = ∅) ∧ (∀ A ∈ H, z ∉ A → A ⊆ B ∪ R.biUnion id → p ∉ A) := by
    obtain ⟨p, hp, hu⟩ := missing_erasure_selects_boundary_independent_unsupported_point H S B z hgen hfail
    obtain ⟨hpz, hpB⟩ := Finset.mem_erase.mp hp
    have htrace : ∀ x ∈ B, x ∈ T → x = z := by
      intro x hxB hxT
      have hx : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hxT⟩
      rw [hBT] at hx
      exact Finset.mem_singleton.mp hx
    have hpT : p ∉ T := by
      intro h
      exact hpz (htrace p hpB h)
    have hzBT : z ∈ B ∩ T := by
      rw [hBT]
      exact Finset.mem_singleton.mpr rfl
    have hzT := (Finset.mem_inter.mp hzBT).2
    obtain ⟨Q, hQS, hQB⟩ := (hgen B).mp hB
    have hpQ : p ∈ Q.biUnion id := by
      rw [hQB]
      exact hpB
    obtain ⟨Z, hZQ, hpZ⟩ := Finset.mem_biUnion.mp hpQ
    change p ∈ Z at hpZ
    have hZB : Z ⊆ B := by
      intro x hx
      rw [← hQB]
      exact Finset.mem_biUnion.mpr ⟨Z, hZQ, hx⟩
    have hzZ : z ∈ Z := by
      by_contra hn
      have hsub : Z ⊆ B.erase z := by
        intro x hx
        apply Finset.mem_erase.mpr
        refine ⟨?_, hZB hx⟩
        intro heq
        exact hn (heq ▸ hx)
      exact hu Z (hQS hZQ) hsub hpZ
    have hZT : Z ∩ T = {z} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxZ, hxT⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_singleton.mpr (htrace x (hZB hxZ) hxT)
      · intro hx
        have heq := Finset.mem_singleton.mp hx
        subst x
        exact Finset.mem_inter.mpr ⟨hzZ, hzT⟩
    refine ⟨p, hp, hu, ?_⟩
    intro R hR hboundary
    constructor
    · intro K hK hzK hpK
      exact singleton_trace_overlap_forces_boundary_union_disjoint S R T Z K z p (hQS hZQ) hZT hK hzK hpZ hpK hpT hR hboundary hsep
    · exact unsupported_point_excludes_z_free_boundary_unions H S T B z p hgen hB hBT hp hu hsep R hR hboundary

theorem paired_boundary_union_erasure_recovers_lower_class (H S R : Finset (Finset α)) (T A B : Finset α) (z : α) (hc : UC H) (hgen : ∀ X, X ∈ H ↔ ∃ Q ⊆ S, Q.biUnion id = X) (hR : R ⊆ S) (hboundary : ∀ W ∈ R, z ∉ W ∧ (W ∩ T).Nonempty) (hA : A ∈ H) (hzA : z ∉ A) (hB : B ∈ H) (hBT : B ∩ T = {z}) (hpair : B ∪ R.biUnion id = insert z (A ∪ R.biUnion id)) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : B.erase z ∈ H ∧ B.erase z ∩ T = ∅ ∧ B.erase z ∪ R.biUnion id = A ∪ R.biUnion id ∧ insert z (B.erase z) = B := by
    have hD : R.biUnion id ∈ H := (hgen _).2 ⟨R, hR, rfl⟩
    have hzD : z ∉ R.biUnion id := by
      intro hz
      obtain ⟨W, hW, hzW⟩ := Finset.mem_biUnion.mp hz
      exact (hboundary W hW).1 hzW
    have hAD : A ∪ R.biUnion id ∈ H := hc A hA _ hD
    have hzAD : z ∉ A ∪ R.biUnion id := by
      intro hz
      rcases Finset.mem_union.mp hz with h | h
      · exact hzA h
      · exact hzD h
    have hsub : A ∪ R.biUnion id ⊆ B ∪ R.biUnion id := by
      intro x hx
      rw [hpair]
      exact Finset.mem_insert.mpr (Or.inr hx)
    have hcover : B.erase z ⊆ A ∪ R.biUnion id := by
      intro x hx
      obtain ⟨hne, hxB⟩ := Finset.mem_erase.mp hx
      have hxBD : x ∈ B ∪ R.biUnion id := Finset.mem_union.mpr (Or.inl hxB)
      rw [hpair] at hxBD
      exact (Finset.mem_insert.mp hxBD).resolve_left hne
    have herase : B.erase z ∈ H := by
      apply pointwise_boundary_cover_recovers_upper_erasure H S T B z hgen hB hBT hsep
      intro p hp
      exact ⟨R, hR, hboundary, A ∪ R.biUnion id, hAD, hzAD, hsub, hcover hp⟩
    have htrace : B.erase z ∩ T = ∅ := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨hxe, hxT⟩ := Finset.mem_inter.mp hx
        obtain ⟨hne, hxB⟩ := Finset.mem_erase.mp hxe
        have hxBT : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hxB, hxT⟩
        rw [hBT] at hxBT
        exact (hne (Finset.mem_singleton.mp hxBT)).elim
      · intro hx
        exact (Finset.notMem_empty x hx).elim
    have hjoin : B.erase z ∪ R.biUnion id = A ∪ R.biUnion id := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with h | h
        · exact hcover h
        · exact Finset.mem_union.mpr (Or.inr h)
      · intro hx
        have hne : x ≠ z := by
          intro heq
          subst x
          exact hzAD hx
        rcases Finset.mem_union.mp (hsub hx) with h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hne, h⟩))
        · exact Finset.mem_union.mpr (Or.inr h)
    have hzB : z ∈ B := by
      have hzBT : z ∈ B ∩ T := by
        rw [hBT]
        exact Finset.mem_singleton.mpr rfl
      exact (Finset.mem_inter.mp hzBT).1
    exact ⟨herase, htrace, hjoin, Finset.insert_erase hzB⟩

theorem singleton_trace_generator_disjoint_boundary_union (S R : Finset (Finset α)) (T Z : Finset α) (z : α) (hZ : Z ∈ S) (hZT : Z ∩ T = {z}) (hR : R ⊆ S) (hboundary : ∀ W ∈ R, z ∉ W ∧ (W ∩ T).Nonempty) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : Z ∩ R.biUnion id = ∅ := by
    by_contra hn
    obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    obtain ⟨hpZ, hpR⟩ := Finset.mem_inter.mp hp
    obtain ⟨W, hWR, hpW⟩ := Finset.mem_biUnion.mp hpR
    change p ∈ W at hpW
    obtain ⟨hzW, hmeet⟩ := hboundary W hWR
    have hpT : p ∉ T := by
      intro h
      have heq : p ∈ Z ∩ T := Finset.mem_inter.mpr ⟨hpZ, h⟩
      rw [hZT] at heq
      have hpz := Finset.mem_singleton.mp heq
      subst p
      exact hzW hpW
    have hdis := singleton_trace_overlap_forces_boundary_union_disjoint S R T Z W z p hZ hZT (hR hWR) hzW hpZ hpW hpT hR hboundary hsep
    exact hmeet.ne_empty hdis.1

theorem singleton_trace_generator_uniform_boundary_insertion (H S R : Finset (Finset α)) (T B : Finset α) (z : α) (hc : UC H) (hgen : ∀ X, X ∈ H ↔ ∃ Q ⊆ S, Q.biUnion id = X) (hR : R ⊆ S) (hboundary : ∀ W ∈ R, z ∉ W ∧ (W ∩ T).Nonempty) (hB : B ∈ H) (hBT : B ∩ T = {z}) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∃ Z ∈ S, Z ⊆ B ∧ Z ∩ T = {z} ∧ Z ∩ R.biUnion id = ∅ ∧ ∀ A ∈ H, B ⊆ insert z (A ∪ R.biUnion id) → A ∪ Z = insert z A ∧ insert z A ∈ H := by
    have hzBT : z ∈ B ∩ T := by
      rw [hBT]
      exact Finset.mem_singleton.mpr rfl
    obtain ⟨hzB, hzT⟩ := Finset.mem_inter.mp hzBT
    obtain ⟨Q, hQ, hQB⟩ := (hgen B).1 hB
    have hzQ : z ∈ Q.biUnion id := by
      rw [hQB]
      exact hzB
    obtain ⟨Z, hZQ, hzZ⟩ := Finset.mem_biUnion.mp hzQ
    change z ∈ Z at hzZ
    have hZS : Z ∈ S := hQ hZQ
    have hZB : Z ⊆ B := by
      intro x hx
      rw [← hQB]
      exact Finset.mem_biUnion.mpr ⟨Z, hZQ, hx⟩
    have hZT : Z ∩ T = {z} := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨hxZ, hxT⟩ := Finset.mem_inter.mp hx
        have hxBT : x ∈ B ∩ T := Finset.mem_inter.mpr ⟨hZB hxZ, hxT⟩
        rw [hBT] at hxBT
        exact hxBT
      · intro hx
        have heq := Finset.mem_singleton.mp hx
        subst x
        exact Finset.mem_inter.mpr ⟨hzZ, hzT⟩
    have hZD : Z ∩ R.biUnion id = ∅ :=
      singleton_trace_generator_disjoint_boundary_union S R T Z z hZS hZT hR hboundary hsep
    have hZH : Z ∈ H := by
      apply (hgen Z).2
      refine ⟨{Z}, ?_, ?_⟩
      · intro K hK
        have heq := Finset.mem_singleton.mp hK
        subst K
        exact hZS
      · apply Finset.ext
        intro x
        constructor
        · intro hx
          obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hx
          have heq := Finset.mem_singleton.mp hK
          subst K
          exact hxK
        · intro hx
          exact Finset.mem_biUnion.mpr ⟨Z, Finset.mem_singleton.mpr rfl, hx⟩
    refine ⟨Z, hZS, hZB, hZT, hZD, ?_⟩
    intro A hA hcover
    have heq : A ∪ Z = insert z A := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hxA | hxZ
        · exact Finset.mem_insert.mpr (Or.inr hxA)
        · rcases Finset.mem_insert.mp (hcover (hZB hxZ)) with hxz | hxAD
          · exact Finset.mem_insert.mpr (Or.inl hxz)
          · rcases Finset.mem_union.mp hxAD with hxA | hxD
            · exact Finset.mem_insert.mpr (Or.inr hxA)
            · have hxZD : x ∈ Z ∩ R.biUnion id := Finset.mem_inter.mpr ⟨hxZ, hxD⟩
              rw [hZD] at hxZD
              exact (Finset.notMem_empty x hxZD).elim
      · intro hx
        rcases Finset.mem_insert.mp hx with hxz | hxA
        · subst x
          exact Finset.mem_union.mpr (Or.inr hzZ)
        · exact Finset.mem_union.mpr (Or.inl hxA)
    refine ⟨heq, ?_⟩
    rw [← heq]
    exact hc A hA Z hZH

theorem restricted_generators_admit_singleton_trace_support_cut (S : Finset (Finset α)) (T : Finset α) (z : α) (hz : z ∈ T) (hrestrict : ∀ X ∈ S, z ∉ X ∨ X ∩ T = {z}) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∃ M : Finset α, M ∩ T = {z} ∧ ∀ X ∈ S, X ⊆ M ∨ X ∩ M = ∅ := by
    classical
    let E : Finset α → Finset α → Prop := fun U V =>
      U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty
    let R := S.filter (fun Y => ∃ X ∈ S, z ∈ X ∧ Relation.ReflTransGen E X Y)
    let M := insert z (R.biUnion id)
    have hclean : ∀ c ∈ T, c ≠ z → ∀ X ∈ S, z ∈ X → c ∉ X := by
      intro c hc hne X hX hzX hcX
      have hXT : X ∩ T = {z} := (hrestrict X hX).resolve_left (fun h => h hzX)
      have hmem := Finset.mem_inter.mpr ⟨hcX, hc⟩
      rw [hXT] at hmem
      exact hne (Finset.mem_singleton.mp hmem)
    have havoid : ∀ c ∈ T, c ∈ M → c = z := by
      intro c hc hcM
      by_contra hne
      have hcR : c ∈ R.biUnion id := (Finset.mem_insert.mp hcM).resolve_left hne
      obtain ⟨Y, hYR, hcY⟩ := Finset.mem_biUnion.mp hcR
      change c ∈ Y at hcY
      obtain ⟨hY, X, hX, hzX, hpath⟩ := Finset.mem_filter.mp hYR
      have hzY : z ∉ Y := by
        intro h
        exact hclean c hc hne Y hY h hcY
      have hmono : E ≤ (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (z ∉ U ∨ c ∉ U) ∧ (z ∉ V ∨ c ∉ V)) := by
        intro U V hUV
        obtain ⟨hU, hV, hover⟩ := hUV
        refine ⟨hU, hV, hover, ?_, ?_⟩
        · by_cases h : z ∈ U
          · exact Or.inr (hclean c hc hne U hU h)
          · exact Or.inl h
        · by_cases h : z ∈ V
          · exact Or.inr (hclean c hc hne V hV h)
          · exact Or.inl h
      exact hsep z hz c hc (Ne.symm hne) X hX Y hY hzX (hclean c hc hne X hX hzX) hcY hzY (Relation.ReflTransGen.mono hmono X Y hpath)
    refine ⟨M, ?_, ?_⟩
    · ext c
      constructor
      · intro h
        obtain ⟨hcM, hcT⟩ := Finset.mem_inter.mp h
        exact Finset.mem_singleton.mpr (havoid c hcT hcM)
      · intro h
        have heq := Finset.mem_singleton.mp h
        subst c
        exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self z (R.biUnion id), hz⟩
    · intro Y hY
      by_cases hYR : Y ∈ R
      · left
        intro p hpY
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨Y, hYR, hpY⟩))
      · right
        have hzY : z ∉ Y := by
          intro h
          apply hYR
          exact Finset.mem_filter.mpr ⟨hY, Y, hY, h, Relation.ReflTransGen.refl⟩
        by_contra hn
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hn
        obtain ⟨hpY, hpM⟩ := Finset.mem_inter.mp hp
        have hpz : p ≠ z := by
          intro heq
          subst p
          exact hzY hpY
        have hpT : p ∉ T := by
          intro h
          exact hpz (havoid p h hpM)
        have hpR : p ∈ R.biUnion id := (Finset.mem_insert.mp hpM).resolve_left hpz
        obtain ⟨U, hUR, hpU⟩ := Finset.mem_biUnion.mp hpR
        change p ∈ U at hpU
        obtain ⟨hU, X, hX, hzX, hpath⟩ := Finset.mem_filter.mp hUR
        have hstep : E U Y := by
          exact ⟨hU, hY, p, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpU, hpY⟩, hpT⟩⟩
        apply hYR
        exact Finset.mem_filter.mpr ⟨hY, X, hX, hzX, Relation.ReflTransGen.tail hpath hstep⟩

theorem empty_trace_saturation_invariant_under_trace_union (S : Finset (Finset α)) (T A D P : Finset α) (hPT : P ⊆ T) : (∀ K ∈ S, K ∩ T = ∅ → (A ∪ K) ∪ D = A ∪ D → K ⊆ A) ↔ (∀ K ∈ S, K ∩ T = ∅ → ((A ∪ P) ∪ K) ∪ D = (A ∪ P) ∪ D → K ⊆ A ∪ P) := by
    have hjoin : ∀ X K : Finset α, (X ∪ K) ∪ D = X ∪ D ↔ K ⊆ X ∪ D := by
      intro X K
      rw [Finset.union_assoc X K D, Finset.union_comm K D,
        ← Finset.union_assoc X D K, Finset.union_eq_left]
    have hremove : ∀ K : Finset α, K ∩ T = ∅ → ∀ X : Finset α, K ⊆ X ∪ P ↔ K ⊆ X := by
      intro K hKT X
      constructor
      · intro hsub x hx
        rcases Finset.mem_union.mp (hsub hx) with hxX | hxP
        · exact hxX
        · have hxKT : x ∈ K ∩ T := Finset.mem_inter.mpr ⟨hx, hPT hxP⟩
          rw [hKT] at hxKT
          exact (Finset.notMem_empty x hxKT).elim
      · intro hsub x hx
        exact Finset.mem_union.mpr (Or.inl (hsub hx))
    have hmove : ∀ K : Finset α, K ∩ T = ∅ →
        (((A ∪ P) ∪ K) ∪ D = (A ∪ P) ∪ D ↔ (A ∪ K) ∪ D = A ∪ D) := by
      intro K hKT
      rw [hjoin (A ∪ P) K, hjoin A K, Finset.union_assoc A P D,
        Finset.union_comm P D, ← Finset.union_assoc A D P]
      exact hremove K hKT (A ∪ D)
    constructor
    · intro hs K hK hKT heq
      exact (hremove K hKT A).2 (hs K hK hKT ((hmove K hKT).1 heq))
    · intro hs K hK hKT heq
      exact (hremove K hKT A).1 (hs K hK hKT ((hmove K hKT).2 heq))

theorem generator_support_cut_closed_under_row_splicing (H S : Finset (Finset α)) (M : Finset α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hcut : ∀ X ∈ S, X ⊆ M ∨ X ∩ M = ∅) : ∀ A ∈ H, ∀ B ∈ H, (A ∩ M) ∪ (B \ M) ∈ H := by
    intro A hA B hB
    obtain ⟨R, hR, rfl⟩ := (hgen A).mp hA
    obtain ⟨Q, hQ, rfl⟩ := (hgen B).mp hB
    let L := R.filter (fun X => X ⊆ M)
    let N := Q.filter (fun X => X ∩ M = ∅)
    have havoid : ∀ X : Finset α, X ∩ M = ∅ → ∀ p ∈ X, p ∉ M := by
      intro X hX p hpX hpM
      have h := Finset.mem_inter.mpr ⟨hpX, hpM⟩
      rw [hX] at h
      exact Finset.notMem_empty p h
    apply (hgen _).mpr
    refine ⟨L ∪ N, ?_, ?_⟩
    · apply Finset.union_subset
      · intro X hX
        exact hR (Finset.mem_filter.mp hX).1
      · intro X hX
        exact hQ (Finset.mem_filter.mp hX).1
    · apply Finset.ext
      intro p
      constructor
      · intro hp
        obtain ⟨X, hX, hpX⟩ := Finset.mem_biUnion.mp hp
        change p ∈ X at hpX
        rcases Finset.mem_union.mp hX with hXL | hXN
        · obtain ⟨hXR, hXM⟩ := Finset.mem_filter.mp hXL
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨X, hXR, hpX⟩, hXM hpX⟩))
        · obtain ⟨hXQ, hXM⟩ := Finset.mem_filter.mp hXN
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr
            ⟨Finset.mem_biUnion.mpr ⟨X, hXQ, hpX⟩, havoid X hXM p hpX⟩))
      · intro hp
        rcases Finset.mem_union.mp hp with hpL | hpN
        · obtain ⟨hpR, hpM⟩ := Finset.mem_inter.mp hpL
          obtain ⟨X, hXR, hpX⟩ := Finset.mem_biUnion.mp hpR
          change p ∈ X at hpX
          have hXM : X ⊆ M := by
            rcases hcut X (hR hXR) with h | h
            · exact h
            · exact False.elim (havoid X h p hpX hpM)
          exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_union.mpr
            (Or.inl (Finset.mem_filter.mpr ⟨hXR, hXM⟩)), hpX⟩
        · obtain ⟨hpQ, hpM⟩ := Finset.mem_sdiff.mp hpN
          obtain ⟨X, hXQ, hpX⟩ := Finset.mem_biUnion.mp hpQ
          change p ∈ X at hpX
          have hXM : X ∩ M = ∅ := by
            rcases hcut X (hQ hXQ) with h | h
            · exact False.elim (hpM (h hpX))
            · exact h
          exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_union.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨hXQ, hXM⟩)), hpX⟩

theorem paired_saturated_boundary_classes_insertion_image (H S R : Finset (Finset α)) (T A B : Finset α) (z : α) (hc : UC H) (hgen : ∀ X, X ∈ H ↔ ∃ Q ⊆ S, Q.biUnion id = X) (hR : R ⊆ S) (hboundary : ∀ W ∈ R, z ∉ W ∧ (W ∩ T).Nonempty) (hz : z ∈ T) (hA : A ∈ H) (hAT : A ∩ T = ∅) (hB : B ∈ H) (hBT : B ∩ T = {z}) (hpair : B ∪ R.biUnion id = insert z (A ∪ R.biUnion id)) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : (H.filter (fun X => X ∩ T = ∅ ∧ X ∪ R.biUnion id = A ∪ R.biUnion id ∧ ∀ K ∈ S, K ∩ T = ∅ → (X ∪ K) ∪ R.biUnion id = X ∪ R.biUnion id → K ⊆ X)).image (fun X => insert z X) = H.filter (fun Y => Y ∩ T = {z} ∧ Y ∪ R.biUnion id = B ∪ R.biUnion id ∧ ∀ K ∈ S, K ∩ T = ∅ → (Y ∪ K) ∪ R.biUnion id = Y ∪ R.biUnion id → K ⊆ Y) := by
    have hsingle : ({z} : Finset α) ⊆ T := by
      intro x hx
      have hxz := Finset.mem_singleton.mp hx
      rw [hxz]
      exact hz
    have hzA : z ∉ A := by
      intro h
      have hm : z ∈ A ∩ T := Finset.mem_inter.mpr ⟨h, hz⟩
      rw [hAT] at hm
      exact Finset.notMem_empty z hm
    obtain ⟨Z, hZS, hZB, hZT, hZD, hforward⟩ :=
      singleton_trace_generator_uniform_boundary_insertion H S R T B z hc hgen hR hboundary hB hBT hsep
    apply Finset.ext
    intro Y
    constructor
    · intro hY
      obtain ⟨X, hX, heq⟩ := Finset.mem_image.mp hY
      change insert z X = Y at heq
      subst Y
      obtain ⟨hXH, hXT, hjoin, hsat⟩ := Finset.mem_filter.mp hX
      have hsub : B ⊆ insert z (X ∪ R.biUnion id) := by
        rw [hjoin, ← hpair]
        intro x hx
        exact Finset.mem_union.mpr (Or.inl hx)
      have hins := (hforward X hXH hsub).2
      have hs := empty_trace_saturation_invariant_under_trace_union S T X (R.biUnion id) {z} hsingle
      rw [Finset.union_singleton] at hs
      refine Finset.mem_filter.mpr ⟨hins, ?_, ?_, hs.mp hsat⟩
      · apply Finset.ext
        intro x
        rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, hxT⟩
          rcases hx with hxz | hxX
          · exact hxz
          · have hm : x ∈ X ∩ T := Finset.mem_inter.mpr ⟨hxX, hxT⟩
            rw [hXT] at hm
            exact (Finset.notMem_empty x hm).elim
        · intro hxz
          subst x
          exact ⟨Or.inl rfl, hz⟩
      · rw [Finset.insert_union, hjoin, hpair]
    · intro hY
      obtain ⟨hYH, hYT, hjoin, hsat⟩ := Finset.mem_filter.mp hY
      have hpairY : Y ∪ R.biUnion id = insert z (A ∪ R.biUnion id) := by
        exact hjoin.trans hpair
      obtain ⟨herase, htrace, hlower, hback⟩ :=
        paired_boundary_union_erasure_recovers_lower_class H S R T A Y z hc hgen hR hboundary hA hzA hYH hYT hpairY hsep
      have hs := empty_trace_saturation_invariant_under_trace_union S T (Y.erase z) (R.biUnion id) {z} hsingle
      rw [Finset.union_singleton, hback] at hs
      apply Finset.mem_image.mpr
      refine ⟨Y.erase z, ?_, hback⟩
      exact Finset.mem_filter.mpr ⟨herase, htrace, hlower, hs.mpr hsat⟩

theorem restricted_support_cut_erasure_repair_localizes (H S : Finset (Finset α)) (M B C : Finset α) (z : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hcut : ∀ X ∈ S, X ⊆ M ∨ X ∩ M = ∅) (hz : z ∈ M) (hB : B ∈ H) (hC : C ∈ H) : (B ∪ C).erase z ∈ H ↔ (B ∪ (C ∩ M)).erase z ∈ H := by
    have hsplice := generator_support_cut_closed_under_row_splicing H S M hgen hcut
    have hBC : B ∪ C ∈ H := by
      obtain ⟨R, hR, hRB⟩ := (hgen B).mp hB
      obtain ⟨Q, hQ, hQC⟩ := (hgen C).mp hC
      apply (hgen _).mpr
      refine ⟨R ∪ Q, Finset.union_subset hR hQ, ?_⟩
      rw [← hRB, ← hQC]
      apply Finset.ext
      intro p
      constructor
      · intro hp
        obtain ⟨X, hX, hpX⟩ := Finset.mem_biUnion.mp hp
        rcases Finset.mem_union.mp hX with hXR | hXQ
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨X, hXR, hpX⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨X, hXQ, hpX⟩))
      · intro hp
        rcases Finset.mem_union.mp hp with hpR | hpQ
        · obtain ⟨X, hXR, hpX⟩ := Finset.mem_biUnion.mp hpR
          exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_union.mpr (Or.inl hXR), hpX⟩
        · obtain ⟨X, hXQ, hpX⟩ := Finset.mem_biUnion.mp hpQ
          exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_union.mpr (Or.inr hXQ), hpX⟩
    constructor
    · intro h
      have hs := hsplice _ h B hB
      have heq : ((B ∪ C).erase z ∩ M) ∪ (B \ M) = (B ∪ (C ∩ M)).erase z := by
        apply Finset.ext
        intro p
        by_cases hp : p ∈ M
        · simp [hp]
        · have hne : p ≠ z := by
            intro he
            exact hp (he.symm ▸ hz)
          simp [hp, hne]
      rw [heq] at hs
      exact hs
    · intro h
      have hs := hsplice _ h (B ∪ C) hBC
      have heq : ((B ∪ (C ∩ M)).erase z ∩ M) ∪ ((B ∪ C) \ M) = (B ∪ C).erase z := by
        apply Finset.ext
        intro p
        by_cases hp : p ∈ M
        · simp [hp]
        · have hne : p ≠ z := by
            intro he
            exact hp (he.symm ▸ hz)
          simp [hp, hne]
      rw [heq] at hs
      exact hs

theorem exterior_invalid_rows_closed_under_interior_adjoining (H H₀ S : Finset (Finset α)) (M : Finset α) (hc : UC H) (hsub : H₀ ⊆ H) (hgen : ∀ X, X ∈ H₀ ↔ ∃ R ⊆ S, R.biUnion id = X) (hcut : ∀ X ∈ S, X ⊆ M ∨ X ∩ M = ∅) : ∀ P ∈ H₀.image (fun A => A ∩ M), ∀ Y ∈ (H \ H₀).filter (fun A => A \ M ∉ H₀.image (fun B => B \ M)), Y ∪ P ∈ (H \ H₀).filter (fun A => A \ M ∉ H₀.image (fun B => B \ M)) ∧ (Y ∪ P) \ M = Y \ M := by
    intro P hP Y hY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hP
    have hzero : (∅ : Finset α) ∈ H₀ := by
      apply (hgen ∅).mpr
      exact ⟨∅, Finset.empty_subset S, Finset.biUnion_empty⟩
    have hinside : A ∩ M ∈ H₀ := by
      have hs := generator_support_cut_closed_under_row_splicing H₀ S M hgen hcut A hA ∅ hzero
      simpa using hs
    obtain ⟨hYdiff, hbad⟩ := Finset.mem_filter.mp hY
    have hYH : Y ∈ H := (Finset.mem_sdiff.mp hYdiff).1
    have hext : (Y ∪ (A ∩ M)) \ M = Y \ M := by
      apply Finset.ext
      intro p
      by_cases hp : p ∈ M
      · simp [hp]
      · simp [hp]
    have hbad' : (Y ∪ (A ∩ M)) \ M ∉ H₀.image (fun B => B \ M) := by
      rw [hext]
      exact hbad
    have hout : Y ∪ (A ∩ M) ∉ H₀ := by
      intro hj
      exact hbad' (Finset.mem_image.mpr ⟨Y ∪ (A ∩ M), hj, rfl⟩)
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hout⟩, hbad'⟩, hext⟩
    exact hc Y hYH (A ∩ M) (hsub hinside)

theorem unrestricted_erasure_repair_requires_mixed_cut_escape (H H₀ S S₀ : Finset (Finset α)) (M B C : Finset α) (z : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hgen₀ : ∀ X, X ∈ H₀ ↔ ∃ R ⊆ S₀, R.biUnion id = X) (hsub : S₀ ⊆ S) (hretain : ∀ X ∈ S, z ∉ X → X ∈ S₀) (hcut : ∀ X ∈ S₀, X ⊆ M ∨ X ∩ M = ∅) (hz : z ∈ M) (hB : B ∈ H₀) (hC : C ∈ H) (hrepair : (B ∪ C).erase z ∈ H) (hno : ∀ D ∈ H₀, D ⊆ C → (B ∪ D).erase z ∉ H₀) : ∃ G ∈ S, G ∉ S₀ ∧ G ⊆ C ∧ z ∈ G ∧ ∃ q ∈ G ∩ M, q ∉ B ∧ ∀ K ∈ S₀, K ⊆ C → q ∉ K := by
    let D := (S₀.filter (fun K => K ⊆ C)).biUnion id
    have hD : D ∈ H₀ := by
      apply (hgen₀ D).mpr
      refine ⟨S₀.filter (fun K => K ⊆ C), ?_, rfl⟩
      intro K hK
      exact (Finset.mem_filter.mp hK).1
    have hDC : D ⊆ C := by
      intro x hx
      obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hK).2 hxK
    have hmax : ∀ K ∈ S₀, K ⊆ C → K ⊆ D := by
      intro K hK hKC x hx
      exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hK, hKC⟩, hx⟩
    have hE : (B ∪ C).erase z ∈ H₀ := by
      obtain ⟨R, hR, heq⟩ := (hgen _).mp hrepair
      apply (hgen₀ _).mpr
      refine ⟨R, ?_, heq⟩
      intro K hK
      apply hretain K (hR hK)
      intro hzK
      have hm : z ∈ R.biUnion id := Finset.mem_biUnion.mpr ⟨K, hK, hzK⟩
      rw [heq] at hm
      exact (Finset.mem_erase.mp hm).1 rfl
    have hmiss : ∃ q ∈ (B ∪ C).erase z ∩ M, q ∉ B ∪ D := by
      by_contra hn
      apply hno D hD hDC
      apply (restricted_support_cut_erasure_repair_localizes H₀ S₀ M B D z hgen₀ hcut hz hB hD).mpr
      have hsp := generator_support_cut_closed_under_row_splicing H₀ S₀ M hgen₀ hcut _ hE B hB
      have heq : ((B ∪ C).erase z ∩ M) ∪ (B \ M) = (B ∪ (D ∩ M)).erase z := by
        apply Finset.ext
        intro x
        constructor
        · intro hx
          rcases Finset.mem_union.mp hx with hin | hout
          · obtain ⟨he, hxM⟩ := Finset.mem_inter.mp hin
            have hxBD : x ∈ B ∪ D := by
              by_contra hnot
              exact hn ⟨x, hin, hnot⟩
            refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp he).1, ?_⟩
            rcases Finset.mem_union.mp hxBD with hxB | hxD
            · exact Finset.mem_union.mpr (Or.inl hxB)
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hxD, hxM⟩))
          · obtain ⟨hxB, hxM⟩ := Finset.mem_sdiff.mp hout
            have hxz : x ≠ z := by
              intro he
              subst x
              exact hxM hz
            exact Finset.mem_erase.mpr ⟨hxz, Finset.mem_union.mpr (Or.inl hxB)⟩
        · intro hx
          obtain ⟨hxz, hu⟩ := Finset.mem_erase.mp hx
          rcases Finset.mem_union.mp hu with hxB | hxDM
          · by_cases hxM : x ∈ M
            · apply Finset.mem_union.mpr
              left
              exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxz, Finset.mem_union.mpr (Or.inl hxB)⟩, hxM⟩
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hxB, hxM⟩))
          · obtain ⟨hxD, hxM⟩ := Finset.mem_inter.mp hxDM
            apply Finset.mem_union.mpr
            left
            exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxz, Finset.mem_union.mpr (Or.inr (hDC hxD))⟩, hxM⟩
      rw [← heq]
      exact hsp
    obtain ⟨q, hq, hqBD⟩ := hmiss
    obtain ⟨hqE, hqM⟩ := Finset.mem_inter.mp hq
    have hqB : q ∉ B := by
      intro h
      exact hqBD (Finset.mem_union.mpr (Or.inl h))
    have hqD : q ∉ D := by
      intro h
      exact hqBD (Finset.mem_union.mpr (Or.inr h))
    have hqC : q ∈ C := (Finset.mem_union.mp (Finset.mem_erase.mp hqE).2).resolve_left hqB
    obtain ⟨R, hR, heq⟩ := (hgen C).mp hC
    have hqR : q ∈ R.biUnion id := by
      rw [heq]
      exact hqC
    obtain ⟨G, hGR, hqG⟩ := Finset.mem_biUnion.mp hqR
    have hGC : G ⊆ C := by
      intro x hx
      rw [← heq]
      exact Finset.mem_biUnion.mpr ⟨G, hGR, hx⟩
    have hGn : G ∉ S₀ := by
      intro hG
      exact hqD (hmax G hG hGC hqG)
    have hzG : z ∈ G := by
      by_contra h
      exact hGn (hretain G (hR hGR) h)
    refine ⟨G, hR hGR, hGn, hGC, hzG, q, Finset.mem_inter.mpr ⟨hqG, hqM⟩, hqB, ?_⟩
    intro K hK hKC hqK
    exact hqD (hmax K hK hKC hqK)

theorem inaccessible_escape_point_forces_empty_trace_repair_bridge (H S S₀ : Finset (Finset α)) (T M B C : Finset α) (z q : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hretain : ∀ X ∈ S, z ∉ X → X ∈ S₀) (hcut : ∀ X ∈ S₀, X ⊆ M ∨ X ∩ M = ∅) (hMT : M ∩ T = {z}) (hqM : q ∈ M) (hqC : q ∈ C) (hqB : q ∉ B) (hqz : q ≠ z) (hrepair : (B ∪ C).erase z ∈ H) (hinacc : ∀ K ∈ S₀, K ⊆ C → q ∉ K) : ∃ K ∈ S₀, q ∈ K ∧ K ⊆ M ∧ K ⊆ (B ∪ C).erase z ∧ K ∩ T = ∅ ∧ (K ∩ (B \ C)).Nonempty := by
    obtain ⟨R, hR, heq⟩ := (hgen _).mp hrepair
    have hqE : q ∈ (B ∪ C).erase z :=
      Finset.mem_erase.mpr ⟨hqz, Finset.mem_union.mpr (Or.inr hqC)⟩
    rw [← heq] at hqE
    obtain ⟨K, hKR, hqK⟩ := Finset.mem_biUnion.mp hqE
    have hKE : K ⊆ (B ∪ C).erase z := by
      intro x hx
      rw [← heq]
      exact Finset.mem_biUnion.mpr ⟨K, hKR, hx⟩
    have hzK : z ∉ K := by
      intro hzK
      exact (Finset.mem_erase.mp (hKE hzK)).1 rfl
    have hK₀ : K ∈ S₀ := hretain K (hR hKR) hzK
    have hKM : K ⊆ M := by
      rcases hcut K hK₀ with hin | hout
      · exact hin
      · have hqm : q ∈ K ∩ M := Finset.mem_inter.mpr ⟨hqK, hqM⟩
        rw [hout] at hqm
        exact False.elim (Finset.notMem_empty q hqm)
    have hKT : K ∩ T = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨x, hx⟩
      obtain ⟨hxK, hxT⟩ := Finset.mem_inter.mp hx
      have hxMT : x ∈ M ∩ T := Finset.mem_inter.mpr ⟨hKM hxK, hxT⟩
      rw [hMT] at hxMT
      have hxz : x = z := Finset.mem_singleton.mp hxMT
      exact (Finset.mem_erase.mp (hKE hxK)).1 hxz
    have hnot : ¬ K ⊆ C := by
      intro hKC
      exact hinacc K hK₀ hKC hqK
    obtain ⟨x, hxK, hxC⟩ := Finset.not_subset.mp hnot
    have hxB : x ∈ B := by
      rcases Finset.mem_union.mp (Finset.mem_erase.mp (hKE hxK)).2 with hxB | hxC'
      · exact hxB
      · exact False.elim (hxC hxC')
    exact ⟨K, hK₀, hqK, hKM, hKE, hKT, x, Finset.mem_inter.mpr ⟨hxK, Finset.mem_sdiff.mpr ⟨hxB, hxC⟩⟩⟩

theorem singleton_trace_neutral_reach_excludes_z_free_boundary (S : Finset (Finset α)) (T G : Finset α) (z : α) (hG : G ∈ S) (hGT : G ∩ T = {z}) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∀ K ∈ S, Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ V ∩ T = ∅) G K → ∀ W ∈ S, z ∉ W → (W ∩ T).Nonempty → K ∩ W = ∅ := by
    intro K hK hp W hW hzW hWT
    obtain ⟨a, ha⟩ := hWT
    obtain ⟨haW, haT⟩ := Finset.mem_inter.mp ha
    have hzGT : z ∈ G ∩ T := by
      rw [hGT]
      exact Finset.mem_singleton.mpr rfl
    obtain ⟨hzG, hzT⟩ := Finset.mem_inter.mp hzGT
    have hza : z ≠ a := by
      intro heq
      exact hzW (heq.symm ▸ haW)
    have htraceG : ∀ x ∈ G, x ∈ T → x = z := by
      intro x hxG hxT
      have hx : x ∈ G ∩ T := Finset.mem_inter.mpr ⟨hxG, hxT⟩
      rw [hGT] at hx
      exact Finset.mem_singleton.mp hx
    have haG : a ∉ G := by
      intro haG
      exact hza (htraceG a haG haT).symm
    have hneutral : ∀ V : Finset α, V ∩ T = ∅ → ∀ x ∈ V, x ∈ T → x = z := by
      intro V hV x hxV hxT
      have hx : x ∈ V ∩ T := Finset.mem_inter.mpr ⟨hxV, hxT⟩
      rw [hV] at hx
      exact False.elim (Finset.notMem_empty x hx)
    have hlift : ∀ L : Finset α, Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ V ∩ T = ∅) G L → (∀ x ∈ L, x ∈ T → x = z) ∧ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (z ∉ U ∨ a ∉ U) ∧ (z ∉ V ∨ a ∉ V)) G L := by
      intro L hpath
      induction hpath with
      | refl =>
        exact ⟨htraceG, Relation.ReflTransGen.refl⟩
      | tail _ hstep ih =>
        obtain ⟨hU, hV, hover, hVT⟩ := hstep
        have htr := hneutral _ hVT
        refine ⟨htr, Relation.ReflTransGen.tail ih.2 ⟨hU, hV, hover, Or.inr ?_, Or.inr ?_⟩⟩
        · intro haU
          exact hza (ih.1 a haU haT).symm
        · intro haV
          exact hza (htr a haV haT).symm
    obtain ⟨htraceK, hpathK⟩ := hlift K hp
    apply Finset.not_nonempty_iff_eq_empty.mp
    rintro ⟨x, hx⟩
    obtain ⟨hxK, hxW⟩ := Finset.mem_inter.mp hx
    have hxT : x ∉ T := by
      intro hxT
      have hxz := htraceK x hxK hxT
      exact hzW (hxz ▸ hxW)
    have haK : a ∉ K := by
      intro haK
      exact hza (htraceK a haK haT).symm
    apply hsep z hzT a haT hza G hG W hW hzG haG haW hzW
    exact Relation.ReflTransGen.tail hpathK ⟨hK, hW, ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxT⟩⟩, Or.inr haK, Or.inl hzW⟩

theorem invalid_exterior_forces_uniform_mixed_trace_label (H H₀ S S₀ : Finset (Finset α)) (T M U : Finset α) (z : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hgen₀ : ∀ X, X ∈ H₀ ↔ ∃ R ⊆ S₀, R.biUnion id = X) (hsub : S₀ ⊆ S) (hcut : ∀ X ∈ S₀, X ⊆ M ∨ X ∩ M = ∅) (hmixed : ∀ X ∈ S, X ∉ S₀ → z ∈ X ∧ ((X ∩ T).erase z).Nonempty) (hMT : M ∩ T = {z}) (hU : U ∈ H.image (fun A => A \ M)) (hinvalid : U ∉ H₀.image (fun A => A \ M)) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun V W : Finset α => V ∈ S ∧ W ∈ S ∧ ((V ∩ W) \ T).Nonempty ∧ (a ∉ V ∨ c ∉ V) ∧ (a ∉ W ∨ c ∉ W)) X Y) : ∃ p ∈ U, ∃ a ∈ T.erase z, ∀ G ∈ S, p ∈ G → G \ M ⊆ U → G ∉ S₀ ∧ z ∈ G ∧ a ∈ G := by
    obtain ⟨A, hA, hAU⟩ := Finset.mem_image.mp hU
    change A \ M = U at hAU
    have hUM : ∀ p ∈ U, p ∉ M := by
      intro p hp
      rw [← hAU] at hp
      exact (Finset.mem_sdiff.mp hp).2
    let R := S₀.filter (fun G => G \ M ⊆ U)
    have hR : R ⊆ S₀ := Finset.filter_subset _ _
    have hB : R.biUnion id ∈ H₀ := (hgen₀ _).mpr ⟨R, hR, rfl⟩
    have hbad : ¬ U ⊆ R.biUnion id := by
      intro hcov
      apply hinvalid
      refine Finset.mem_image.mpr ⟨R.biUnion id, hB, ?_⟩
      change R.biUnion id \ M = U
      apply Finset.ext
      intro p
      constructor
      · intro hp
        obtain ⟨hpB, hpM⟩ := Finset.mem_sdiff.mp hp
        obtain ⟨G, hG, hpG⟩ := Finset.mem_biUnion.mp hpB
        have hGU : G \ M ⊆ U := (Finset.mem_filter.mp hG).2
        exact hGU (Finset.mem_sdiff.mpr ⟨hpG, hpM⟩)
      · intro hp
        exact Finset.mem_sdiff.mpr ⟨hcov hp, hUM p hp⟩
    have hex : ∃ p ∈ U, p ∉ R.biUnion id := by
      by_contra hn
      apply hbad
      intro p hp
      by_contra hpB
      exact hn ⟨p, hp, hpB⟩
    obtain ⟨p, hp, hpB⟩ := hex
    have hnot : ∀ G : Finset α, p ∈ G → G \ M ⊆ U → G ∉ S₀ := by
      intro G hpG hGU hG₀
      apply hpB
      have hGR : G ∈ R := Finset.mem_filter.mpr ⟨hG₀, hGU⟩
      exact Finset.mem_biUnion.mpr ⟨G, hGR, hpG⟩
    have hzMT : z ∈ M ∩ T := by
      rw [hMT]
      exact Finset.mem_singleton_self z
    have hpz : p ≠ z := by
      intro heq
      apply hUM p hp
      rw [heq]
      exact (Finset.mem_inter.mp hzMT).1
    refine ⟨p, hp, ?_⟩
    by_cases hpT : p ∈ T
    · refine ⟨p, Finset.mem_erase.mpr ⟨hpz, hpT⟩, ?_⟩
      intro G hG hpG hGU
      have hn := hnot G hpG hGU
      exact ⟨hn, (hmixed G hG hn).1, hpG⟩
    · let D := S.filter (fun G => p ∈ G ∧ G \ M ⊆ U)
      have hD : D.Nonempty := by
        obtain ⟨Q, hQS, hQA⟩ := (hgen A).mp hA
        have hpAM : p ∈ A \ M := by
          rw [hAU]
          exact hp
        have hpA : p ∈ A := (Finset.mem_sdiff.mp hpAM).1
        rw [← hQA] at hpA
        obtain ⟨G, hGQ, hpG⟩ := Finset.mem_biUnion.mp hpA
        refine ⟨G, Finset.mem_filter.mpr ⟨hQS hGQ, hpG, ?_⟩⟩
        intro q hq
        obtain ⟨hqG, hqM⟩ := Finset.mem_sdiff.mp hq
        rw [← hAU, ← hQA]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨G, hGQ, hqG⟩, hqM⟩
      have hleast : ∀ n : ℕ, ∀ Y ∈ D, (Y ∩ T).card ≤ n → ∃ X ∈ D, ∀ G ∈ D, (X ∩ T).card ≤ (G ∩ T).card := by
        intro n
        induction n with
        | zero =>
          intro Y hY hYcard
          refine ⟨Y, hY, ?_⟩
          intro G hG
          omega
        | succ n ih =>
          intro Y hY hYcard
          by_cases hsmall : ∃ G ∈ D, (G ∩ T).card ≤ n
          · obtain ⟨G, hG, hGc⟩ := hsmall
            exact ih G hG hGc
          · refine ⟨Y, hY, ?_⟩
            intro G hG
            have hlarge : ¬ (G ∩ T).card ≤ n := by
              intro hGc
              exact hsmall ⟨G, hG, hGc⟩
            omega
      obtain ⟨Y, hY⟩ := hD
      obtain ⟨X, hXD, hmin⟩ := hleast (Y ∩ T).card Y hY (Nat.le_refl _)
      have hXdata : X ∈ S ∧ p ∈ X ∧ X \ M ⊆ U := Finset.mem_filter.mp hXD
      obtain ⟨hX, hpX, hXU⟩ := hXdata
      have htrace : ((X ∩ T).erase z).Nonempty := (hmixed X hX (hnot X hpX hXU)).2
      obtain ⟨a, ha⟩ := htrace
      obtain ⟨haz, haXT⟩ := Finset.mem_erase.mp ha
      have haX := (Finset.mem_inter.mp haXT).1
      have haT := (Finset.mem_inter.mp haXT).2
      refine ⟨a, Finset.mem_erase.mpr ⟨haz, haT⟩, ?_⟩
      intro G hG hpG hGU
      have hn := hnot G hpG hGU
      refine ⟨hn, (hmixed G hG hn).1, ?_⟩
      by_contra haG
      have hGX : G ∩ T ⊆ X ∩ T := by
        intro c hc
        obtain ⟨hcG, hcT⟩ := Finset.mem_inter.mp hc
        refine Finset.mem_inter.mpr ⟨?_, hcT⟩
        by_contra hcX
        have hac : a ≠ c := by
          intro heq
          apply haG
          rw [heq]
          exact hcG
        apply hsep a haT c hcT hac X hX G hG haX hcX hcG haG
        apply Relation.ReflTransGen.single
        exact ⟨hX, hG, ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hpX, hpG⟩, hpT⟩⟩, Or.inr hcX, Or.inl haG⟩
      have hGD : G ∈ D := Finset.mem_filter.mpr ⟨hG, hpG, hGU⟩
      have hle : (X ∩ T).card ≤ (G ∩ T).card := hmin G hGD
      have heq : G ∩ T = X ∩ T := (Finset.subset_iff_eq_of_card_le hle).mp hGX
      rw [← heq] at haXT
      exact haG (Finset.mem_inter.mp haXT).1

theorem neutral_reachable_support_restricted_generator_cut (S : Finset (Finset α)) (T M : Finset α) (z : α) (hz : z ∈ T) (hM : ∀ x, x ∈ M ↔ x = z ∨ ∃ G ∈ S, G ∩ T = {z} ∧ ∃ K ∈ S, x ∈ K ∧ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ V ∩ T = ∅) G K) (hsep : ∀ a ∈ T, ∀ c ∈ T, a ≠ c → ∀ X ∈ S, ∀ Y ∈ S, a ∈ X → c ∉ X → c ∈ Y → a ∉ Y → ¬ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ (a ∉ U ∨ c ∉ U) ∧ (a ∉ V ∨ c ∉ V)) X Y) : ∀ W ∈ S, (z ∉ W ∨ W ∩ T = {z}) → W ⊆ M ∨ W ∩ M = ∅ := by
    intro W hW hcase
    rcases hcase with hzW | hWT
    · by_cases hd : W ∩ M = ∅
      · exact Or.inr hd
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hd
      obtain ⟨hxW, hxM⟩ := Finset.mem_inter.mp hx
      rcases (hM x).mp hxM with hxz | ⟨G, hG, hGT, K, hK, hxK, hp⟩
      · exact False.elim (hzW (hxz ▸ hxW))
      by_cases hneutral : W ∩ T = ∅
      · have hxT : x ∉ T := by
          intro hxT
          have hmem : x ∈ W ∩ T := Finset.mem_inter.mpr ⟨hxW, hxT⟩
          rw [hneutral] at hmem
          exact Finset.notMem_empty x hmem
        have hover : ((K ∩ W) \ T).Nonempty := by
          exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxK, hxW⟩, hxT⟩⟩
        left
        intro y hyW
        apply (hM y).mpr
        exact Or.inr ⟨G, hG, hGT, W, hW, hyW, Relation.ReflTransGen.tail hp ⟨hK, hW, hover, hneutral⟩⟩
      · have hexcl := singleton_trace_neutral_reach_excludes_z_free_boundary S T G z hG hGT hsep K hK hp W hW hzW (Finset.nonempty_iff_ne_empty.mpr hneutral)
        have hmem : x ∈ K ∩ W := Finset.mem_inter.mpr ⟨hxK, hxW⟩
        rw [hexcl] at hmem
        exact False.elim (Finset.notMem_empty x hmem)
    · left
      intro x hxW
      apply (hM x).mpr
      exact Or.inr ⟨W, hW, hWT, W, hW, hxW, Relation.ReflTransGen.refl⟩

theorem restricted_product_exact_abundance_criterion (H H₀ S S₀ : Finset (Finset α)) (M : Finset α) (z : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hgen₀ : ∀ X, X ∈ H₀ ↔ ∃ R ⊆ S₀, R.biUnion id = X) (hsub : S₀ ⊆ S) (hretain : ∀ X ∈ S, z ∉ X → X ∈ S₀) (hcut : ∀ X ∈ S₀, X ⊆ M ∨ X ∩ M = ∅) (hz : z ∈ M) : Abundant H z ↔ (H₀.image (fun A => A \ M)).card * (((H₀.image (fun A => A ∩ M)).filter (fun P => z ∉ P)).card - freq (H₀.image (fun A => A ∩ M)) z) ≤ (H \ H₀).card := by
    let I := H₀.image (fun A => A ∩ M)
    let J := H₀.image (fun A => A \ M)
    have hinc : H₀ ⊆ H := by
      intro A hA
      obtain ⟨R, hR, he⟩ := (hgen₀ A).mp hA
      exact (hgen A).mpr ⟨R, fun X hX => hsub (hR hX), he⟩
    have hfree : ∀ A ∈ H, z ∉ A → A ∈ H₀ := by
      intro A hA hzA
      obtain ⟨R, hR, he⟩ := (hgen A).mp hA
      refine (hgen₀ A).mpr ⟨R, ?_, he⟩
      intro X hX
      apply hretain X (hR hX)
      intro hzX
      apply hzA
      rw [← he]
      exact Finset.mem_biUnion.mpr ⟨X, hX, hzX⟩
    have hcount (p : Finset α → Prop) [DecidablePred p] :
        (H₀.filter (fun A => p (A ∩ M))).card = J.card * (I.filter p).card := by
      rw [← Finset.card_product]
      refine Finset.card_bij (fun A _ => (A \ M, A ∩ M)) ?_ ?_ ?_
      · intro A hA
        obtain ⟨ha, hp⟩ := Finset.mem_filter.mp hA
        have hj : A \ M ∈ J := Finset.mem_image.mpr ⟨A, ha, rfl⟩
        have hi : A ∩ M ∈ I := Finset.mem_image.mpr ⟨A, ha, rfl⟩
        exact Finset.mem_product.mpr ⟨hj, Finset.mem_filter.mpr ⟨hi, hp⟩⟩
      · intro A hA B hB he
        change (A \ M, A ∩ M) = (B \ M, B ∩ M) at he
        obtain ⟨hd, hi⟩ := Prod.mk.inj he
        apply Finset.ext
        intro x
        by_cases hx : x ∈ M
        · have hh : x ∈ A ∩ M ↔ x ∈ B ∩ M := by rw [hi]
          simpa [hx] using hh
        · have hh : x ∈ A \ M ↔ x ∈ B \ M := by rw [hd]
          simpa [hx] using hh
      · rintro ⟨U, P⟩ hUP
        have hu : U ∈ J ∧ P ∈ I.filter p := Finset.mem_product.mp hUP
        obtain ⟨hPI, hp⟩ := Finset.mem_filter.mp hu.2
        obtain ⟨A, hA, heA⟩ := Finset.mem_image.mp hPI
        obtain ⟨B, hB, heB⟩ := Finset.mem_image.mp hu.1
        change A ∩ M = P at heA
        change B \ M = U at heB
        have hrow : (A ∩ M) ∪ (B \ M) ∈ H₀ :=
          generator_support_cut_closed_under_row_splicing H₀ S₀ M hgen₀ hcut A hA B hB
        have hi : ((A ∩ M) ∪ (B \ M)) ∩ M = P := by
          rw [← heA]
          ext x
          by_cases hx : x ∈ M <;> simp [hx]
        have hd : ((A ∩ M) ∪ (B \ M)) \ M = U := by
          rw [← heB]
          ext x
          by_cases hx : x ∈ M <;> simp [hx]
        refine ⟨(A ∩ M) ∪ (B \ M), Finset.mem_filter.mpr ⟨hrow, ?_⟩, ?_⟩
        · change p (((A ∩ M) ∪ (B \ M)) ∩ M)
          rw [hi]
          exact hp
        · change (((A ∩ M) ∪ (B \ M)) \ M, ((A ∩ M) ∪ (B \ M)) ∩ M) = (U, P)
          rw [hd, hi]
    have htot : H₀.card = J.card * I.card := by
      simpa using hcount (fun _ => True)
    have hefree : H.filter (fun A => z ∉ A) = H₀.filter (fun A => z ∉ A ∩ M) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_inter, hz, and_true]
      constructor
      · rintro ⟨hA, hn⟩
        exact ⟨hfree A hA hn, hn⟩
      · rintro ⟨hA, hn⟩
        exact ⟨hinc hA, hn⟩
    have hneg : (H.filter (fun A => z ∉ A)).card = J.card * (I.filter (fun P => z ∉ P)).card := by
      rw [hefree]
      exact hcount (fun P => z ∉ P)
    have hI : freq I z + (I.filter (fun P => z ∉ P)).card = I.card :=
      Finset.card_filter_add_card_filter_not (s := I) (fun P => z ∈ P)
    have hH : freq H z + J.card * (I.filter (fun P => z ∉ P)).card = H.card := by
      rw [← hneg]
      exact Finset.card_filter_add_card_filter_not (s := H) (fun A => z ∈ A)
    rw [← hI, Nat.mul_add] at htot
    have hle : H₀.card ≤ H.card := Finset.card_le_card hinc
    change H.card ≤ 2 * freq H z ↔ J.card * ((I.filter (fun P => z ∉ P)).card - freq I z) ≤ (H \ H₀).card
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add, Finset.card_sdiff_of_subset hinc]
    omega

theorem neutral_reachable_support_is_restricted_top (S S₀ H₀ : Finset (Finset α)) (T M : Finset α) (z : α) (hz : z ∈ T) (hseed : ∃ G ∈ S, G ∩ T = {z}) (hretain : ∀ G ∈ S, G ∩ T = ∅ ∨ G ∩ T = {z} → G ∈ S₀) (hgen₀ : ∀ X, X ∈ H₀ ↔ ∃ R ⊆ S₀, R.biUnion id = X) (hM : ∀ x, x ∈ M ↔ x = z ∨ ∃ G ∈ S, G ∩ T = {z} ∧ ∃ K ∈ S, x ∈ K ∧ Relation.ReflTransGen (fun U V : Finset α => U ∈ S ∧ V ∈ S ∧ ((U ∩ V) \ T).Nonempty ∧ V ∩ T = ∅) G K) : M ∩ T = {z} ∧ M ∈ H₀ := by
    have hcover : ∀ x ∈ M, ∃ K ∈ S₀, x ∈ K ∧ K ⊆ M ∧ (K ∩ T = ∅ ∨ K ∩ T = {z}) := by
      intro x hx
      rcases (hM x).mp hx with hxz | ⟨G, hG, hGT, K, hK, hxK, hp⟩
      · subst x
        obtain ⟨G, hG, hGT⟩ := hseed
        have hzG : z ∈ G := by
          have hmem : z ∈ G ∩ T := by
            rw [hGT]
            exact Finset.mem_singleton.mpr rfl
          exact (Finset.mem_inter.mp hmem).1
        refine ⟨G, hretain G hG (Or.inr hGT), hzG, ?_, Or.inr hGT⟩
        intro y hy
        apply (hM y).mpr
        exact Or.inr ⟨G, hG, hGT, G, hG, hy, Relation.ReflTransGen.refl⟩
      · have hlabel : K ∩ T = ∅ ∨ K ∩ T = {z} := by
          rcases Relation.ReflTransGen.cases_tail hp with heq | ⟨L, hL, hedge⟩
          · right
            rw [heq]
            exact hGT
          · exact Or.inl hedge.2.2.2
        refine ⟨K, hretain K hK hlabel, hxK, ?_, hlabel⟩
        intro y hy
        apply (hM y).mpr
        exact Or.inr ⟨G, hG, hGT, K, hK, hy, hp⟩
    constructor
    · apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨hxM, hxT⟩ := Finset.mem_inter.mp hx
        obtain ⟨K, hK, hxK, hKM, hlabel⟩ := hcover x hxM
        have hmem : x ∈ K ∩ T := Finset.mem_inter.mpr ⟨hxK, hxT⟩
        rcases hlabel with hempty | hsingle
        · rw [hempty] at hmem
          exact False.elim (Finset.notMem_empty x hmem)
        · rw [hsingle] at hmem
          exact hmem
      · intro hx
        have hxz := Finset.mem_singleton.mp hx
        subst x
        exact Finset.mem_inter.mpr ⟨(hM z).mpr (Or.inl rfl), hz⟩
    · apply (hgen₀ M).mpr
      refine ⟨S₀.filter (fun K => K ⊆ M), Finset.filter_subset _ _, ?_⟩
      apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hx
        exact (Finset.mem_filter.mp hK).2 hxK
      · intro hx
        obtain ⟨K, hK, hxK, hKM, hlabel⟩ := hcover x hx
        exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hK, hKM⟩, hxK⟩

theorem invalid_exterior_deficit_requires_simultaneous_interior_blockers (H H₀ S E L : Finset (Finset α)) (M : Finset α) (x : α) (hc : UC H) (hsub : H₀ ⊆ H) (hgen : ∀ X, X ∈ H₀ ↔ ∃ R ⊆ S, R.biUnion id = X) (hcut : ∀ X ∈ S, X ⊆ M ∨ X ∩ M = ∅) (hL : L = H₀.image (fun A => A ∩ M)) (hE : E = (H \ H₀).filter (fun A => A \ M ∉ H₀.image (fun B => B \ M))) (hx : x ∈ M) : E.card + (E.filter (fun Y => x ∈ Y ∧ Y.erase x ∉ H)).card ≤ 2 * freq E x + (E.filter (fun Y => x ∉ Y ∧ ∀ P ∈ L, x ∈ P → ¬ P.erase x ⊆ Y)).card := by
    let D := E.filter (fun Y => x ∉ Y)
    let U := E.filter (fun Y => x ∈ Y)
    let B := E.filter (fun Y => x ∉ Y ∧ ∀ P ∈ L, x ∈ P → ¬ P.erase x ⊆ Y)
    let C := E.filter (fun Y => x ∈ Y ∧ Y.erase x ∉ H)
    have hBD : B ⊆ D := by
      intro Y hY
      obtain ⟨hYE, hxY, _⟩ := Finset.mem_filter.mp hY
      exact Finset.mem_filter.mpr ⟨hYE, hxY⟩
    have hCU : C ⊆ U := by
      intro Y hY
      obtain ⟨hYE, hxY, _⟩ := Finset.mem_filter.mp hY
      exact Finset.mem_filter.mpr ⟨hYE, hxY⟩
    have hinj : (D \ B).card ≤ (U \ C).card := by
      refine Finset.card_le_card_of_injOn (fun Y : Finset α => insert x Y) ?_ ?_
      · intro Y hY
        change Y ∈ D \ B at hY
        change insert x Y ∈ U \ C
        obtain ⟨hYD, hYB⟩ := Finset.mem_sdiff.mp hY
        obtain ⟨hYE, hxY⟩ := Finset.mem_filter.mp hYD
        have hins : insert x Y ∈ E := by
          by_contra hn
          apply hYB
          refine Finset.mem_filter.mpr ⟨hYE, hxY, ?_⟩
          intro P hP hxP hPY
          have heq : Y ∪ P = insert x Y := by
            ext a
            constructor
            · intro ha
              rcases Finset.mem_union.mp ha with haY | haP
              · exact Finset.mem_insert.mpr (Or.inr haY)
              · by_cases hax : a = x
                · exact Finset.mem_insert.mpr (Or.inl hax)
                · exact Finset.mem_insert.mpr (Or.inr (hPY (Finset.mem_erase.mpr ⟨hax, haP⟩)))
            · intro ha
              rcases Finset.mem_insert.mp ha with hax | haY
              · subst a
                exact Finset.mem_union.mpr (Or.inr hxP)
              · exact Finset.mem_union.mpr (Or.inl haY)
          apply hn
          rw [← heq]
          rw [hL] at hP
          rw [hE] at hYE ⊢
          exact (exterior_invalid_rows_closed_under_interior_adjoining H H₀ S M hc hsub hgen hcut P hP Y hYE).1
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hins, Finset.mem_insert_self x Y⟩, ?_⟩
        intro hbad
        have hmiss : (insert x Y).erase x ∉ H := (Finset.mem_filter.mp hbad).2.2
        rw [Finset.erase_insert hxY] at hmiss
        rw [hE] at hYE
        exact hmiss (Finset.mem_sdiff.mp (Finset.mem_filter.mp hYE).1).1
      · intro Y hY Z hZ he
        change Y ∈ D \ B at hY
        change Z ∈ D \ B at hZ
        change insert x Y = insert x Z at he
        have hxY : x ∉ Y := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hY).1).2
        have hxZ : x ∉ Z := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hZ).1).2
        have her := congrArg (fun W : Finset α => W.erase x) he
        change (insert x Y).erase x = (insert x Z).erase x at her
        rw [Finset.erase_insert hxY, Finset.erase_insert hxZ] at her
        exact her
    have hD : (D \ B).card + B.card = D.card := Finset.card_sdiff_add_card_eq_card hBD
    have hU : (U \ C).card + C.card = U.card := Finset.card_sdiff_add_card_eq_card hCU
    have htotal : U.card + D.card = E.card :=
      Finset.card_filter_add_card_filter_not (s := E) (fun Y => x ∈ Y)
    change E.card + C.card ≤ 2 * U.card + B.card
    omega

theorem minimal_exterior_lift_forces_private_generator_dependencies (H S : Finset (Finset α)) (M U Y : Finset α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hY : Y ∈ H) (hU : Y \ M = U) (hmin : ∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) : ∀ p ∈ Y ∩ M, ∃ q ∈ U, ∀ G ∈ S, G ⊆ Y → q ∈ G → p ∈ G := by
    intro p hp
    let R := S.filter (fun G => G ⊆ Y ∧ p ∉ G)
    let X := R.biUnion id
    have hRS : R ⊆ S := by
      intro G hG
      exact (Finset.mem_filter.mp hG).1
    have hX : X ∈ H := by
      exact (hgen X).mpr ⟨R, hRS, rfl⟩
    have hXY : X ⊆ Y := by
      apply Finset.biUnion_subset.mpr
      intro G hG
      exact (Finset.mem_filter.mp hG).2.1
    have hpX : p ∉ X := by
      intro h
      obtain ⟨G, hG, hpG⟩ := Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp hG).2.2 hpG
    by_contra hnone
    have hcov : U ⊆ X := by
      intro q hq
      by_contra hqX
      apply hnone
      refine ⟨q, hq, ?_⟩
      intro G hGS hGY hqG
      by_contra hpG
      apply hqX
      exact Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGS, hGY, hpG⟩, hqG⟩
    have hXU : X \ M = U := by
      apply Finset.Subset.antisymm
      · intro q hq
        obtain ⟨hqX, hqM⟩ := Finset.mem_sdiff.mp hq
        rw [← hU]
        exact Finset.mem_sdiff.mpr ⟨hXY hqX, hqM⟩
      · intro q hq
        have hqY : q ∈ Y \ M := by
          rw [hU]
          exact hq
        exact Finset.mem_sdiff.mpr ⟨hcov hq, (Finset.mem_sdiff.mp hqY).2⟩
    exact hpX (hmin X hX hXU hXY ((Finset.mem_inter.mp hp).1))

theorem minimal_lift_private_exterior_point_forces_uniform_mixed_exchange (H S : Finset (Finset α)) (M U Y : Finset α) (p : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hY : Y ∈ H) (hU : Y \ M = U) (hmin : ∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) (hp : p ∈ Y ∩ M) : ∃ q ∈ U, (∀ G ∈ S, G ⊆ Y → q ∈ G → p ∈ G) ∧ ∀ X ∈ H, X \ M = U → p ∉ X → ∀ G ∈ S, G ⊆ X → q ∈ G → (G ∩ (X \ Y)).Nonempty ∧ (G ∩ M).Nonempty ∧ (G \ M).Nonempty := by
    obtain ⟨q, hqU, hdep⟩ := minimal_exterior_lift_forces_private_generator_dependencies H S M U Y hgen hY hU hmin p hp
    refine ⟨q, hqU, hdep, ?_⟩
    intro X hX hXU hpX G hG hGX hqG
    have hnsub : ¬ G ⊆ Y := by
      intro hGY
      exact hpX (hGX (hdep G hG hGY hqG))
    obtain ⟨r, hrG, hrY⟩ := Finset.not_subset.mp hnsub
    have hrX : r ∈ X := hGX hrG
    have hrM : r ∈ M := by
      by_contra hrM
      have hrU : r ∈ U := by
        rw [← hXU]
        exact Finset.mem_sdiff.mpr ⟨hrX, hrM⟩
      rw [← hU] at hrU
      exact hrY (Finset.mem_sdiff.mp hrU).1
    have hqM : q ∉ M := by
      rw [← hU] at hqU
      exact (Finset.mem_sdiff.mp hqU).2
    refine ⟨⟨r, Finset.mem_inter.mpr ⟨hrG, Finset.mem_sdiff.mpr ⟨hrX, hrY⟩⟩⟩, ?_, ?_⟩
    · exact ⟨r, Finset.mem_inter.mpr ⟨hrG, hrM⟩⟩
    · exact ⟨q, Finset.mem_sdiff.mpr ⟨hqG, hqM⟩⟩

theorem minimal_lift_minimal_cover_trace_encoding (H S : Finset (Finset α)) (M U Y : Finset α) (C : α → Finset (Finset α)) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hY : Y ∈ H) (hU : Y \ M = U) (hmin : ∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ K ∈ S, q ∈ K → K \ M ⊆ U → K ∩ M ⊆ P → P ⊆ K ∩ M) : ∃ f : α → Finset α, (∀ q ∈ U, f q ∈ C q ∧ f q ⊆ Y ∩ M) ∧ U.biUnion f = Y ∩ M := by
    classical
    have hback : ∀ K : Finset α, K \ M ⊆ U → K ∩ M ⊆ Y ∩ M → K ⊆ Y := by
      intro K hext hint x hx
      by_cases hxM : x ∈ M
      · exact (Finset.mem_inter.mp (hint (Finset.mem_inter.mpr ⟨hx, hxM⟩))).1
      · have hxU := hext (Finset.mem_sdiff.mpr ⟨hx, hxM⟩)
        rw [← hU] at hxU
        exact (Finset.mem_sdiff.mp hxU).1
    have hex : ∀ q : α, ∃ P : Finset α, q ∈ U → P ∈ C q ∧ P ⊆ Y ∩ M := by
      intro q
      by_cases hq : q ∈ U
      · have hfind : ∀ n : ℕ, ∀ G ∈ S, q ∈ G → G ⊆ Y → (G ∩ M).card = n → ∃ P : Finset α, P ∈ C q ∧ P ⊆ Y ∩ M := by
          intro n
          refine Nat.strong_induction_on n ?_
          intro k ih G hG hqG hGY hcard
          have hGM : G ∩ M ⊆ Y ∩ M := by
            intro x hx
            obtain ⟨hxG, hxM⟩ := Finset.mem_inter.mp hx
            exact Finset.mem_inter.mpr ⟨hGY hxG, hxM⟩
          have hext : G \ M ⊆ U := by
            intro x hx
            obtain ⟨hxG, hxM⟩ := Finset.mem_sdiff.mp hx
            rw [← hU]
            exact Finset.mem_sdiff.mpr ⟨hGY hxG, hxM⟩
          by_contra hnone
          apply hnone
          refine ⟨G ∩ M, (hC q hq (G ∩ M)).mpr ?_, hGM⟩
          refine ⟨⟨G, hG, hqG, hext, rfl⟩, ?_⟩
          intro K hK hqK hKext hKG
          by_contra hnot
          have hlt : (K ∩ M).card < k := by
            rw [← hcard]
            exact Finset.card_lt_card (show K ∩ M ⊂ G ∩ M from ⟨hKG, hnot⟩)
          have hKY : K ⊆ Y := by
            apply hback K hKext
            intro x hx
            exact hGM (hKG hx)
          exact hnone (ih (K ∩ M).card hlt K hK hqK hKY rfl)
        obtain ⟨R, hRS, hRY⟩ := (hgen Y).mp hY
        have hqY : q ∈ Y := by
          have hq' : q ∈ Y \ M := by
            rw [hU]
            exact hq
          exact (Finset.mem_sdiff.mp hq').1
        rw [← hRY] at hqY
        obtain ⟨G, hGR, hqG⟩ := Finset.mem_biUnion.mp hqY
        change q ∈ G at hqG
        have hGY : G ⊆ Y := by
          intro x hx
          rw [← hRY]
          exact Finset.mem_biUnion.mpr ⟨G, hGR, hx⟩
        obtain ⟨P, hPC, hPY⟩ := hfind (G ∩ M).card G (hRS hGR) hqG hGY rfl
        exact ⟨P, fun _ => ⟨hPC, hPY⟩⟩
      · exact ⟨∅, fun h => (hq h).elim⟩
    let f : α → Finset α := fun q => Classical.choose (hex q)
    have hf : ∀ q ∈ U, f q ∈ C q ∧ f q ⊆ Y ∩ M := by
      intro q hq
      exact Classical.choose_spec (hex q) hq
    refine ⟨f, hf, ?_⟩
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨q, hq, hpq⟩ := Finset.mem_biUnion.mp hp
      exact (hf q hq).2 hpq
    · intro p hp
      obtain ⟨q, hq, hdep⟩ := minimal_exterior_lift_forces_private_generator_dependencies H S M U Y hgen hY hU hmin p hp
      obtain ⟨⟨G, hG, hqG, hext, htr⟩, _⟩ := (hC q hq (f q)).mp (hf q hq).1
      have hGY : G ⊆ Y := by
        apply hback G hext
        rw [htr]
        exact (hf q hq).2
      refine Finset.mem_biUnion.mpr ⟨q, hq, ?_⟩
      rw [← htr]
      exact Finset.mem_inter.mpr ⟨hdep G hG hGY hqG, (Finset.mem_inter.mp hp).2⟩

theorem minimal_lift_private_dependencies_avoid_restricted_exterior_support (H H₀ S S₀ : Finset (Finset α)) (M U Y : Finset α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hgen₀ : ∀ X, X ∈ H₀ ↔ ∃ R ⊆ S₀, R.biUnion id = X) (hsub : S₀ ⊆ S) (hcut : ∀ G ∈ S₀, G ⊆ M ∨ G ∩ M = ∅) (hY : Y ∈ H) (hU : Y \ M = U) (hmin : ∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) : ∀ p ∈ Y ∩ M, ∃ q ∈ U, (∀ A ∈ H₀, A \ M ⊆ U → q ∉ A) ∧ (∀ G ∈ S, G ⊆ Y → q ∈ G → p ∈ G) := by
    intro p hp
    obtain ⟨q, hq, hdep⟩ := minimal_exterior_lift_forces_private_generator_dependencies H S M U Y hgen hY hU hmin p hp
    refine ⟨q, hq, ?_, hdep⟩
    intro A hA hAU hqA
    obtain ⟨R, hRS, hr⟩ := (hgen₀ A).mp hA
    have hqR : q ∈ R.biUnion id := by
      rw [hr]
      exact hqA
    obtain ⟨G, hGR, hqG⟩ := Finset.mem_biUnion.mp hqR
    have hGS : G ∈ S₀ := hRS hGR
    have hGA : G ⊆ A := by
      intro a ha
      rw [← hr]
      exact Finset.mem_biUnion.mpr ⟨G, hGR, ha⟩
    have hqYM : q ∈ Y \ M := by
      rw [hU]
      exact hq
    have hqM : q ∉ M := (Finset.mem_sdiff.mp hqYM).2
    rcases hcut G hGS with hGM | hGM
    · exact hqM (hGM hqG)
    · have havoid : ∀ a ∈ G, a ∉ M := by
        intro a ha haM
        have hi : a ∈ G ∩ M := Finset.mem_inter.mpr ⟨ha, haM⟩
        rw [hGM] at hi
        exact Finset.notMem_empty a hi
      have hGY : G ⊆ Y := by
        intro a ha
        have haU : a ∈ U := hAU (Finset.mem_sdiff.mpr ⟨hGA ha, havoid a ha⟩)
        have haYM : a ∈ Y \ M := by
          rw [hU]
          exact haU
        exact (Finset.mem_sdiff.mp haYM).1
      have hpG : p ∈ G := hdep G (hsub hGS) hGY hqG
      exact havoid p hpG (Finset.mem_inter.mp hp).2

theorem minimal_lift_recovered_from_dominating_exterior_demands (H S : Finset (Finset α)) (M U Y D : Finset α) (C : α → Finset (Finset α)) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hY : Y ∈ H) (hU : Y \ M = U) (hmin : ∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ K ∈ S, q ∈ K → K \ M ⊆ U → K ∩ M ⊆ P → P ⊆ K ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ r ∈ D, ∀ P ∈ C r, ∃ Q ∈ C q, Q ⊆ P) : ∀ f : α → Finset α, (∀ r ∈ D, f r ∈ C r ∧ f r ⊆ Y ∩ M) → D.biUnion f = Y ∩ M := by
    intro f hf
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hp
      exact (hf r hr).2 hpr
    · intro p hp
      obtain ⟨q, hq, hdep⟩ := minimal_exterior_lift_forces_private_generator_dependencies H S M U Y hgen hY hU hmin p hp
      have hforce : ∀ Q ∈ C q, Q ⊆ Y ∩ M → p ∈ Q := by
        intro Q hQ hQY
        obtain ⟨⟨G, hG, hqG, hext, htr⟩, _⟩ := (hC q hq Q).mp hQ
        have hGY : G ⊆ Y := by
          intro x hx
          by_cases hxM : x ∈ M
          · have hxQ : x ∈ Q := by
              rw [← htr]
              exact Finset.mem_inter.mpr ⟨hx, hxM⟩
            exact (Finset.mem_inter.mp (hQY hxQ)).1
          · have hxU := hext (Finset.mem_sdiff.mpr ⟨hx, hxM⟩)
            rw [← hU] at hxU
            exact (Finset.mem_sdiff.mp hxU).1
        rw [← htr]
        exact Finset.mem_inter.mpr ⟨hdep G hG hGY hqG, (Finset.mem_inter.mp hp).2⟩
      by_cases hqD : q ∈ D
      · exact Finset.mem_biUnion.mpr ⟨q, hqD, hforce (f q) (hf q hqD).1 (hf q hqD).2⟩
      · rcases hdom q (Finset.mem_sdiff.mpr ⟨hq, hqD⟩) with hempty | ⟨r, hr, hdomr⟩
        · have hpempty := hforce ∅ hempty (Finset.empty_subset (Y ∩ M))
          exact (Finset.notMem_empty p hpempty).elim
        · obtain ⟨Q, hQ, hQr⟩ := hdomr (f r) (hf r hr).1
          have hQY : Q ⊆ Y ∩ M := by
            intro x hx
            exact (hf r hr).2 (hQr hx)
          exact Finset.mem_biUnion.mpr ⟨r, hr, hQr (hforce Q hQ hQY)⟩

theorem exclusive_minimal_lift_residual_projection_packing (E L K : Finset (Finset α)) (M : Finset α) (hL : ∀ P ∈ L, P ⊆ M) (hclose : ∀ Y ∈ E, ∀ P ∈ L, Y ∪ P ∈ E) (hK : ∀ Y, Y ∈ K ↔ Y ∈ E ∧ ∀ X ∈ E, X \ M = Y \ M → X ⊆ Y → Y ⊆ X) : (∑ Y ∈ K, ((L.image (fun P => P \ Y)).filter (fun R => ∀ Z ∈ K, Z \ M = Y \ M → Z ≠ Y → ¬ Z \ Y ⊆ R)).card) ≤ E.card := by
    let D : Finset α → Finset (Finset α) := fun Y =>
      (L.image (fun P => P \ Y)).filter (fun R => ∀ Z ∈ K, Z \ M = Y \ M → Z ≠ Y → ¬ Z \ Y ⊆ R)
    let B : Finset α → Finset (Finset α) := fun Y =>
      (D Y).image (fun R => Y ∪ R)
    have hshape : ∀ Y, ∀ R ∈ D Y, (Y ∪ R) \ Y = R ∧ (Y ∪ R) \ M = Y \ M ∧ ∃ P ∈ L, Y ∪ R = Y ∪ P := by
      intro Y R hR
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR).1
      have hj : Y ∪ (P \ Y) = Y ∪ P := by
        ext a
        by_cases ha : a ∈ Y <;> simp [ha]
      rw [hj]
      refine ⟨?_, ?_, P, hP, rfl⟩
      · ext a
        by_cases ha : a ∈ Y <;> simp [ha]
      · ext a
        by_cases ha : a ∈ M
        · simp [ha]
        · have hn : a ∉ P := fun hp => ha (hL P hP hp)
          simp [hn]
    have hc : ∀ Y, (B Y).card = (D Y).card := by
      intro Y
      change ((D Y).image (fun R => Y ∪ R)).card = (D Y).card
      apply Finset.card_image_of_injOn
      intro R hR Q hQ he
      change Y ∪ R = Y ∪ Q at he
      rw [← (hshape Y R hR).1, ← (hshape Y Q hQ).1, he]
    have hd : (↑K : Set (Finset α)).PairwiseDisjoint B := by
      intro Y hY Z hZ hne
      apply Finset.disjoint_left.mpr
      intro X hXY hXZ
      obtain ⟨R, hR, hr⟩ := Finset.mem_image.mp hXY
      obtain ⟨Q, hQ, hq⟩ := Finset.mem_image.mp hXZ
      change Y ∪ R = X at hr
      change Z ∪ Q = X at hq
      have he : Z \ M = Y \ M := by
        rw [← (hshape Z Q hQ).2.1, ← (hshape Y R hR).2.1, hq, hr]
      apply (Finset.mem_filter.mp hR).2 Z hZ he (Ne.symm hne)
      intro a ha
      obtain ⟨haZ, haY⟩ := Finset.mem_sdiff.mp ha
      have haX : a ∈ X := by
        rw [← hq]
        exact Finset.mem_union.mpr (Or.inl haZ)
      rw [← hr] at haX
      exact (Finset.mem_union.mp haX).resolve_left haY
    have hsub : K.biUnion B ⊆ E := by
      intro X hX
      obtain ⟨Y, hY, hXY⟩ := Finset.mem_biUnion.mp hX
      obtain ⟨R, hR, hr⟩ := Finset.mem_image.mp hXY
      change Y ∪ R = X at hr
      obtain ⟨P, hP, hj⟩ := (hshape Y R hR).2.2
      rw [← hr, hj]
      exact hclose Y ((hK Y).mp hY).1 P hP
    have hb := Finset.card_le_card hsub
    rw [Finset.card_biUnion hd] at hb
    have heq : (∑ Y ∈ K, (B Y).card) = ∑ Y ∈ K, (D Y).card := by
      apply Finset.sum_congr rfl
      intro Y _
      exact hc Y
    rw [heq] at hb
    exact hb

theorem retained_demand_forces_uniform_minimal_lift_exchange (H S : Finset (Finset α)) (M U Y D : Finset α) (C : α → Finset (Finset α)) (p : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hY : Y ∈ H) (hU : Y \ M = U) (hmin : ∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ K ∈ S, q ∈ K → K \ M ⊆ U → K ∩ M ⊆ P → P ⊆ K ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ r ∈ D, ∀ P ∈ C r, ∃ Q ∈ C q, Q ⊆ P) (hp : p ∈ Y ∩ M) : ∃ r ∈ D, (∃ P ∈ C r, P ⊆ Y ∩ M) ∧ (∀ P ∈ C r, P ⊆ Y ∩ M → p ∈ P) ∧ ∀ X ∈ H, X \ M = U → p ∉ X → ∀ P ∈ C r, P ⊆ X ∩ M → (P ∩ (X \ Y)).Nonempty := by
    classical
    obtain ⟨f, hf, _⟩ := minimal_lift_minimal_cover_trace_encoding H S M U Y C hgen hY hU hmin hC
    have hex : ∃ r ∈ D, ∀ P ∈ C r, P ⊆ Y ∩ M → p ∈ P := by
      by_contra hn
      have hchoice : ∀ r : α, ∃ P : Finset α, r ∈ D → P ∈ C r ∧ P ⊆ Y ∩ M ∧ p ∉ P := by
        intro r
        by_cases hr : r ∈ D
        · by_contra hbad
          apply hn
          refine ⟨r, hr, ?_⟩
          intro P hP hPY
          by_contra hpP
          exact hbad ⟨P, fun _ => ⟨hP, hPY, hpP⟩⟩
        · exact ⟨∅, fun h => (hr h).elim⟩
      let g : α → Finset α := fun r => Classical.choose (hchoice r)
      have hg : ∀ r ∈ D, g r ∈ C r ∧ g r ⊆ Y ∩ M ∧ p ∉ g r := by
        intro r hr
        exact Classical.choose_spec (hchoice r) hr
      have hrec := minimal_lift_recovered_from_dominating_exterior_demands H S M U Y D C hgen hY hU hmin hC hD hdom g (fun r hr => ⟨(hg r hr).1, (hg r hr).2.1⟩)
      have hmem : p ∈ D.biUnion g := by
        rw [hrec]
        exact hp
      obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hmem
      exact (hg r hr).2.2 hpr
    obtain ⟨r, hr, hforce⟩ := hex
    refine ⟨r, hr, ⟨f r, hf r (hD hr)⟩, hforce, ?_⟩
    intro X hX hXU hpX P hP hPX
    by_contra hnone
    have hPY : P ⊆ Y ∩ M := by
      intro x hx
      obtain ⟨hxX, hxM⟩ := Finset.mem_inter.mp (hPX hx)
      refine Finset.mem_inter.mpr ⟨?_, hxM⟩
      by_contra hxY
      exact hnone ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hxX, hxY⟩⟩⟩
    exact hpX (Finset.mem_inter.mp (hPX (hforce P hP hPY))).1

theorem ranked_lift_residual_projection_exact_packing (E L K : Finset (Finset α)) (rank : Finset α → ℕ) (hK : K ⊆ E) (hclose : ∀ Y ∈ E, ∀ P ∈ L, Y ∪ P ∈ E) (hrank : ∀ Y ∈ K, ∀ Z ∈ K, rank Y = rank Z → Y = Z) : (∑ Y ∈ K, ((L.image (fun P => P \ Y)).filter (fun R => ∀ Z ∈ K, rank Z < rank Y → Y ∪ R ∉ L.image (fun Q => Z ∪ Q))).card) = (K.biUnion (fun Y => L.image (fun P => Y ∪ P))).card ∧ (K.biUnion (fun Y => L.image (fun P => Y ∪ P))) ⊆ E := by
    let A : Finset α → Finset (Finset α) := fun Y =>
      L.image (fun P => Y ∪ P)
    let D : Finset α → Finset (Finset α) := fun Y =>
      (L.image (fun P => P \ Y)).filter (fun R => ∀ Z ∈ K, rank Z < rank Y → Y ∪ R ∉ L.image (fun Q => Z ∪ Q))
    let B : Finset α → Finset (Finset α) := fun Y =>
      (D Y).image (fun R => Y ∪ R)
    have hj : ∀ Y P : Finset α, Y ∪ (P \ Y) = Y ∪ P := by
      intro Y P
      ext a
      by_cases ha : a ∈ Y <;> simp [ha]
    have hrec : ∀ Y, ∀ R ∈ D Y, (Y ∪ R) \ Y = R := by
      intro Y R hR
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR).1
      rw [hj]
      ext a
      by_cases ha : a ∈ Y <;> simp [ha]
    have hc : ∀ Y, (B Y).card = (D Y).card := by
      intro Y
      change ((D Y).image (fun R => Y ∪ R)).card = (D Y).card
      apply Finset.card_image_of_injOn
      intro R hR Q hQ he
      change Y ∪ R = Y ∪ Q at he
      rw [← hrec Y R hR, ← hrec Y Q hQ, he]
    have hmem : ∀ Y X, X ∈ B Y ↔ X ∈ A Y ∧ ∀ Z ∈ K, rank Z < rank Y → X ∉ A Z := by
      intro Y X
      constructor
      · intro hX
        obtain ⟨R, hR, hr⟩ := Finset.mem_image.mp hX
        change Y ∪ R = X at hr
        rw [← hr]
        refine ⟨?_, (Finset.mem_filter.mp hR).2⟩
        obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hR).1
        exact Finset.mem_image.mpr ⟨P, hP, (hj Y P).symm⟩
      · rintro ⟨hX, hfirst⟩
        obtain ⟨P, hP, hp⟩ := Finset.mem_image.mp hX
        change Y ∪ P = X at hp
        have hr : Y ∪ (P \ Y) = X := (hj Y P).trans hp
        refine Finset.mem_image.mpr ⟨P \ Y, ?_, hr⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨P, hP, rfl⟩, ?_⟩
        intro Z hZ hlt
        rw [hr]
        exact hfirst Z hZ hlt
    have hd : (↑K : Set (Finset α)).PairwiseDisjoint B := by
      intro Y hY Z hZ hne
      apply Finset.disjoint_left.mpr
      intro X hXY hXZ
      obtain ⟨hy, hfy⟩ := (hmem Y X).mp hXY
      obtain ⟨hz, hfz⟩ := (hmem Z X).mp hXZ
      rcases lt_trichotomy (rank Y) (rank Z) with h | h | h
      · exact hfz Y hY h hy
      · exact hne (hrank Y hY Z hZ h)
      · exact hfy Z hZ h hz
    have hcover : ∀ n : ℕ, ∀ Y ∈ K, rank Y < n → ∀ X ∈ A Y, X ∈ K.biUnion B := by
      intro n
      induction n with
      | zero =>
        intro Y hY hlt
        omega
      | succ n ih =>
        intro Y hY hlt X hX
        by_cases he : ∃ Z ∈ K, rank Z < rank Y ∧ X ∈ A Z
        · obtain ⟨Z, hZ, hzy, hz⟩ := he
          exact ih Z hZ (by omega) X hz
        · apply Finset.mem_biUnion.mpr
          refine ⟨Y, hY, (hmem Y X).mpr ⟨hX, ?_⟩⟩
          intro Z hZ hzy hz
          exact he ⟨Z, hZ, hzy, hz⟩
    have heq : K.biUnion B = K.biUnion A := by
      apply Finset.Subset.antisymm
      · intro X hX
        obtain ⟨Y, hY, hXY⟩ := Finset.mem_biUnion.mp hX
        exact Finset.mem_biUnion.mpr ⟨Y, hY, ((hmem Y X).mp hXY).1⟩
      · intro X hX
        obtain ⟨Y, hY, hXY⟩ := Finset.mem_biUnion.mp hX
        exact hcover (rank Y + 1) Y hY (Nat.lt_succ_self _) X hXY
    change (∑ Y ∈ K, (D Y).card) = (K.biUnion A).card ∧ K.biUnion A ⊆ E
    constructor
    · rw [← heq, Finset.card_biUnion hd]
      apply Finset.sum_congr rfl
      intro Y hY
      exact (hc Y).symm
    · intro X hX
      obtain ⟨Y, hY, hXY⟩ := Finset.mem_biUnion.mp hX
      obtain ⟨P, hP, hp⟩ := Finset.mem_image.mp hXY
      change Y ∪ P = X at hp
      rw [← hp]
      exact hclose Y (hK hY) P hP

theorem inaccessible_pair_single_demand_conflict_excludes_minimal_extensions (H S L : Finset (Finset α)) (M U W D : Finset α) (C : α → Finset (Finset α)) (p t r : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hW : W ∈ H) (hU : W \ M = U) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ K ∈ S, q ∈ K → K \ M ⊆ U → K ∩ M ⊆ P → P ⊆ K ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ s ∈ D, ∀ P ∈ C s, ∃ Q ∈ C q, Q ⊆ P) (hp : p ∈ W ∩ M) (ht : t ∈ W ∩ M) (hne : p ≠ t) (hr : r ∈ D) (hinacc : ∀ A ∈ L, A ⊆ W → p ∉ A ∧ t ∉ A) (hother : ∀ s ∈ D, s ≠ r → ∀ P ∈ C s, P ⊆ W ∩ M → p ∉ P ∧ t ∉ P) (hconflict : ∀ P ∈ C r, P ⊆ W ∩ M → p ∉ P ∨ t ∉ P) : ∀ Y ∈ H, Y \ M = U → (∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) → ∀ A ∈ L, Y ∪ A ≠ W := by
    intro Y hY hYU hmin A hA heq
    have hsub : Y ∪ A ⊆ W := by
      rw [heq]
    obtain ⟨hYW, hAW⟩ := Finset.union_subset_iff.mp hsub
    obtain ⟨hpA, htA⟩ := hinacc A hA hAW
    have hpY : p ∈ Y ∩ M := by
      obtain ⟨hpW, hpM⟩ := Finset.mem_inter.mp hp
      rw [← heq] at hpW
      exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hpW).resolve_right hpA, hpM⟩
    have htY : t ∈ Y ∩ M := by
      obtain ⟨htW, htM⟩ := Finset.mem_inter.mp ht
      rw [← heq] at htW
      exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp htW).resolve_right htA, htM⟩
    have htrace : Y ∩ M ⊆ W ∩ M :=
      Finset.inter_subset_inter hYW (Finset.Subset.refl M)
    obtain ⟨s, hs, ⟨P, hP, hPY⟩, hforcep, _⟩ :=
      retained_demand_forces_uniform_minimal_lift_exchange H S M U Y D C p hgen hY hYU hmin hC hD hdom hpY
    obtain ⟨u, hu, ⟨Q, hQ, hQY⟩, hforcet, _⟩ :=
      retained_demand_forces_uniform_minimal_lift_exchange H S M U Y D C t hgen hY hYU hmin hC hD hdom htY
    have hPW : P ⊆ W ∩ M := fun _ hx => htrace (hPY hx)
    have hQW : Q ⊆ W ∩ M := fun _ hx => htrace (hQY hx)
    have hsr : s = r := by
      by_contra hne'
      exact (hother s hs hne' P hP hPW).1 (hforcep P hP hPY)
    have hur : u = r := by
      by_contra hne'
      exact (hother u hu hne' Q hQ hQW).2 (hforcet Q hQ hQY)
    subst s
    subst u
    rcases hconflict P hP hPW with hpP | htP
    · exact hpP (hforcep P hP hPY)
    · exact htP (hforcet P hP hPY)

theorem inaccessible_trace_capacity_deficit_excludes_minimal_extensions (H S L : Finset (Finset α)) (M U W D B : Finset α) (C : α → Finset (Finset α)) (k : α → ℕ) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hU : W \ M = U) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ K ∈ S, q ∈ K → K \ M ⊆ U → K ∩ M ⊆ P → P ⊆ K ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ r ∈ D, ∀ P ∈ C r, ∃ Q ∈ C q, Q ⊆ P) (hB : B ⊆ W ∩ M) (hinacc : ∀ A ∈ L, A ⊆ W → A ∩ B = ∅) (hcap : ∀ r ∈ D, ∀ P ∈ C r, P ⊆ W ∩ M → (P ∩ B).card ≤ k r) (hdef : (∑ r ∈ D, k r) < B.card) : ∀ Y ∈ H, Y \ M = U → (∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) → ∀ A ∈ L, Y ∪ A ≠ W := by
    intro Y hY hYU hmin A hA heq
    have hsub : Y ∪ A ⊆ W := by
      rw [heq]
    obtain ⟨hYW, hAW⟩ := Finset.union_subset_iff.mp hsub
    have hAB := hinacc A hA hAW
    have hBY : B ⊆ Y ∩ M := by
      intro p hp
      obtain ⟨hpW, hpM⟩ := Finset.mem_inter.mp (hB hp)
      have hpA : p ∉ A := by
        intro ha
        have hx : p ∈ A ∩ B := Finset.mem_inter.mpr ⟨ha, hp⟩
        rw [hAB] at hx
        exact Finset.notMem_empty p hx
      rw [← heq] at hpW
      exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hpW).resolve_right hpA, hpM⟩
    obtain ⟨f, hf, _⟩ := minimal_lift_minimal_cover_trace_encoding H S M U Y C hgen hY hYU hmin hC
    have hfD : ∀ r ∈ D, f r ∈ C r ∧ f r ⊆ Y ∩ M := by
      intro r hr
      exact hf r (hD hr)
    have hrec := minimal_lift_recovered_from_dominating_exterior_demands H S M U Y D C hgen hY hYU hmin hC hD hdom f hfD
    have hcover : B ⊆ D.biUnion (fun r => f r ∩ B) := by
      intro p hp
      have hpY := hBY hp
      rw [← hrec] at hpY
      obtain ⟨r, hr, hpr⟩ := Finset.mem_biUnion.mp hpY
      exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_inter.mpr ⟨hpr, hp⟩⟩
    have htrace : Y ∩ M ⊆ W ∩ M := Finset.inter_subset_inter hYW (Finset.Subset.refl M)
    have hbound : ∀ r ∈ D, (f r ∩ B).card ≤ k r := by
      intro r hr
      obtain ⟨hfr, hfrY⟩ := hfD r hr
      exact hcap r hr (f r) hfr (fun _ hx => htrace (hfrY hx))
    have hsum : ∀ E : Finset α, E ⊆ D → (∑ r ∈ E, (f r ∩ B).card) ≤ ∑ r ∈ E, k r := by
      intro E
      refine Finset.induction_on E ?_ ?_
      · intro hE
        simp
      · intro r F hr ih hE
        rw [Finset.sum_insert hr, Finset.sum_insert hr]
        have hrD : r ∈ D := hE (Finset.mem_insert_self r F)
        have hFD : F ⊆ D := by
          intro s hs
          exact hE (Finset.mem_insert_of_mem hs)
        exact Nat.add_le_add (hbound r hrD) (ih hFD)
    have hle : B.card ≤ ∑ r ∈ D, k r := by
      calc
        B.card ≤ (D.biUnion (fun r => f r ∩ B)).card := Finset.card_le_card hcover
        _ ≤ ∑ r ∈ D, (f r ∩ B).card := Finset.card_biUnion_le
        _ ≤ ∑ r ∈ D, k r := hsum D (Finset.Subset.refl D)
    exact (Nat.not_lt_of_ge hle) hdef

theorem exclusive_extension_iff_persistent_private_exterior_dependencies (H S : Finset (Finset α)) (M U Y W : Finset α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hY : Y ∈ H) (hYU : Y \ M = U) (hmin : ∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) (hYW : Y ⊆ W) (hWU : W \ M = U) : (∀ Z ∈ H, Z \ M = U → Z ⊆ W → (∀ X ∈ H, X \ M = U → X ⊆ Z → Z ⊆ X) → Z = Y) ↔ ∀ p ∈ Y ∩ M, ∃ q ∈ U, ∀ G ∈ S, G ⊆ W → q ∈ G → p ∈ G := by
    constructor
    · intro huniq
      have hall : ∀ n : ℕ, ∀ X ∈ H, X \ M = U → X ⊆ W → X.card < n → Y ⊆ X := by
        intro n
        induction n with
        | zero =>
          intro X hX hXU hXW hn
          omega
        | succ n ih =>
          intro X hX hXU hXW hn
          by_cases hex : ∃ Z ∈ H, Z \ M = U ∧ Z ⊆ X ∧ ¬ X ⊆ Z
          · obtain ⟨Z, hZ, hZU, hZX, hnXZ⟩ := hex
            have hlt : Z.card < X.card := by
              by_contra hnot
              have heq : Z = X :=
                (Finset.subset_iff_eq_of_card_le (Nat.le_of_not_gt hnot)).mp hZX
              apply hnXZ
              rw [heq]
            have hZW : Z ⊆ W := fun a ha => hXW (hZX ha)
            have hYZ := ih Z hZ hZU hZW (by omega)
            exact fun a ha => hZX (hYZ ha)
          · have hminimal : ∀ Z ∈ H, Z \ M = U → Z ⊆ X → X ⊆ Z := by
              intro Z hZ hZU hZX
              by_contra hnXZ
              exact hex ⟨Z, hZ, hZU, hZX, hnXZ⟩
            have heq := huniq X hX hXU hXW hminimal
            rw [heq]
      intro p hp
      by_contra hfail
      let R := S.filter (fun G => G ⊆ W ∧ p ∉ G)
      let V := R.biUnion id
      have hRS : R ⊆ S := Finset.filter_subset _ _
      have hV : V ∈ H := (hgen V).mpr ⟨R, hRS, rfl⟩
      have hVW : V ⊆ W := by
        intro a ha
        obtain ⟨G, hG, haG⟩ := Finset.mem_biUnion.mp ha
        exact (Finset.mem_filter.mp hG).2.1 haG
      have hpV : p ∉ V := by
        intro hp'
        obtain ⟨G, hG, hpG⟩ := Finset.mem_biUnion.mp hp'
        exact (Finset.mem_filter.mp hG).2.2 hpG
      have hVU : V \ M = U := by
        apply Finset.Subset.antisymm
        · intro a ha
          obtain ⟨haV, haM⟩ := Finset.mem_sdiff.mp ha
          rw [← hWU]
          exact Finset.mem_sdiff.mpr ⟨hVW haV, haM⟩
        · intro q hq
          have hqW : q ∈ W \ M := by
            rw [hWU]
            exact hq
          refine Finset.mem_sdiff.mpr ⟨?_, (Finset.mem_sdiff.mp hqW).2⟩
          by_contra hqV
          apply hfail
          refine ⟨q, hq, ?_⟩
          intro G hG hGW hqG
          by_contra hpG
          have hGR : G ∈ R := Finset.mem_filter.mpr ⟨hG, hGW, hpG⟩
          exact hqV (Finset.mem_biUnion.mpr ⟨G, hGR, hqG⟩)
      have hYV := hall (V.card + 1) V hV hVU hVW (Nat.lt_succ_self _)
      exact hpV (hYV (Finset.mem_inter.mp hp).1)
    · intro hpersist Z hZ hZU hZW hZmin
      obtain ⟨R, hRS, hRZ⟩ := (hgen Z).mp hZ
      have hYZ : Y ⊆ Z := by
        intro p hpY
        by_cases hpM : p ∈ M
        · obtain ⟨q, hqU, hdep⟩ := hpersist p (Finset.mem_inter.mpr ⟨hpY, hpM⟩)
          have hqZ : q ∈ Z \ M := by
            rw [hZU]
            exact hqU
          have hqR : q ∈ R.biUnion id := by
            rw [hRZ]
            exact (Finset.mem_sdiff.mp hqZ).1
          obtain ⟨G, hGR, hqG⟩ := Finset.mem_biUnion.mp hqR
          have hGZ : G ⊆ Z := by
            intro a ha
            rw [← hRZ]
            exact Finset.mem_biUnion.mpr ⟨G, hGR, ha⟩
          have hGW : G ⊆ W := fun a ha => hZW (hGZ ha)
          exact hGZ (hdep G (hRS hGR) hGW hqG)
        · have hpU : p ∈ U := by
            rw [← hYU]
            exact Finset.mem_sdiff.mpr ⟨hpY, hpM⟩
          have hpZ : p ∈ Z \ M := by
            rw [hZU]
            exact hpU
          exact (Finset.mem_sdiff.mp hpZ).1
      exact Finset.Subset.antisymm (hZmin Y hY hYU hYZ) hYZ

theorem inaccessible_avoiding_traces_exclude_ranked_lift_extensions (H S L : Finset (Finset α)) (M U W D B : Finset α) (C : α → Finset (Finset α)) (p : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hU : W \ M = U) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ K ∈ S, q ∈ K → K \ M ⊆ U → K ∩ M ⊆ P → P ⊆ K ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ r ∈ D, ∀ P ∈ C r, ∃ Q ∈ C q, Q ⊆ P) (hB : B ⊆ W ∩ M) (hp : p ∈ B) (hinacc : ∀ A ∈ L, A ⊆ W → A ∩ B = ∅) (havoid : ∀ r ∈ D, ∃ P ∈ C r, P ⊆ B ∧ p ∉ P) : ∀ Y ∈ H, Y \ M = U → (∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) → ∀ A ∈ L, Y ∪ A ≠ W := by
    intro Y hY hYU hmin A hA heq
    have hAW : A ⊆ W := by
      rw [← heq]
      exact Finset.subset_union_right
    have hAB := hinacc A hA hAW
    have hBY : B ⊆ Y ∩ M := by
      intro x hx
      obtain ⟨hxW, hxM⟩ := Finset.mem_inter.mp (hB hx)
      have hxA : x ∉ A := by
        intro ha
        have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨ha, hx⟩
        rw [hAB] at hxAB
        exact Finset.notMem_empty x hxAB
      rw [← heq] at hxW
      exact Finset.mem_inter.mpr ⟨(Finset.mem_union.mp hxW).resolve_right hxA, hxM⟩
    obtain ⟨r, hr, _, hforce, _⟩ := retained_demand_forces_uniform_minimal_lift_exchange H S M U Y D C p hgen hY hYU hmin hC hD hdom (hBY hp)
    obtain ⟨P, hP, hPB, hpP⟩ := havoid r hr
    have hPY : P ⊆ Y ∩ M := by
      intro x hx
      exact hBY (hPB hx)
    exact hpP (hforce P hP hPY)

theorem competing_minimal_lift_residuals_bounded_by_private_exchange_events (H S L : Finset (Finset α)) (M U Y : Finset α) (q : α → α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hY : Y ∈ H) (hU : Y \ M = U) (hmin : ∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) (hprivate : ∀ p ∈ Y ∩ M, q p ∈ U ∧ ∀ G ∈ S, G ⊆ Y → q p ∈ G → p ∈ G) : ((L.image (fun P => P \ Y)).filter (fun R => ∃ Z ∈ H, Z \ M = U ∧ Z ⊆ Y ∪ R ∧ Z ≠ Y ∧ ∀ X ∈ H, X \ M = U → X ⊆ Z → Z ⊆ X)).card ≤ ∑ p ∈ Y ∩ M, ((L.image (fun P => P \ Y)).filter (fun R => ∃ G ∈ S, q p ∈ G ∧ p ∉ G ∧ (G \ Y).Nonempty ∧ G \ Y ⊆ R)).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_biUnion_le (s := Y ∩ M) (t := fun p => (L.image (fun P => P \ Y)).filter (fun R => ∃ G ∈ S, q p ∈ G ∧ p ∉ G ∧ (G \ Y).Nonempty ∧ G \ Y ⊆ R)))
    intro R hR
    obtain ⟨hRL, Z, hZ, hZU, hZsub, hne, hZmin⟩ := Finset.mem_filter.mp hR
    have hmiss : ∃ p ∈ Y, p ∉ Z := by
      by_contra hnone
      have hYZ : Y ⊆ Z := by
        intro a ha
        by_contra haZ
        exact hnone ⟨a, ha, haZ⟩
      exact hne (Finset.Subset.antisymm (hZmin Y hY hU hYZ) hYZ)
    obtain ⟨p, hpY, hpZ⟩ := hmiss
    have hpM : p ∈ M := by
      by_contra hp
      have hpZU : p ∈ Z \ M := by
        rw [hZU, ← hU]
        exact Finset.mem_sdiff.mpr ⟨hpY, hp⟩
      exact hpZ (Finset.mem_sdiff.mp hpZU).1
    have hp : p ∈ Y ∩ M := Finset.mem_inter.mpr ⟨hpY, hpM⟩
    obtain ⟨hqU, hdep⟩ := hprivate p hp
    have hqZ : q p ∈ Z \ M := by
      rw [hZU]
      exact hqU
    obtain ⟨T, hTS, hTZ⟩ := (hgen Z).mp hZ
    have hqT : q p ∈ T.biUnion id := by
      rw [hTZ]
      exact (Finset.mem_sdiff.mp hqZ).1
    obtain ⟨G, hGT, hqG⟩ := Finset.mem_biUnion.mp hqT
    have hGZ : G ⊆ Z := by
      intro a ha
      rw [← hTZ]
      exact Finset.mem_biUnion.mpr ⟨G, hGT, ha⟩
    have hpG : p ∉ G := fun h => hpZ (hGZ h)
    have hnon : (G \ Y).Nonempty := by
      by_contra hempty
      have hGY : G ⊆ Y := by
        intro a ha
        by_contra haY
        exact hempty ⟨a, Finset.mem_sdiff.mpr ⟨ha, haY⟩⟩
      exact hpG (hdep G (hTS hGT) hGY hqG)
    have hres : G \ Y ⊆ R := by
      intro a ha
      obtain ⟨haG, haY⟩ := Finset.mem_sdiff.mp ha
      rcases Finset.mem_union.mp (hZsub (hGZ haG)) with h | h
      · exact (haY h).elim
      · exact h
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hRL, G, hTS hGT, hqG, hpG, hnon, hres⟩⟩

theorem ranked_lift_packing_with_inaccessible_avoiding_rows (H S E L K J : Finset (Finset α)) (M U D : Finset α) (C : α → Finset (Finset α)) (rank : Finset α → ℕ) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hK : K ⊆ E) (hmin : ∀ Y ∈ K, Y ∈ H ∧ Y \ M = U ∧ ∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) (hclose : ∀ Y ∈ E, ∀ P ∈ L, Y ∪ P ∈ E) (hrank : ∀ Y ∈ K, ∀ Z ∈ K, rank Y = rank Z → Y = Z) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ G ∈ S, q ∈ G → G \ M ⊆ U → G ∩ M ⊆ P → P ⊆ G ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ r ∈ D, ∀ P ∈ C r, ∃ Q ∈ C q, Q ⊆ P) (hJ : J ⊆ E) (hcert : ∀ W ∈ J, W \ M = U ∧ ∃ B ⊆ W ∩ M, ∃ p ∈ B, (∀ A ∈ L, A ⊆ W → A ∩ B = ∅) ∧ ∀ r ∈ D, ∃ P ∈ C r, P ⊆ B ∧ p ∉ P) : J.card + (∑ Y ∈ K, ((L.image (fun P => P \ Y)).filter (fun R => ∀ Z ∈ K, rank Z < rank Y → Y ∪ R ∉ L.image (fun Q => Z ∪ Q))).card) ≤ E.card := by
    obtain ⟨hpack, hsub⟩ := ranked_lift_residual_projection_exact_packing E L K rank hK hclose hrank
    have hdisj : Disjoint J (K.biUnion (fun Y => L.image (fun P => Y ∪ P))) := by
      apply Finset.disjoint_left.mpr
      intro W hW hmem
      obtain ⟨Y, hY, hrow⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨A, hA, heq⟩ := Finset.mem_image.mp hrow
      obtain ⟨hWH, B, hB, p, hp, hinacc, havoid⟩ := hcert W hW
      obtain ⟨hYH, hYU, hminimal⟩ := hmin Y hY
      exact inaccessible_avoiding_traces_exclude_ranked_lift_extensions H S L M U W D B C p hgen hWH hC hD hdom hB hp hinacc havoid Y hYH hYU hminimal A hA heq
    rw [hpack, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hJ hsub)

theorem competing_lift_iff_all_private_witnesses_activated (H S : Finset (Finset α)) (M U Y R : Finset α) (hgen : ∀ X, X ∈ H ↔ ∃ D ⊆ S, D.biUnion id = X) (hY : Y ∈ H) (hU : Y \ M = U) (hmin : ∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) (hR : R ⊆ M) : (∃ Z ∈ H, Z \ M = U ∧ Z ⊆ Y ∪ R ∧ Z ≠ Y ∧ ∀ X ∈ H, X \ M = U → X ⊆ Z → Z ⊆ X) ↔ ∃ p ∈ Y ∩ M, ∀ q ∈ U, (∀ G ∈ S, G ⊆ Y → q ∈ G → p ∈ G) → ∃ G ∈ S, q ∈ G ∧ p ∉ G ∧ (G \ Y).Nonempty ∧ G \ Y ⊆ R := by
    constructor
    · rintro ⟨Z, hZ, hZU, hZsub, hne, hZmin⟩
      have hmiss : ∃ p ∈ Y, p ∉ Z := by
        by_contra hnone
        have hYZ : Y ⊆ Z := by
          intro a ha
          by_contra haZ
          exact hnone ⟨a, ha, haZ⟩
        exact hne (Finset.Subset.antisymm (hZmin Y hY hU hYZ) hYZ)
      obtain ⟨p, hpY, hpZ⟩ := hmiss
      have hpM : p ∈ M := by
        by_contra hp
        have hpZU : p ∈ Z \ M := by
          rw [hZU, ← hU]
          exact Finset.mem_sdiff.mpr ⟨hpY, hp⟩
        exact hpZ (Finset.mem_sdiff.mp hpZU).1
      refine ⟨p, Finset.mem_inter.mpr ⟨hpY, hpM⟩, ?_⟩
      intro q hqU hdep
      have hqZ : q ∈ Z \ M := by
        rw [hZU]
        exact hqU
      obtain ⟨D, hDS, hDZ⟩ := (hgen Z).mp hZ
      have hqD : q ∈ D.biUnion id := by
        rw [hDZ]
        exact (Finset.mem_sdiff.mp hqZ).1
      obtain ⟨G, hGD, hqG⟩ := Finset.mem_biUnion.mp hqD
      have hGZ : G ⊆ Z := by
        intro a ha
        rw [← hDZ]
        exact Finset.mem_biUnion.mpr ⟨G, hGD, ha⟩
      have hpG : p ∉ G := fun h => hpZ (hGZ h)
      have hnon : (G \ Y).Nonempty := by
        by_contra hempty
        have hGY : G ⊆ Y := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hempty)
        exact hpG (hdep G (hDS hGD) hGY hqG)
      refine ⟨G, hDS hGD, hqG, hpG, hnon, ?_⟩
      intro a ha
      obtain ⟨haG, haY⟩ := Finset.mem_sdiff.mp ha
      rcases Finset.mem_union.mp (hZsub (hGZ haG)) with h | h
      · exact (haY h).elim
      · exact h
    · rintro ⟨p, hp, hact⟩
      by_contra hnone
      have huniq : ∀ Z ∈ H, Z \ M = U → Z ⊆ Y ∪ R → (∀ X ∈ H, X \ M = U → X ⊆ Z → Z ⊆ X) → Z = Y := by
        intro Z hZ hZU hZsub hZmin
        by_contra hne
        exact hnone ⟨Z, hZ, hZU, hZsub, hne, hZmin⟩
      have hYW : Y ⊆ Y ∪ R := by
        intro a ha
        exact Finset.mem_union.mpr (Or.inl ha)
      have hWU : (Y ∪ R) \ M = U := by
        rw [← hU]
        ext a
        constructor
        · intro ha
          obtain ⟨haW, haM⟩ := Finset.mem_sdiff.mp ha
          rcases Finset.mem_union.mp haW with haY | haR
          · exact Finset.mem_sdiff.mpr ⟨haY, haM⟩
          · exact (haM (hR haR)).elim
        · intro ha
          obtain ⟨haY, haM⟩ := Finset.mem_sdiff.mp ha
          exact Finset.mem_sdiff.mpr ⟨hYW haY, haM⟩
      obtain ⟨q, hqU, hdep⟩ := (exclusive_extension_iff_persistent_private_exterior_dependencies H S M U Y (Y ∪ R) hgen hY hU hmin hYW hWU).mp huniq p hp
      have hprivate : ∀ G ∈ S, G ⊆ Y → q ∈ G → p ∈ G := by
        intro G hG hGY hqG
        exact hdep G hG (fun a ha => hYW (hGY ha)) hqG
      obtain ⟨G, hG, hqG, hpG, _, hres⟩ := hact q hqU hprivate
      have hGW : G ⊆ Y ∪ R := by
        intro a ha
        by_cases haY : a ∈ Y
        · exact Finset.mem_union.mpr (Or.inl haY)
        · exact Finset.mem_union.mpr (Or.inr (hres (Finset.mem_sdiff.mpr ⟨ha, haY⟩)))
      exact hpG (hdep G hG hGW hqG)

theorem forced_trace_core_excludes_minimal_extensions_below_ceiling (H S L : Finset (Finset α)) (M U W D B F : Finset α) (C : α → Finset (Finset α)) (p : α) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hU : W \ M = U) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ K ∈ S, q ∈ K → K \ M ⊆ U → K ∩ M ⊆ P → P ⊆ K ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ r ∈ D, ∀ P ∈ C r, ∃ Q ∈ C q, Q ⊆ P) (hB : B ⊆ W ∩ M) (hF : F ⊆ W ∩ M) (hp : p ∈ B) (hinacc : ∀ A ∈ L, A ⊆ W → A ∩ B = ∅) (hforce : ∀ x ∈ F, ∃ r ∈ D, ∀ P ∈ C r, P ⊆ W ∩ M → x ∈ P) (havoid : ∀ r ∈ D, ∃ P ∈ C r, P ⊆ B ∪ F ∧ p ∉ P) : ∀ Y ∈ H, Y \ M = U → (∀ X ∈ H, X \ M = U → X ⊆ Y → Y ⊆ X) → ∀ A ∈ L, B ⊆ Y ∪ A → Y ∪ A ⊆ W → False := by
    intro Y hY hYU hmin A hA hlow hhigh
    have hYW : Y ⊆ W := by
      intro x hx
      exact hhigh (Finset.mem_union.mpr (Or.inl hx))
    have hAW : A ⊆ W := by
      intro x hx
      exact hhigh (Finset.mem_union.mpr (Or.inr hx))
    have hBY : B ⊆ Y ∩ M := by
      intro x hx
      have hxM := (Finset.mem_inter.mp (hB hx)).2
      rcases Finset.mem_union.mp (hlow hx) with hxY | hxA
      · exact Finset.mem_inter.mpr ⟨hxY, hxM⟩
      · have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hx⟩
        rw [hinacc A hA hAW] at hxAB
        exact False.elim (Finset.notMem_empty x hxAB)
    obtain ⟨f, hf, heq⟩ := minimal_lift_minimal_cover_trace_encoding H S M U Y C hgen hY hYU hmin hC
    have hFY : F ⊆ Y ∩ M := by
      intro x hx
      obtain ⟨r, hr, hforced⟩ := hforce x hx
      obtain ⟨hrC, hrY⟩ := hf r (hD hr)
      have hrW : f r ⊆ W ∩ M := by
        intro t ht
        obtain ⟨htY, htM⟩ := Finset.mem_inter.mp (hrY ht)
        exact Finset.mem_inter.mpr ⟨hYW htY, htM⟩
      exact hrY (hforced (f r) hrC hrW)
    obtain ⟨r, hr, hex, hrequired, hexchange⟩ := retained_demand_forces_uniform_minimal_lift_exchange H S M U Y D C p hgen hY hYU hmin hC hD hdom (hBY hp)
    obtain ⟨P, hPC, hPsub, hpP⟩ := havoid r hr
    exact hpP (hrequired P hPC (Finset.Subset.trans hPsub (Finset.union_subset hBY hFY)))

theorem opposite_private_exchange_labels_force_separated_residual_thresholds (H S S₀ : Finset (Finset α)) (T M U Y R : Finset α) (a b z p q r : α) (hgen : ∀ X, X ∈ H ↔ ∃ D ⊆ S, D.biUnion id = X) (hsub : S₀ ⊆ S) (hcut : ∀ G ∈ S₀, G ⊆ M ∨ G ∩ M = ∅) (hMT : M ∩ T = {z}) (ha : a ∈ T.erase z) (hb : b ∈ T.erase z) (hab : a ≠ b) (hY : Y ∈ H) (hU : Y \ M = U) (hR : R ⊆ M) (hp : p ∈ Y ∩ M) (hq : q ∈ U) (hr : r ∈ U) (hprivq : ∀ G ∈ S, G ⊆ Y → q ∈ G → p ∈ G) (hprivr : ∀ G ∈ S, G ⊆ Y → r ∈ G → p ∈ G) (hlabelq : ∀ G ∈ S, G ⊆ Y ∪ R → q ∈ G → p ∉ G → a ∈ G ∧ b ∉ G) (hlabelr : ∀ G ∈ S, G ⊆ Y ∪ R → r ∈ G → p ∉ G → b ∈ G ∧ a ∉ G) (hsep : ∀ X ∈ S, ∀ Z ∈ S, a ∈ X → b ∉ X → b ∈ Z → a ∉ Z → ¬ Relation.ReflTransGen (fun V W : Finset α => V ∈ S ∧ W ∈ S ∧ ((V ∩ W) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ W ∨ b ∉ W)) X Z) (hcomp : ∃ Z ∈ H, Z \ M = U ∧ Z ⊆ Y ∪ R ∧ p ∉ Z) (hz : z ∈ Y) : ∃ G ∈ S \ S₀, ∃ K ∈ S \ S₀, q ∈ G ∧ r ∈ K ∧ p ∉ G ∧ p ∉ K ∧ (G \ Y).Nonempty ∧ (K \ Y).Nonempty ∧ G \ Y ⊆ R ∧ K \ Y ⊆ R ∧ (G \ Y) ∩ (K \ Y) = ∅ ∧ ∀ P ∈ S₀, P ⊆ M → ¬ ((P ∩ (G \ Y)).Nonempty ∧ (P ∩ (K \ Y)).Nonempty) := by
    obtain ⟨Z, hZ, hZU, hZW, hpZ⟩ := hcomp
    obtain ⟨D, hDS, hDZ⟩ := (hgen Z).mp hZ
    have hex : ∀ t ∈ U, (∀ G ∈ S, G ⊆ Y → t ∈ G → p ∈ G) → ∃ G ∈ S \ S₀, t ∈ G ∧ p ∉ G ∧ G ⊆ Y ∪ R ∧ (G \ Y).Nonempty ∧ G \ Y ⊆ R := by
      intro t ht hpriv
      have htZ : t ∈ Z \ M := by
        rw [hZU]
        exact ht
      have htD : t ∈ D.biUnion id := by
        rw [hDZ]
        exact (Finset.mem_sdiff.mp htZ).1
      obtain ⟨G, hGD, htG⟩ := Finset.mem_biUnion.mp htD
      have hGS : G ∈ S := hDS hGD
      have hGZ : G ⊆ Z := by
        intro x hx
        rw [← hDZ]
        exact Finset.mem_biUnion.mpr ⟨G, hGD, hx⟩
      have hpG : p ∉ G := fun h => hpZ (hGZ h)
      have hGW : G ⊆ Y ∪ R := fun x hx => hZW (hGZ hx)
      have hnon : (G \ Y).Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro hempty
        exact hpG (hpriv G hGS (Finset.sdiff_eq_empty_iff_subset.mp hempty) htG)
      have hres : G \ Y ⊆ R := by
        intro x hx
        obtain ⟨hxG, hxY⟩ := Finset.mem_sdiff.mp hx
        rcases Finset.mem_union.mp (hGW hxG) with h | h
        · exact (hxY h).elim
        · exact h
      have hnot : G ∉ S₀ := by
        intro hG₀
        rcases hcut G hG₀ with hGM | hGM
        · exact (Finset.mem_sdiff.mp htZ).2 (hGM htG)
        · obtain ⟨x, hx⟩ := hnon
          have hxGM : x ∈ G ∩ M := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hR (hres hx)⟩
          rw [hGM] at hxGM
          exact Finset.notMem_empty x hxGM
      exact ⟨G, Finset.mem_sdiff.mpr ⟨hGS, hnot⟩, htG, hpG, hGW, hnon, hres⟩
    obtain ⟨G, hG, hqG, hpG, hGW, hGn, hGR⟩ := hex q hq hprivq
    obtain ⟨K, hK, hrK, hpK, hKW, hKn, hKR⟩ := hex r hr hprivr
    have hGS : G ∈ S := (Finset.mem_sdiff.mp hG).1
    have hKS : K ∈ S := (Finset.mem_sdiff.mp hK).1
    obtain ⟨haG, hbG⟩ := hlabelq G hGS hGW hqG hpG
    obtain ⟨hbK, haK⟩ := hlabelr K hKS hKW hrK hpK
    have hno := hsep G hGS K hKS haG hbG hbK haK
    have hsingle : ∀ x ∈ M, x ∈ T → x = z := by
      intro x hxM hxT
      have hx : x ∈ M ∩ T := Finset.mem_inter.mpr ⟨hxM, hxT⟩
      rw [hMT] at hx
      exact Finset.mem_singleton.mp hx
    have hoff : ∀ x ∈ R, x ∉ Y → x ∉ T := by
      intro x hxR hxY hxT
      have hxz := hsingle x (hR hxR) hxT
      exact hxY (hxz.symm ▸ hz)
    refine ⟨G, hG, K, hK, hqG, hrK, hpG, hpK, hGn, hKn, hGR, hKR, ?_, ?_⟩
    · by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨hxG, hxK⟩ := Finset.mem_inter.mp hx
      have hxT := hoff x (hGR hxG) (Finset.mem_sdiff.mp hxG).2
      have hxGK : x ∈ G ∩ K := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxG).1, (Finset.mem_sdiff.mp hxK).1⟩
      apply hno
      apply Relation.ReflTransGen.single
      exact ⟨hGS, hKS, ⟨x, Finset.mem_sdiff.mpr ⟨hxGK, hxT⟩⟩, Or.inr hbG, Or.inl haK⟩
    · intro P hP hPM hboth
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hboth
      obtain ⟨hxP, hxG⟩ := Finset.mem_inter.mp hx
      obtain ⟨hyP, hyK⟩ := Finset.mem_inter.mp hy
      have hxT := hoff x (hGR hxG) (Finset.mem_sdiff.mp hxG).2
      have hyT := hoff y (hKR hyK) (Finset.mem_sdiff.mp hyK).2
      have haP : a ∉ P := by
        intro h
        exact (Finset.mem_erase.mp ha).1 (hsingle a (hPM h) (Finset.mem_erase.mp ha).2)
      have hGP : ((G ∩ P) \ T).Nonempty := by
        exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hxG).1, hxP⟩, hxT⟩⟩
      have hPK : ((P ∩ K) \ T).Nonempty := by
        exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hyP, (Finset.mem_sdiff.mp hyK).1⟩, hyT⟩⟩
      have hpath : Relation.ReflTransGen (fun V W : Finset α => V ∈ S ∧ W ∈ S ∧ ((V ∩ W) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ W ∨ b ∉ W)) G P := by
        apply Relation.ReflTransGen.single
        exact ⟨hGS, hsub hP, hGP, Or.inr hbG, Or.inl haP⟩
      apply hno
      exact Relation.ReflTransGen.tail hpath ⟨hsub hP, hKS, hPK, Or.inl haP, Or.inl haK⟩

theorem separated_ceiling_points_supply_excluded_interval_rows (H S L : Finset (Finset α)) (M U W V D B F N : Finset α) (C : α → Finset (Finset α)) (p : α) (hc : UC H) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hW : W ∈ H) (hV : V ∈ H) (hU : W \ M = U) (hVU : V \ M = U) (hVW : V ⊆ W) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ K ∈ S, q ∈ K → K \ M ⊆ U → K ∩ M ⊆ P → P ⊆ K ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ r ∈ D, ∀ P ∈ C r, ∃ Q ∈ C q, Q ⊆ P) (hB : B ⊆ V ∩ M) (hF : F ⊆ W ∩ M) (hp : p ∈ B) (hinacc : ∀ A ∈ L, A ⊆ W → A ∩ B = ∅) (hforce : ∀ x ∈ F, ∃ r ∈ D, ∀ P ∈ C r, P ⊆ W ∩ M → x ∈ P) (havoid : ∀ r ∈ D, ∃ P ∈ C r, P ⊆ B ∪ F ∧ p ∉ P) (hN : N ⊆ W \ V) (hsep : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → ∃ G ∈ S, G ⊆ W ∧ ((x ∈ G ∧ y ∉ G) ∨ (y ∈ G ∧ x ∉ G))) : N.card + 1 ≤ (H.filter (fun X => V ⊆ X ∧ X ⊆ W ∧ X \ M = U ∧ ∀ Y ∈ H, Y \ M = U → (∀ Z ∈ H, Z \ M = U → Z ⊆ Y → Y ⊆ Z) → ∀ A ∈ L, Y ∪ A ≠ X)).card := by
    let R : α → Finset (Finset α) := fun x => S.filter (fun G => G ⊆ W ∧ x ∉ G)
    let f : α → Finset α := fun x => V ∪ (R x).biUnion id
    have hmiss : ∀ x ∈ N, x ∉ f x := by
      intro x hx hm
      rcases Finset.mem_union.mp hm with hxV | hxR
      · exact (Finset.mem_sdiff.mp (hN hx)).2 hxV
      · obtain ⟨G, hG, hxG⟩ := Finset.mem_biUnion.mp hxR
        exact (Finset.mem_filter.mp hG).2.2 hxG
    have hcover : ∀ x, ∀ G ∈ S, G ⊆ W → x ∉ G → G ⊆ f x := by
      intro x G hG hGW hxG y hy
      have hGR : G ∈ R x := Finset.mem_filter.mpr ⟨hG, hGW, hxG⟩
      apply Finset.mem_union.mpr
      right
      exact Finset.mem_biUnion.mpr ⟨G, hGR, hy⟩
    have hinj : Set.InjOn f (↑N : Set α) := by
      intro x hx y hy heq
      by_contra hne
      obtain ⟨G, hG, hGW, hxy⟩ := hsep x hx y hy hne
      rcases hxy with ⟨hxG, hyG⟩ | ⟨hyG, hxG⟩
      · have hm : x ∈ f y := hcover y G hG hGW hyG hxG
        rw [← heq] at hm
        exact hmiss x hx hm
      · have hm : y ∈ f x := hcover x G hG hGW hxG hyG
        rw [heq] at hm
        exact hmiss y hy hm
    have hnot : W ∉ N.image f := by
      intro hm
      obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hm
      apply hmiss x hx
      rw [heq]
      exact (Finset.mem_sdiff.mp (hN hx)).1
    have hBW : B ⊆ W ∩ M := by
      intro x hx
      obtain ⟨hxV, hxM⟩ := Finset.mem_inter.mp (hB hx)
      exact Finset.mem_inter.mpr ⟨hVW hxV, hxM⟩
    have hexcl := forced_trace_core_excludes_minimal_extensions_below_ceiling H S L M U W D B F C p hgen hU hC hD hdom hBW hF hp hinacc hforce havoid
    apply Finset.le_card_iff_exists_subset_card.mpr
    refine ⟨insert W (N.image f), ?_, ?_⟩
    · intro X hX
      have hrow : X ∈ H ∧ V ⊆ X ∧ X ⊆ W := by
        rcases Finset.mem_insert.mp hX with heq | hm
        · subst X
          exact ⟨hW, hVW, fun _ h => h⟩
        · obtain ⟨x, hx, heq⟩ := Finset.mem_image.mp hm
          rw [← heq]
          have hRS : R x ⊆ S := Finset.filter_subset _ _
          have hRH : (R x).biUnion id ∈ H := (hgen _).mpr ⟨R x, hRS, rfl⟩
          refine ⟨hc V hV _ hRH, ?_, ?_⟩
          · intro t ht
            exact Finset.mem_union.mpr (Or.inl ht)
          · intro t ht
            rcases Finset.mem_union.mp ht with htV | htR
            · exact hVW htV
            · obtain ⟨G, hG, htG⟩ := Finset.mem_biUnion.mp htR
              exact (Finset.mem_filter.mp hG).2.1 htG
      obtain ⟨hXH, hVX, hXW⟩ := hrow
      refine Finset.mem_filter.mpr ⟨hXH, hVX, hXW, ?_, ?_⟩
      · apply Finset.ext
        intro t
        constructor
        · intro ht
          obtain ⟨htX, htM⟩ := Finset.mem_sdiff.mp ht
          rw [← hU]
          exact Finset.mem_sdiff.mpr ⟨hXW htX, htM⟩
        · intro ht
          rw [← hVU] at ht
          obtain ⟨htV, htM⟩ := Finset.mem_sdiff.mp ht
          exact Finset.mem_sdiff.mpr ⟨hVX htV, htM⟩
      · intro Y hY hYU hmin A hA heq
        apply hexcl Y hY hYU hmin A hA
        · rw [heq]
          intro t ht
          exact hVX (Finset.mem_inter.mp (hB ht)).1
        · rw [heq]
          exact hXW
    · rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj]

theorem collapsed_ceiling_profiles_force_incomparable_avoiding_rows (H : Finset (Finset α)) (V W N : Finset α) (hc : UC H) (hV : V ∈ H) (hW : W ∈ H) (hVW : V ⊆ W) (hN : N ⊆ W \ V) (hsep : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → ∃ X ∈ H, (x ∈ X ∧ y ∉ X) ∨ (y ∈ X ∧ x ∉ X)) : N.card ≤ (N.image (fun x => H.filter (fun X => X ⊆ W ∧ x ∈ X))).card + (H.filter (fun X => V ⊆ X ∧ ¬ X ⊆ W ∧ ¬ W ⊆ X ∧ ∃ x ∈ N, x ∉ X ∧ ∀ Z ∈ H, x ∉ Z → Z ⊆ X)).card := by
    let g : α → Finset α := fun x => V ∪ (H.filter (fun Z => x ∉ Z)).biUnion id
    let f : α → Finset (Finset α) := fun x => H.filter (fun X => X ⊆ W ∧ x ∈ X)
    have hbig : ∀ R : Finset (Finset α), R ⊆ H → V ∪ R.biUnion id ∈ H := by
      intro R
      refine Finset.induction_on R ?_ ?_
      · intro hR
        simpa using hV
      · intro A R ha ih hR
        have hA : A ∈ H := hR (Finset.mem_insert.mpr (Or.inl rfl))
        have hsub : R ⊆ H := by
          intro Z hZ
          exact hR (Finset.mem_insert.mpr (Or.inr hZ))
        have heq : V ∪ (insert A R).biUnion id = (V ∪ R.biUnion id) ∪ A := by
          apply Finset.ext
          intro t
          constructor
          · intro ht
            rcases Finset.mem_union.mp ht with htV | htR
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl htV)))
            · obtain ⟨Z, hZ, htZ⟩ := Finset.mem_biUnion.mp htR
              rcases Finset.mem_insert.mp hZ with he | hZR
              · subst Z
                exact Finset.mem_union.mpr (Or.inr htZ)
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨Z, hZR, htZ⟩))))
          · intro ht
            rcases Finset.mem_union.mp ht with htR | htA
            · rcases Finset.mem_union.mp htR with htV | hm
              · exact Finset.mem_union.mpr (Or.inl htV)
              · obtain ⟨Z, hZ, htZ⟩ := Finset.mem_biUnion.mp hm
                exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨Z, Finset.mem_insert.mpr (Or.inr hZ), htZ⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨A, Finset.mem_insert.mpr (Or.inl rfl), htA⟩))
        rw [heq]
        exact hc _ (ih hsub) A hA
    have hgH : ∀ x, g x ∈ H := by
      intro x
      exact hbig _ (Finset.filter_subset _ _)
    have hVg : ∀ x, V ⊆ g x := by
      intro x t ht
      exact Finset.mem_union.mpr (Or.inl ht)
    have hmiss : ∀ x ∈ N, x ∉ g x := by
      intro x hx hm
      rcases Finset.mem_union.mp hm with hxV | hxR
      · exact (Finset.mem_sdiff.mp (hN hx)).2 hxV
      · obtain ⟨Z, hZ, hxZ⟩ := Finset.mem_biUnion.mp hxR
        exact (Finset.mem_filter.mp hZ).2 hxZ
    have hgreat : ∀ x, ∀ Z ∈ H, x ∉ Z → Z ⊆ g x := by
      intro x Z hZ hxZ t ht
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨Z, Finset.mem_filter.mpr ⟨hZ, hxZ⟩, ht⟩))
    have hinj : Set.InjOn g (↑N : Set α) := by
      intro x hx y hy heq
      by_contra hne
      obtain ⟨X, hX, hxy⟩ := hsep x hx y hy hne
      rcases hxy with ⟨hxX, hyX⟩ | ⟨hyX, hxX⟩
      · have hm : x ∈ g y := hgreat y X hX hyX hxX
        rw [← heq] at hm
        exact hmiss x hx hm
      · have hm : y ∈ g x := hgreat x X hX hxX hyX
        rw [heq] at hm
        exact hmiss y hy hm
    have hlocal : (N.filter (fun x => g x ⊆ W)).card ≤ (N.image f).card := by
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        exact Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, rfl⟩
      · intro x hx y hy heq
        obtain ⟨hxN, hxW⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyN, hyW⟩ := Finset.mem_filter.mp hy
        by_contra hne
        obtain ⟨X, hX, hxy⟩ := hsep x hxN y hyN hne
        rcases hxy with ⟨hxX, hyX⟩ | ⟨hyX, hxX⟩
        · have hXW : X ⊆ W := by
            intro t ht
            exact hyW (hgreat y X hX hyX ht)
          have hm : X ∈ f x := Finset.mem_filter.mpr ⟨hX, hXW, hxX⟩
          rw [heq] at hm
          exact hyX (Finset.mem_filter.mp hm).2.2
        · have hXW : X ⊆ W := by
            intro t ht
            exact hxW (hgreat x X hX hxX ht)
          have hm : X ∈ f y := Finset.mem_filter.mpr ⟨hX, hXW, hyX⟩
          rw [← heq] at hm
          exact hxX (Finset.mem_filter.mp hm).2.2
    have hesc : (N.filter (fun x => ¬ g x ⊆ W)).card ≤ (H.filter (fun X => V ⊆ X ∧ ¬ X ⊆ W ∧ ¬ W ⊆ X ∧ ∃ x ∈ N, x ∉ X ∧ ∀ Z ∈ H, x ∉ Z → Z ⊆ X)).card := by
      apply Finset.card_le_card_of_injOn g
      · intro x hx
        obtain ⟨hxN, hxW⟩ := Finset.mem_filter.mp hx
        have hn : ¬ W ⊆ g x := by
          intro hw
          exact hmiss x hxN (hw (Finset.mem_sdiff.mp (hN hxN)).1)
        exact Finset.mem_filter.mpr ⟨hgH x, hVg x, hxW, hn, x, hxN, hmiss x hxN, hgreat x⟩
      · intro x hx y hy heq
        exact hinj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 heq
    have hsplit := Finset.card_filter_add_card_filter_not (s := N) (fun x => g x ⊆ W)
    exact le_trans (le_of_eq hsplit.symm) (Nat.add_le_add hlocal hesc)

theorem opposite_exchange_components_split_retained_residuals (S I L : Finset (Finset α)) (T Y : Finset α) (a b p q r : α) (hI : I ⊆ S) (htrace : ∀ P ∈ I, a ∉ P ∧ b ∉ P ∧ (P \ Y) ∩ T = ∅) (hL : ∀ R, R ∈ L ↔ ∃ D ⊆ I, D.biUnion id \ Y = R) (hprivq : ∀ G ∈ S, G ⊆ Y → q ∈ G → p ∈ G) (hprivr : ∀ G ∈ S, G ⊆ Y → r ∈ G → p ∈ G) (hlabelq : ∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → q ∈ G → p ∉ G → a ∈ G ∧ b ∉ G) (hlabelr : ∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → r ∈ G → p ∉ G → b ∈ G ∧ a ∉ G) (hsep : ∀ X ∈ S, ∀ Z ∈ S, a ∈ X → b ∉ X → b ∈ Z → a ∉ Z → ¬ Relation.ReflTransGen (fun V W : Finset α => V ∈ S ∧ W ∈ S ∧ ((V ∩ W) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ W ∨ b ∉ W)) X Z) : ∃ B : Finset α, (∀ P ∈ I, P \ Y ⊆ B ∨ (P \ Y) ∩ B = ∅) ∧ ∀ R ∈ L, R ∩ B ∈ L ∧ R \ B ∈ L ∧ (∀ G ∈ S, G ⊆ Y ∪ (R ∩ B) → r ∈ G → p ∈ G) ∧ (∀ G ∈ S, G ⊆ Y ∪ (R \ B) → q ∈ G → p ∈ G) := by
    classical
    let edge : Finset α → Finset α → Prop := fun V W =>
      V ∈ S ∧ W ∈ S ∧ ((V ∩ W) \ T).Nonempty ∧
        (a ∉ V ∨ b ∉ V) ∧ (a ∉ W ∨ b ∉ W)
    let reach : Finset α → Prop := fun P =>
      ∃ X ∈ S, a ∈ X ∧ b ∉ X ∧ Relation.ReflTransGen edge X P
    let B := (I.filter reach).biUnion (fun P => P \ Y)
    have hB : ∀ x : α, x ∈ B ↔ ∃ P ∈ I, reach P ∧ x ∈ P \ Y := by
      intro x
      constructor
      · intro hx
        obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨hPI, hreach⟩ := Finset.mem_filter.mp hP
        exact ⟨P, hPI, hreach, hxP⟩
      · rintro ⟨P, hPI, hreach, hxP⟩
        exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_filter.mpr ⟨hPI, hreach⟩, hxP⟩
    have hedge : ∀ P ∈ I, ∀ x ∈ P \ Y, ∀ G ∈ S, x ∈ G →
        (a ∉ G ∨ b ∉ G) → edge G P ∧ edge P G := by
      intro P hPI x hxP G hGS hxG hgood
      obtain ⟨haP, hbP, hPT⟩ := htrace P hPI
      have hxT : x ∉ T := by
        intro hxt
        have hmem : x ∈ (P \ Y) ∩ T := Finset.mem_inter.mpr ⟨hxP, hxt⟩
        rw [hPT] at hmem
        exact Finset.notMem_empty x hmem
      have hx : x ∈ P := (Finset.mem_sdiff.mp hxP).1
      constructor
      · exact ⟨hGS, hI hPI, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxG, hx⟩, hxT⟩⟩, hgood, Or.inl haP⟩
      · exact ⟨hI hPI, hGS, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx, hxG⟩, hxT⟩⟩, Or.inl haP, hgood⟩
    have hside : ∀ P ∈ I, ∀ x ∈ P \ Y, x ∈ B ↔ reach P := by
      intro P hPI x hxP
      constructor
      · intro hxB
        obtain ⟨Q, hQI, hreach, hxQ⟩ := (hB x).mp hxB
        obtain ⟨X, hXS, haX, hbX, hpath⟩ := hreach
        have hQP := (hedge P hPI x hxP Q (hI hQI) (Finset.mem_sdiff.mp hxQ).1 (Or.inl (htrace Q hQI).1)).1
        exact ⟨X, hXS, haX, hbX, Relation.ReflTransGen.tail hpath hQP⟩
      · intro hreach
        exact (hB x).mpr ⟨P, hPI, hreach, hxP⟩
    have hsel : ∀ (A : Finset (Finset α)) (x : α),
        x ∈ A.biUnion id \ Y ↔ ∃ P ∈ A, x ∈ P \ Y := by
      intro A x
      constructor
      · intro hx
        obtain ⟨hxA, hxY⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨P, hPA, hxP⟩ := Finset.mem_biUnion.mp hxA
        exact ⟨P, hPA, Finset.mem_sdiff.mpr ⟨hxP, hxY⟩⟩
      · rintro ⟨P, hPA, hxP⟩
        obtain ⟨hx, hxY⟩ := Finset.mem_sdiff.mp hxP
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hPA, hx⟩, hxY⟩
    refine ⟨B, ?_, ?_⟩
    · intro P hPI
      by_cases hreach : reach P
      · left
        intro x hxP
        exact (hside P hPI x hxP).mpr hreach
      · right
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨hxP, hxB⟩ := Finset.mem_inter.mp hx
        exact hreach ((hside P hPI x hxP).mp hxB)
    · intro R hRL
      obtain ⟨D, hDI, hDR⟩ := (hL R).mp hRL
      have hRmem : ∀ x : α, x ∈ R ↔ ∃ P ∈ D, x ∈ P \ Y := by
        intro x
        rw [← hDR]
        exact hsel D x
      have hleft : R ∩ B ∈ L := by
        apply (hL (R ∩ B)).mpr
        refine ⟨D.filter reach, ?_, ?_⟩
        · intro P hP
          exact hDI (Finset.mem_filter.mp hP).1
        · apply Finset.ext
          intro x
          rw [hsel, Finset.mem_inter, hRmem]
          constructor
          · rintro ⟨P, hP, hxP⟩
            obtain ⟨hPD, hreach⟩ := Finset.mem_filter.mp hP
            exact ⟨⟨P, hPD, hxP⟩, (hside P (hDI hPD) x hxP).mpr hreach⟩
          · rintro ⟨⟨P, hPD, hxP⟩, hxB⟩
            have hreach := (hside P (hDI hPD) x hxP).mp hxB
            exact ⟨P, Finset.mem_filter.mpr ⟨hPD, hreach⟩, hxP⟩
      have hright : R \ B ∈ L := by
        apply (hL (R \ B)).mpr
        refine ⟨D.filter (fun P => ¬ reach P), ?_, ?_⟩
        · intro P hP
          exact hDI (Finset.mem_filter.mp hP).1
        · apply Finset.ext
          intro x
          rw [hsel, Finset.mem_sdiff (s := R) (t := B), hRmem]
          constructor
          · rintro ⟨P, hP, hxP⟩
            obtain ⟨hPD, hnot⟩ := Finset.mem_filter.mp hP
            refine ⟨⟨P, hPD, hxP⟩, ?_⟩
            intro hxB
            exact hnot ((hside P (hDI hPD) x hxP).mp hxB)
          · rintro ⟨⟨P, hPD, hxP⟩, hxB⟩
            have hnot : ¬ reach P := by
              intro hreach
              exact hxB ((hside P (hDI hPD) x hxP).mpr hreach)
            exact ⟨P, Finset.mem_filter.mpr ⟨hPD, hnot⟩, hxP⟩
      refine ⟨hleft, hright, ?_, ?_⟩
      · intro G hGS hsub hrG
        by_contra hpG
        obtain ⟨hbG, haG⟩ := hlabelr (R ∩ B) hleft G hGS hsub hrG hpG
        refine hpG (hprivr G hGS ?_ hrG)
        intro x hxG
        rcases Finset.mem_union.mp (hsub hxG) with hxY | hxRB
        · exact hxY
        · obtain ⟨P, hPI, hreach, hxP⟩ := (hB x).mp (Finset.mem_inter.mp hxRB).2
          obtain ⟨X, hXS, haX, hbX, hpath⟩ := hreach
          have hPG := (hedge P hPI x hxP G hGS hxG (Or.inl haG)).2
          exact (hsep X hXS G hGS haX hbX hbG haG (Relation.ReflTransGen.tail hpath hPG)).elim
      · intro G hGS hsub hqG
        by_contra hpG
        obtain ⟨haG, hbG⟩ := hlabelq (R \ B) hright G hGS hsub hqG hpG
        refine hpG (hprivq G hGS ?_ hqG)
        intro x hxG
        rcases Finset.mem_union.mp (hsub hxG) with hxY | hxRB
        · exact hxY
        · obtain ⟨hxR, hxB⟩ := Finset.mem_sdiff.mp hxRB
          obtain ⟨P, hPD, hxP⟩ := (hRmem x).mp hxR
          have hPI := hDI hPD
          have hGP := (hedge P hPI x hxP G hGS hxG (Or.inr hbG)).1
          have hreach : reach P := by
            exact ⟨G, hGS, haG, hbG, Relation.ReflTransGen.tail Relation.ReflTransGen.refl hGP⟩
          exact (hxB ((hside P hPI x hxP).mpr hreach)).elim

theorem escaping_minimal_extension_forces_new_core_avoiding_traces (H S L : Finset (Finset α)) (M U W X D B F : Finset α) (C : α → Finset (Finset α)) (p : α) (hgen : ∀ Z, Z ∈ H ↔ ∃ R ⊆ S, R.biUnion id = Z) (hU : W \ M = U) (hXU : X \ M = U) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ K ∈ S, q ∈ K → K \ M ⊆ U → K ∩ M ⊆ P → P ⊆ K ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ r ∈ D, ∀ P ∈ C r, ∃ Q ∈ C q, Q ⊆ P) (hB : B ⊆ X ∩ M) (hBW : B ⊆ W ∩ M) (hF : F ⊆ W ∩ M) (hp : p ∈ B) (hinacc : ∀ A ∈ L, A ⊆ X → A ∩ B = ∅) (hforce : ∀ x ∈ F, ∃ r ∈ D, ∀ P ∈ C r, P ⊆ W ∩ M → x ∈ P) (havoid : ∀ r ∈ D, ∃ P ∈ C r, P ⊆ B ∪ F ∧ p ∉ P) (Y A : Finset α) (hY : Y ∈ H) (hYU : Y \ M = U) (hmin : ∀ Z ∈ H, Z \ M = U → Z ⊆ Y → Y ⊆ Z) (hA : A ∈ L) (hrep : Y ∪ A = X) : ∃ r ∈ D, (∀ P ∈ C r, P ⊆ Y ∩ M → p ∈ P) ∧ ∀ P ∈ C r, P ⊆ B ∪ F → p ∉ P → ∃ f ∈ P ∩ (F \ Y), ∀ s ∈ D, (∀ Q ∈ C s, Q ⊆ W ∩ M → f ∈ Q) → ∃ Q ∈ C s, Q ⊆ Y ∩ M ∧ f ∉ Q ∧ (Q ∩ (X \ W)).Nonempty := by
    have hYX : Y ⊆ X := by
      intro x hx
      rw [← hrep]
      exact Finset.mem_union.mpr (Or.inl hx)
    have hAX : A ⊆ X := by
      intro x hx
      rw [← hrep]
      exact Finset.mem_union.mpr (Or.inr hx)
    have hBY : B ⊆ Y ∩ M := by
      intro x hx
      obtain ⟨hxX, hxM⟩ := Finset.mem_inter.mp (hB hx)
      rw [← hrep] at hxX
      rcases Finset.mem_union.mp hxX with hxY | hxA
      · exact Finset.mem_inter.mpr ⟨hxY, hxM⟩
      · have hem : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hx⟩
        rw [hinacc A hA hAX] at hem
        exact False.elim (Finset.notMem_empty x hem)
    obtain ⟨r, hr, _, hpriv, _⟩ := retained_demand_forces_uniform_minimal_lift_exchange H S M U Y D C p hgen hY hYU hmin hC hD hdom (hBY hp)
    obtain ⟨g, hg, _⟩ := minimal_lift_minimal_cover_trace_encoding H S M U Y C hgen hY hYU hmin hC
    refine ⟨r, hr, hpriv, ?_⟩
    intro P hP hPBF hpP
    have hnPY : ¬ P ⊆ Y ∩ M := by
      intro hsub
      exact hpP (hpriv P hP hsub)
    obtain ⟨f, hfP, hfYM⟩ := Finset.not_subset.mp hnPY
    have hfF : f ∈ F := by
      rcases Finset.mem_union.mp (hPBF hfP) with hfB | hfF
      · exact False.elim (hfYM (hBY hfB))
      · exact hfF
    have hfY : f ∉ Y := by
      intro hf
      exact hfYM (Finset.mem_inter.mpr ⟨hf, (Finset.mem_inter.mp (hF hfF)).2⟩)
    refine ⟨f, Finset.mem_inter.mpr ⟨hfP, Finset.mem_sdiff.mpr ⟨hfF, hfY⟩⟩, ?_⟩
    intro s hs hforced
    obtain ⟨hgs, hgsY⟩ := hg s (hD hs)
    have hfg : f ∉ g s := by
      intro hf
      exact hfY (Finset.mem_inter.mp (hgsY hf)).1
    have hnW : ¬ g s ⊆ W ∩ M := by
      intro hsub
      exact hfg (hforced (g s) hgs hsub)
    obtain ⟨x, hxg, hxWM⟩ := Finset.not_subset.mp hnW
    obtain ⟨hxY, hxM⟩ := Finset.mem_inter.mp (hgsY hxg)
    have hxW : x ∉ W := by
      intro hx
      exact hxWM (Finset.mem_inter.mpr ⟨hx, hxM⟩)
    refine ⟨g s, hgs, hgsY, hfg, ?_⟩
    exact ⟨x, Finset.mem_inter.mpr ⟨hxg, Finset.mem_sdiff.mpr ⟨hYX hxY, hxW⟩⟩⟩

theorem opposite_projection_lower_bound_for_ranked_residual_ownership (H S K L J : Finset (Finset α)) (Y B : Finset α) (p q r : α) (rank : Finset α → ℕ) (hgen : ∀ X, X ∈ H ↔ ∃ D ⊆ S, D.biUnion id = X) (hK : K ⊆ H) (hearlier : ∀ Z ∈ K, rank Z < rank Y → p ∉ Z ∧ q ∈ Z ∧ r ∈ Z) (hsplit : ∀ R ∈ L, R ∩ B ∈ L ∧ R \ B ∈ L ∧ (∀ G ∈ S, G ⊆ Y ∪ (R ∩ B) → r ∈ G → p ∈ G) ∧ (∀ G ∈ S, G ⊆ Y ∪ (R \ B) → q ∈ G → p ∈ G)) : (L.image (fun R => R ∩ B)).card + (L.image (fun R => R \ B)).card ≤ (L.filter (fun R => ∀ Z ∈ K, rank Z < rank Y → Y ∪ R ∉ J.image (fun Q => Z ∪ Q))).card + 1 := by
    classical
    have hblock : ∀ (Z R : Finset α) (x : α), Z ∈ H → p ∉ Z → x ∈ Z →
        (∀ G ∈ S, G ⊆ Y ∪ R → x ∈ G → p ∈ G) →
        Y ∪ R ∉ J.image (fun Q => Z ∪ Q) := by
      intro Z R x hZH hpZ hxZ hforce hmem
      obtain ⟨Q, _, heq⟩ := Finset.mem_image.mp hmem
      change Z ∪ Q = Y ∪ R at heq
      obtain ⟨D, hDS, hD⟩ := (hgen Z).mp hZH
      have hcover : ∀ G ∈ D, G ⊆ Z := by
        intro G hGD t ht
        rw [← hD]
        exact Finset.mem_biUnion.mpr ⟨G, hGD, ht⟩
      rw [← hD] at hxZ
      obtain ⟨G, hGD, hxG⟩ := Finset.mem_biUnion.mp hxZ
      have hGY : G ⊆ Y ∪ R := by
        intro t ht
        rw [← heq]
        exact Finset.mem_union.mpr (Or.inl (hcover G hGD ht))
      exact hpZ (hcover G hGD (hforce G (hDS hGD) hGY hxG))
    rw [← Finset.card_union_add_card_inter]
    refine Nat.add_le_add ?_ ?_
    · apply Finset.card_le_card
      intro R hR
      rcases Finset.mem_union.mp hR with hleft | hright
      · obtain ⟨A, hAL, hA⟩ := Finset.mem_image.mp hleft
        change A ∩ B = R at hA
        subst R
        obtain ⟨hreal, _, hguard, _⟩ := hsplit A hAL
        refine Finset.mem_filter.mpr ⟨hreal, ?_⟩
        intro Z hZ hlt
        obtain ⟨hpZ, _, hrZ⟩ := hearlier Z hZ hlt
        exact hblock Z (A ∩ B) r (hK hZ) hpZ hrZ hguard
      · obtain ⟨A, hAL, hA⟩ := Finset.mem_image.mp hright
        change A \ B = R at hA
        subst R
        obtain ⟨_, hreal, _, hguard⟩ := hsplit A hAL
        refine Finset.mem_filter.mpr ⟨hreal, ?_⟩
        intro Z hZ hlt
        obtain ⟨hpZ, hqZ, _⟩ := hearlier Z hZ hlt
        exact hblock Z (A \ B) q (hK hZ) hpZ hqZ hguard
    · have hsub : (L.image (fun R => R ∩ B)) ∩ (L.image (fun R => R \ B)) ⊆
          ({∅} : Finset (Finset α)) := by
        intro R hR
        obtain ⟨hleft, hright⟩ := Finset.mem_inter.mp hR
        obtain ⟨A, _, hA⟩ := Finset.mem_image.mp hleft
        obtain ⟨C, _, hC⟩ := Finset.mem_image.mp hright
        change A ∩ B = R at hA
        change C \ B = R at hC
        apply Finset.mem_singleton.mpr
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hxA : x ∈ A ∩ B := by
          rw [hA]
          exact hx
        have hxC : x ∈ C \ B := by
          rw [hC]
          exact hx
        exact (Finset.mem_sdiff.mp hxC).2 (Finset.mem_inter.mp hxA).2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_singleton] at hcard
      exact hcard

theorem connected_escape_opposite_core_demands_exclude_minimal_extensions (H S L : Finset (Finset α)) (T M U W X D B F : Finset α) (C : α → Finset (Finset α)) (p a b : α) (hgen : ∀ Z, Z ∈ H ↔ ∃ R ⊆ S, R.biUnion id = Z) (hU : W \ M = U) (hXU : X \ M = U) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ K ∈ S, q ∈ K → K \ M ⊆ U → K ∩ M ⊆ P → P ⊆ K ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ r ∈ D, ∀ P ∈ C r, ∃ Q ∈ C q, Q ⊆ P) (hB : B ⊆ X ∩ M) (hBW : B ⊆ W ∩ M) (hF : F ⊆ W ∩ M) (hp : p ∈ B) (hinacc : ∀ A ∈ L, A ⊆ X → A ∩ B = ∅) (hforce : ∀ f ∈ F, ∃ s ∈ D, ∀ Q ∈ C s, Q ⊆ W ∩ M → f ∈ Q) (havoid : ∀ r ∈ D, ∃ P ∈ C r, P ⊆ B ∪ F ∧ p ∉ P) (hopp : ∀ f ∈ F \ B, ∃ s ∈ D, ∃ t ∈ D, (∀ Q ∈ C s, Q ⊆ W ∩ M → f ∈ Q) ∧ (∀ Q ∈ C t, Q ⊆ W ∩ M → f ∈ Q) ∧ (∀ G ∈ S, G ⊆ X → s ∈ G → f ∉ G → a ∈ G ∧ b ∉ G) ∧ (∀ G ∈ S, G ⊆ X → t ∈ G → f ∉ G → b ∈ G ∧ a ∉ G)) (hoff : (X \ W) ∩ T = ∅) (hconn : ∀ x ∈ X \ W, ∀ y ∈ X \ W, ∃ I ∈ S, ∃ J ∈ S, x ∈ I ∧ y ∈ J ∧ (a ∉ I ∨ b ∉ I) ∧ (a ∉ J ∨ b ∉ J) ∧ Relation.ReflTransGen (fun V Z : Finset α => V ∈ S ∧ Z ∈ S ∧ ((V ∩ Z) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ Z ∨ b ∉ Z)) I J) (hsep : ∀ G ∈ S, ∀ K ∈ S, a ∈ G → b ∉ G → b ∈ K → a ∉ K → ¬ Relation.ReflTransGen (fun V Z : Finset α => V ∈ S ∧ Z ∈ S ∧ ((V ∩ Z) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ Z ∨ b ∉ Z)) G K) : ∀ Y ∈ H, Y \ M = U → (∀ Z ∈ H, Z \ M = U → Z ⊆ Y → Y ⊆ Z) → ∀ A ∈ L, Y ∪ A ≠ X := by
    intro Y hY hYU hmin A hA hrep
    have hYX : Y ⊆ X := by
      intro x hx
      rw [← hrep]
      exact Finset.mem_union.mpr (Or.inl hx)
    have hAX : A ⊆ X := by
      intro x hx
      rw [← hrep]
      exact Finset.mem_union.mpr (Or.inr hx)
    have hBY : B ⊆ Y := by
      intro x hx
      have hxX := (Finset.mem_inter.mp (hB hx)).1
      rw [← hrep] at hxX
      rcases Finset.mem_union.mp hxX with hxY | hxA
      · exact hxY
      · have hem : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hx⟩
        rw [hinacc A hA hAX] at hem
        exact False.elim (Finset.notMem_empty x hem)
    obtain ⟨r, hr, _, hescape⟩ := escaping_minimal_extension_forces_new_core_avoiding_traces H S L M U W X D B F C p hgen hU hXU hC hD hdom hB hBW hF hp hinacc hforce havoid Y A hY hYU hmin hA hrep
    obtain ⟨P, hP, hPBF, hpP⟩ := havoid r hr
    obtain ⟨f, hf, hnew⟩ := hescape P hP hPBF hpP
    obtain ⟨hfF, hfY⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hf).2
    have hfB : f ∉ B := by
      intro h
      exact hfY (hBY h)
    obtain ⟨s, hs, t, ht, hfs, hft, hls, hlt⟩ := hopp f (Finset.mem_sdiff.mpr ⟨hfF, hfB⟩)
    have hreal : ∀ d ∈ D, (∀ Q ∈ C d, Q ⊆ W ∩ M → f ∈ Q) → ∃ G ∈ S, G ⊆ X ∧ d ∈ G ∧ f ∉ G ∧ (G ∩ (X \ W)).Nonempty := by
      intro d hd hfd
      obtain ⟨Q, hQ, hQY, hfQ, x, hx⟩ := hnew d hd hfd
      obtain ⟨G, hG, hdG, hGU, hGM⟩ := ((hC d (hD hd) Q).mp hQ).1
      have hGX : G ⊆ X := by
        intro z hz
        by_cases hzM : z ∈ M
        · have hzQ : z ∈ Q := by
            rw [← hGM]
            exact Finset.mem_inter.mpr ⟨hz, hzM⟩
          exact hYX (Finset.mem_inter.mp (hQY hzQ)).1
        · have hzU := hGU (Finset.mem_sdiff.mpr ⟨hz, hzM⟩)
          rw [← hXU] at hzU
          exact (Finset.mem_sdiff.mp hzU).1
      have hfG : f ∉ G := by
        intro h
        apply hfQ
        rw [← hGM]
        exact Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp (hF hfF)).2⟩
      obtain ⟨hxQ, hxesc⟩ := Finset.mem_inter.mp hx
      rw [← hGM] at hxQ
      exact ⟨G, hG, hGX, hdG, hfG, x, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxQ).1, hxesc⟩⟩
    obtain ⟨G, hG, hGX, hsG, hfG, x, hx⟩ := hreal s hs hfs
    obtain ⟨K, hK, hKX, htK, hfK, y, hy⟩ := hreal t ht hft
    obtain ⟨haG, hbG⟩ := hls G hG hGX hsG hfG
    obtain ⟨hbK, haK⟩ := hlt K hK hKX htK hfK
    obtain ⟨hxG, hxesc⟩ := Finset.mem_inter.mp hx
    obtain ⟨hyK, hyesc⟩ := Finset.mem_inter.mp hy
    have hout : ∀ z ∈ X \ W, z ∉ T := by
      intro z hz hzT
      have hem : z ∈ (X \ W) ∩ T := Finset.mem_inter.mpr ⟨hz, hzT⟩
      rw [hoff] at hem
      exact Finset.notMem_empty z hem
    obtain ⟨I, hI, J, hJ, hxI, hyJ, hIl, hJl, hpath⟩ := hconn x hxesc y hyesc
    have hGI : ((G ∩ I) \ T).Nonempty := by
      exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxG, hxI⟩, hout x hxesc⟩⟩
    have hJK : ((J ∩ K) \ T).Nonempty := by
      exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hyJ, hyK⟩, hout y hyesc⟩⟩
    apply hsep G hG K hK haG hbG hbK haK
    refine Relation.ReflTransGen.tail (Relation.ReflTransGen.head ?_ hpath) ?_
    · exact ⟨hG, hI, hGI, Or.inr hbG, hIl⟩
    · exact ⟨hJ, hK, hJK, hJl, Or.inl haK⟩

theorem ranked_residual_losses_bounded_by_opposite_activation_product (H S K L J : Finset (Finset α)) (Y B : Finset α) (p q r : α) (rank : Finset α → ℕ) (hgen : ∀ X, X ∈ H ↔ ∃ D ⊆ S, D.biUnion id = X) (hK : K ⊆ H) (hearlier : ∀ Z ∈ K, rank Z < rank Y → p ∉ Z ∧ q ∈ Z ∧ r ∈ Z) (hlocalq : ∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → q ∈ G → p ∉ G → G \ Y ⊆ B) (hlocalr : ∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → r ∈ G → p ∉ G → (G \ Y) ∩ B = ∅) : (L.filter (fun R => ∃ Z ∈ K, rank Z < rank Y ∧ Y ∪ R ∈ J.image (fun Q => Z ∪ Q))).card ≤ ((L.image (fun R => R ∩ B)).filter (fun A => ∃ G ∈ S, q ∈ G ∧ p ∉ G ∧ G \ Y ⊆ A)).card * ((L.image (fun R => R \ B)).filter (fun A => ∃ G ∈ S, r ∈ G ∧ p ∉ G ∧ G \ Y ⊆ A)).card := by
    classical
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun R : Finset α => (R ∩ B, R \ B)) ?_ ?_
    · intro R hR
      obtain ⟨hRL, Z, hZ, hlt, hcov⟩ := Finset.mem_filter.mp hR
      obtain ⟨hpZ, hqZ, hrZ⟩ := hearlier Z hZ hlt
      obtain ⟨Q, _, hQ⟩ := Finset.mem_image.mp hcov
      change Z ∪ Q = Y ∪ R at hQ
      obtain ⟨D, hDS, hD⟩ := (hgen Z).mp (hK hZ)
      have hex : ∀ x ∈ Z, ∃ G ∈ S, x ∈ G ∧ p ∉ G ∧ G ⊆ Y ∪ R ∧ G \ Y ⊆ R := by
        intro x hx
        rw [← hD] at hx
        obtain ⟨G, hGD, hxG⟩ := Finset.mem_biUnion.mp hx
        have hGZ : G ⊆ Z := by
          intro t ht
          rw [← hD]
          exact Finset.mem_biUnion.mpr ⟨G, hGD, ht⟩
        have hGYR : G ⊆ Y ∪ R := by
          intro t ht
          rw [← hQ]
          exact Finset.mem_union.mpr (Or.inl (hGZ ht))
        refine ⟨G, hDS hGD, hxG, fun hpG => hpZ (hGZ hpG), hGYR, ?_⟩
        intro t ht
        obtain ⟨htG, htY⟩ := Finset.mem_sdiff.mp ht
        exact (Finset.mem_union.mp (hGYR htG)).resolve_left htY
      apply Finset.mem_product.mpr
      constructor
      · obtain ⟨G, hGS, hqG, hpG, hGYR, hGR⟩ := hex q hqZ
        have hGB := hlocalq R hRL G hGS hGYR hqG hpG
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨R, hRL, rfl⟩, G, hGS, hqG, hpG, ?_⟩
        intro t ht
        exact Finset.mem_inter.mpr ⟨hGR ht, hGB ht⟩
      · obtain ⟨G, hGS, hrG, hpG, hGYR, hGR⟩ := hex r hrZ
        have hGB := hlocalr R hRL G hGS hGYR hrG hpG
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨R, hRL, rfl⟩, G, hGS, hrG, hpG, ?_⟩
        intro t ht
        refine Finset.mem_sdiff.mpr ⟨hGR ht, ?_⟩
        intro htB
        have hem : t ∈ (G \ Y) ∩ B := Finset.mem_inter.mpr ⟨ht, htB⟩
        rw [hGB] at hem
        simp at hem
    · intro R _ R' _ heq
      change (R ∩ B, R \ B) = (R' ∩ B, R' \ B) at heq
      obtain ⟨hi, hd⟩ := Prod.mk.inj heq
      apply Finset.ext
      intro t
      by_cases ht : t ∈ B
      · have h : t ∈ R ∩ B ↔ t ∈ R' ∩ B := by rw [hi]
        simpa [ht] using h
      · have h : t ∈ R \ B ↔ t ∈ R' \ B := by rw [hd]
        simpa [ht] using h

theorem opposite_escape_generators_supply_two_excluded_partial_rows (H S L : Finset (Finset α)) (T M U W X V D B F G K : Finset α) (C : α → Finset (Finset α)) (p a b : α) (hc : UC H) (hgen : ∀ Z, Z ∈ H ↔ ∃ R ⊆ S, R.biUnion id = Z) (hU : W \ M = U) (hXU : X \ M = U) (hV : V ∈ H) (hVU : V \ M = U) (hVX : V ⊆ X) (hVW : V ⊆ W) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ I ∈ S, q ∈ I ∧ I \ M ⊆ U ∧ I ∩ M = P) ∧ ∀ J ∈ S, q ∈ J → J \ M ⊆ U → J ∩ M ⊆ P → P ⊆ J ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ r ∈ D, ∀ P ∈ C r, ∃ Q ∈ C q, Q ⊆ P) (hB : B ⊆ V ∩ M) (hF : F ⊆ W ∩ M) (hp : p ∈ B) (hinacc : ∀ A ∈ L, A ⊆ X → A ∩ B = ∅) (hforce : ∀ f ∈ F, ∃ s ∈ D, ∀ Q ∈ C s, Q ⊆ W ∩ M → f ∈ Q) (havoid : ∀ r ∈ D, ∃ P ∈ C r, P ⊆ B ∪ F ∧ p ∉ P) (hopp : ∀ f ∈ F \ B, ∃ s ∈ D, ∃ t ∈ D, (∀ Q ∈ C s, Q ⊆ W ∩ M → f ∈ Q) ∧ (∀ Q ∈ C t, Q ⊆ W ∩ M → f ∈ Q) ∧ (∀ I ∈ S, I ⊆ X → s ∈ I → f ∉ I → a ∈ I ∧ b ∉ I) ∧ (∀ I ∈ S, I ⊆ X → t ∈ I → f ∉ I → b ∈ I ∧ a ∉ I)) (hoff : (X \ W) ∩ T = ∅) (hsep : ∀ I ∈ S, ∀ J ∈ S, a ∈ I → b ∉ I → b ∈ J → a ∉ J → ¬ Relation.ReflTransGen (fun P Q : Finset α => P ∈ S ∧ Q ∈ S ∧ ((P ∩ Q) \ T).Nonempty ∧ (a ∉ P ∨ b ∉ P) ∧ (a ∉ Q ∨ b ∉ Q)) I J) (hG : G ∈ S) (hK : K ∈ S) (hGX : G ⊆ X) (hKX : K ⊆ X) (hGa : a ∈ G) (hGb : b ∉ G) (hKb : b ∈ K) (hKa : a ∉ K) (hGe : (G \ W).Nonempty) (hKe : (K \ W).Nonempty) : V ∪ G ≠ V ∪ K ∧ ((V ∪ G) \ W) ∩ ((V ∪ K) \ W) = ∅ ∧ ∀ R ∈ ({V ∪ G, V ∪ K} : Finset (Finset α)), R ∈ H ∧ V ⊆ R ∧ R ⊆ X ∧ R \ M = U ∧ (R \ W).Nonempty ∧ ∀ Y ∈ H, Y \ M = U → (∀ Z ∈ H, Z \ M = U → Z ⊆ Y → Y ⊆ Z) → ∀ A ∈ L, Y ∪ A ≠ R := by
    have hstrip : ∀ I : Finset α, ∀ x ∈ (V ∪ I) \ W, x ∈ I := by
      intro I x hx
      obtain ⟨hxVI, hxW⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp hxVI with hxV | hxI
      · exact False.elim (hxW (hVW hxV))
      · exact hxI
    have hout : ∀ x ∈ X, x ∉ W → x ∉ T := by
      intro x hxX hxW hxT
      have hem : x ∈ (X \ W) ∩ T := Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxX, hxW⟩, hxT⟩
      rw [hoff] at hem
      exact Finset.notMem_empty x hem
    have hdisj : ((V ∪ G) \ W) ∩ ((V ∪ K) \ W) = ∅ := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxG', hxK'⟩ := Finset.mem_inter.mp hx
        have hxG := hstrip G x hxG'
        have hxK := hstrip K x hxK'
        have hxT := hout x (hGX hxG) (Finset.mem_sdiff.mp hxG').2
        have hedge : ((G ∩ K) \ T).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxG, hxK⟩, hxT⟩⟩
        exact False.elim (hsep G hG K hK hGa hGb hKb hKa (Relation.ReflTransGen.single ⟨hG, hK, hedge, Or.inr hGb, Or.inl hKa⟩))
      · intro hx
        exact False.elim (Finset.notMem_empty x hx)
    have hne : V ∪ G ≠ V ∪ K := by
      intro heq
      obtain ⟨x, hx⟩ := hGe
      obtain ⟨hxG, hxW⟩ := Finset.mem_sdiff.mp hx
      have hxVG : x ∈ (V ∪ G) \ W := Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hxG), hxW⟩
      have hxVK : x ∈ (V ∪ K) \ W := by
        rw [← heq]
        exact hxVG
      have hem := Finset.mem_inter.mpr ⟨hxVG, hxVK⟩
      rw [hdisj] at hem
      exact Finset.notMem_empty x hem
    refine ⟨hne, hdisj, ?_⟩
    intro R hR
    have hex : ∃ I ∈ S, I ⊆ X ∧ (a ∉ I ∨ b ∉ I) ∧ (I \ W).Nonempty ∧ R = V ∪ I := by
      rcases Finset.mem_insert.mp hR with hRG | hRK
      · exact ⟨G, hG, hGX, Or.inr hGb, hGe, hRG⟩
      · exact ⟨K, hK, hKX, Or.inl hKa, hKe, Finset.mem_singleton.mp hRK⟩
    obtain ⟨I, hI, hIX, hlab, hIe, hRI⟩ := hex
    have hIH : I ∈ H := by
      refine (hgen I).mpr ⟨{I}, Finset.singleton_subset_iff.mpr hI, ?_⟩
      ext x
      simp [Finset.mem_biUnion]
    have hRH : R ∈ H := by
      rw [hRI]
      exact hc V hV I hIH
    have hVR : V ⊆ R := by
      intro x hx
      rw [hRI]
      exact Finset.mem_union.mpr (Or.inl hx)
    have hRX : R ⊆ X := by
      intro x hx
      rw [hRI] at hx
      rcases Finset.mem_union.mp hx with hxV | hxI
      · exact hVX hxV
      · exact hIX hxI
    have hRU : R \ M = U := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxR, hxM⟩ := Finset.mem_sdiff.mp hx
        rw [← hXU]
        exact Finset.mem_sdiff.mpr ⟨hRX hxR, hxM⟩
      · intro hx
        rw [← hVU] at hx
        obtain ⟨hxV, hxM⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hVR hxV, hxM⟩
    have hRe : (R \ W).Nonempty := by
      obtain ⟨x, hx⟩ := hIe
      obtain ⟨hxI, hxW⟩ := Finset.mem_sdiff.mp hx
      rw [hRI]
      exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hxI), hxW⟩⟩
    refine ⟨hRH, hVR, hRX, hRU, hRe, ?_⟩
    refine connected_escape_opposite_core_demands_exclude_minimal_extensions H S L T M U W R D B F C p a b hgen hU hRU hC hD hdom ?_ ?_ hF hp ?_ hforce havoid ?_ ?_ ?_ hsep
    · intro x hx
      obtain ⟨hxV, hxM⟩ := Finset.mem_inter.mp (hB hx)
      exact Finset.mem_inter.mpr ⟨hVR hxV, hxM⟩
    · intro x hx
      obtain ⟨hxV, hxM⟩ := Finset.mem_inter.mp (hB hx)
      exact Finset.mem_inter.mpr ⟨hVW hxV, hxM⟩
    · intro A hA hAR
      apply hinacc A hA
      intro x hx
      exact hRX (hAR hx)
    · intro f hf
      obtain ⟨s, hs, t, ht, hfs, hft, hls, hlt⟩ := hopp f hf
      refine ⟨s, hs, t, ht, hfs, hft, ?_, ?_⟩
      · intro J hJ hJR hsJ hfJ
        apply hls J hJ _ hsJ hfJ
        intro x hx
        exact hRX (hJR hx)
      · intro J hJ hJR htJ hfJ
        apply hlt J hJ _ htJ hfJ
        intro x hx
        exact hRX (hJR hx)
    · ext x
      constructor
      · intro hx
        obtain ⟨hxRW, hxT⟩ := Finset.mem_inter.mp hx
        obtain ⟨hxR, hxW⟩ := Finset.mem_sdiff.mp hxRW
        exact False.elim (hout x (hRX hxR) hxW hxT)
      · intro hx
        exact False.elim (Finset.notMem_empty x hx)
    · intro x hx y hy
      rw [hRI] at hx hy
      exact ⟨I, hI, I, hI, hstrip I x hx, hstrip I y hy, hlab, hlab, Relation.ReflTransGen.refl⟩

theorem opposite_exchange_reachability_localizes_all_thresholds (S I L : Finset (Finset α)) (T Y : Finset α) (a b p q r : α) (hI : I ⊆ S) (htrace : ∀ P ∈ I, a ∉ P ∧ b ∉ P ∧ (P \ Y) ∩ T = ∅) (hL : ∀ R ∈ L, ∃ D ⊆ I, D.biUnion id \ Y = R) (hlabelq : ∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → q ∈ G → p ∉ G → a ∈ G ∧ b ∉ G) (hlabelr : ∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → r ∈ G → p ∉ G → b ∈ G ∧ a ∉ G) (hsep : ∀ G ∈ S, ∀ K ∈ S, a ∈ G → b ∉ G → b ∈ K → a ∉ K → ¬ Relation.ReflTransGen (fun V W : Finset α => V ∈ S ∧ W ∈ S ∧ ((V ∩ W) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ W ∨ b ∉ W)) G K) : ∃ B : Finset α, (∀ P ∈ I, P \ Y ⊆ B ∨ (P \ Y) ∩ B = ∅) ∧ (∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → q ∈ G → p ∉ G → G \ Y ⊆ B) ∧ (∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → r ∈ G → p ∉ G → (G \ Y) ∩ B = ∅) := by
    classical
    let E : Finset α → Finset α → Prop := fun V W =>
      V ∈ S ∧ W ∈ S ∧ ((V ∩ W) \ T).Nonempty ∧
        (a ∉ V ∨ b ∉ V) ∧ (a ∉ W ∨ b ∉ W)
    let A := S.filter (fun V => (a ∉ V ∨ b ∉ V) ∧
      ∃ G ∈ S, a ∈ G ∧ b ∉ G ∧ Relation.ReflTransGen E G V)
    let B := A.biUnion (fun V => V \ T)
    have hoff : ∀ P ∈ I, ∀ x ∈ P \ Y, x ∉ T := by
      intro P hP x hx
      exact Finset.disjoint_left.mp
        (Finset.disjoint_iff_inter_eq_empty.mpr (htrace P hP).2.2) hx
    have hcover : ∀ V ∈ A, V \ T ⊆ B := by
      intro V hV x hx
      exact Finset.mem_biUnion.mpr ⟨V, hV, hx⟩
    have hreach : ∀ V ∈ S, (a ∉ V ∨ b ∉ V) →
        ∀ x ∈ V, x ∈ B → V ∈ A := by
      intro V hVS hV x hxV hxB
      obtain ⟨W, hWA, hxWT⟩ := Finset.mem_biUnion.mp hxB
      obtain ⟨hWS, hW, G, hGS, haG, hbG, hpath⟩ := Finset.mem_filter.mp hWA
      obtain ⟨hxW, hxT⟩ := Finset.mem_sdiff.mp hxWT
      have hedge : E W V := by
        refine ⟨hWS, hVS, ?_, hW, hV⟩
        exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxW, hxV⟩, hxT⟩⟩
      exact Finset.mem_filter.mpr ⟨hVS, hV, G, hGS, haG, hbG,
        Relation.ReflTransGen.tail hpath hedge⟩
    refine ⟨B, ?_, ?_, ?_⟩
    · intro P hP
      by_cases hPA : P ∈ A
      · left
        intro x hx
        exact hcover P hPA (Finset.mem_sdiff.mpr
          ⟨(Finset.mem_sdiff.mp hx).1, hoff P hP x hx⟩)
      · right
        apply Finset.disjoint_iff_inter_eq_empty.mp
        apply Finset.disjoint_left.mpr
        intro x hx hxB
        exact hPA (hreach P (hI hP) (Or.inl (htrace P hP).1) x
          (Finset.mem_sdiff.mp hx).1 hxB)
    · intro R hR G hGS hsub hqG hpG
      obtain ⟨haG, hbG⟩ := hlabelq R hR G hGS hsub hqG hpG
      have hGA : G ∈ A := by
        exact Finset.mem_filter.mpr ⟨hGS, Or.inr hbG, G, hGS, haG, hbG,
          Relation.ReflTransGen.refl⟩
      obtain ⟨D, hDI, hD⟩ := hL R hR
      intro x hx
      obtain ⟨hxG, hxY⟩ := Finset.mem_sdiff.mp hx
      have hxR : x ∈ R := (Finset.mem_union.mp (hsub hxG)).resolve_left hxY
      rw [← hD] at hxR
      obtain ⟨P, hPD, hxP⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hxR).1
      have hxT : x ∉ T := hoff P (hDI hPD) x (Finset.mem_sdiff.mpr ⟨hxP, hxY⟩)
      exact hcover G hGA (Finset.mem_sdiff.mpr ⟨hxG, hxT⟩)
    · intro R hR G hGS hsub hrG hpG
      obtain ⟨hbG, haG⟩ := hlabelr R hR G hGS hsub hrG hpG
      apply Finset.disjoint_iff_inter_eq_empty.mp
      apply Finset.disjoint_left.mpr
      intro x hx hxB
      have hGA := hreach G hGS (Or.inl haG) x (Finset.mem_sdiff.mp hx).1 hxB
      obtain ⟨_, _, K, hKS, haK, hbK, hpath⟩ := Finset.mem_filter.mp hGA
      exact hsep K hKS G hGS haK hbK hbG haG hpath

theorem common_realized_base_iff_forced_core_and_interior_support (H S : Finset (Finset α)) (M U W X D B F : Finset α) (C : α → Finset (Finset α)) (hgen : ∀ Z, Z ∈ H ↔ ∃ R ⊆ S, R.biUnion id = Z) (hU : W \ M = U) (hXU : X \ M = U) (hC : ∀ q ∈ U, ∀ P, P ∈ C q ↔ (∃ G ∈ S, q ∈ G ∧ G \ M ⊆ U ∧ G ∩ M = P) ∧ ∀ K ∈ S, q ∈ K → K \ M ⊆ U → K ∩ M ⊆ P → P ⊆ K ∩ M) (hD : D ⊆ U) (hdom : ∀ q ∈ U \ D, (∅ : Finset α) ∈ C q ∨ ∃ r ∈ D, ∀ P ∈ C r, ∃ Q ∈ C q, Q ⊆ P) (hB : B ⊆ X ∩ W) (hF : F ⊆ W ∩ M) (hforce : ∀ f ∈ F, ∃ s ∈ D, ∀ Q ∈ C s, Q ⊆ W ∩ M → f ∈ Q) (hcover : ∀ r ∈ D, ∃ P ∈ C r, P ⊆ B ∪ F) : (∃ V ∈ H, B ⊆ V ∧ V ⊆ X ∩ W ∧ V \ M = U) ↔ F ⊆ X ∧ ∀ x ∈ B, ∃ G ∈ S, x ∈ G ∧ G ⊆ X ∩ W := by
    classical
    constructor
    · rintro ⟨V, hV, hBV, hVW, hVU⟩
      obtain ⟨R, hRS, hR⟩ := (hgen V).mp hV
      have hsupp : ∀ x ∈ V, ∃ G ∈ S, x ∈ G ∧ G ⊆ V := by
        intro x hx
        rw [← hR] at hx
        obtain ⟨G, hGR, hxG⟩ := Finset.mem_biUnion.mp hx
        refine ⟨G, hRS hGR, hxG, ?_⟩
        intro y hy
        rw [← hR]
        exact Finset.mem_biUnion.mpr ⟨G, hGR, hy⟩
      constructor
      · intro f hf
        obtain ⟨s, hsD, hsforce⟩ := hforce f hf
        have hsU : s ∈ U := hD hsD
        have hsV : s ∈ V := by
          have hs := hsU
          rw [← hVU] at hs
          exact (Finset.mem_sdiff.mp hs).1
        obtain ⟨I, hIS, hsI, hIV⟩ := hsupp s hsV
        have hIU : I \ M ⊆ U := by
          intro y hy
          obtain ⟨hyI, hyM⟩ := Finset.mem_sdiff.mp hy
          rw [← hVU]
          exact Finset.mem_sdiff.mpr ⟨hIV hyI, hyM⟩
        have hsmall : ∀ n : ℕ, ∀ J ∈ S, s ∈ J → J \ M ⊆ U → J ∩ M ⊆ V → (J ∩ M).card ≤ n → ∃ P ∈ C s, P ⊆ V := by
          intro n
          induction n with
          | zero =>
            intro J hJS hsJ hJU hJV hn
            refine ⟨J ∩ M, (hC s hsU (J ∩ M)).mpr ⟨⟨J, hJS, hsJ, hJU, rfl⟩, ?_⟩, hJV⟩
            intro K hKS hsK hKU hKJ
            have heq : K ∩ M = J ∩ M := by
              apply Finset.eq_of_subset_of_card_le hKJ
              omega
            rw [heq]
          | succ n ih =>
            intro J hJS hsJ hJU hJV hn
            by_cases hm : ∀ K ∈ S, s ∈ K → K \ M ⊆ U → K ∩ M ⊆ J ∩ M → J ∩ M ⊆ K ∩ M
            · exact ⟨J ∩ M, (hC s hsU (J ∩ M)).mpr ⟨⟨J, hJS, hsJ, hJU, rfl⟩, hm⟩, hJV⟩
            · push Not at hm
              obtain ⟨K, hKS, hsK, hKU, hKJ, hnot⟩ := hm
              have hlt : (K ∩ M).card < (J ∩ M).card := by
                by_contra hle
                have heq : K ∩ M = J ∩ M := Finset.eq_of_subset_of_card_le hKJ (by omega)
                apply hnot
                rw [heq]
              exact ih K hKS hsK hKU (Finset.Subset.trans hKJ hJV) (by omega)
        have hIMV : I ∩ M ⊆ V := by
          intro y hy
          exact hIV (Finset.mem_inter.mp hy).1
        obtain ⟨P, hPC, hPV⟩ := hsmall (I ∩ M).card I hIS hsI hIU hIMV (Nat.le_refl _)
        obtain ⟨G, hGS, hsG, hGU, hGP⟩ := ((hC s hsU P).mp hPC).1
        have hPW : P ⊆ W ∩ M := by
          intro y hy
          have hyM : y ∈ M := by
            have hyG : y ∈ G ∩ M := by
              rw [hGP]
              exact hy
            exact (Finset.mem_inter.mp hyG).2
          exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hVW (hPV hy))).2, hyM⟩
        exact (Finset.mem_inter.mp (hVW (hPV (hsforce P hPC hPW)))).1
      · intro x hx
        obtain ⟨G, hGS, hxG, hGV⟩ := hsupp x (hBV hx)
        exact ⟨G, hGS, hxG, Finset.Subset.trans hGV hVW⟩
    · rintro ⟨hFX, hsupp⟩
      have hBF : B ∪ F ⊆ X ∩ W := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxB | hxF
        · exact hB hxB
        · exact Finset.mem_inter.mpr ⟨hFX hxF, (Finset.mem_inter.mp (hF hxF)).1⟩
      have htrace : ∀ q ∈ U, ∃ P ∈ C q, P ⊆ B ∪ F := by
        intro q hqU
        by_cases hqD : q ∈ D
        · exact hcover q hqD
        · rcases hdom q (Finset.mem_sdiff.mpr ⟨hqU, hqD⟩) with hem | hdomq
          · exact ⟨∅, hem, Finset.empty_subset _⟩
          · obtain ⟨r, hrD, hrq⟩ := hdomq
            obtain ⟨P, hPC, hP⟩ := hcover r hrD
            obtain ⟨Q, hQC, hQP⟩ := hrq P hPC
            exact ⟨Q, hQC, Finset.Subset.trans hQP hP⟩
      have hUXW : U ⊆ X ∩ W := by
        intro y hy
        have hyX := hy
        have hyW := hy
        rw [← hXU] at hyX
        rw [← hU] at hyW
        exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hyX).1, (Finset.mem_sdiff.mp hyW).1⟩
      let R := S.filter (fun G => G ⊆ X ∩ W)
      have hRS : R ⊆ S := by
        intro G hG
        exact (Finset.mem_filter.mp hG).1
      have hRXW : R.biUnion id ⊆ X ∩ W := by
        intro x hx
        obtain ⟨G, hGR, hxG⟩ := Finset.mem_biUnion.mp hx
        have hGXW : G ⊆ X ∩ W := (Finset.mem_filter.mp hGR).2
        exact hGXW hxG
      refine ⟨R.biUnion id, (hgen _).mpr ⟨R, hRS, rfl⟩, ?_, hRXW, ?_⟩
      · intro x hx
        obtain ⟨G, hGS, hxG, hGXW⟩ := hsupp x hx
        have hGR : G ∈ R := Finset.mem_filter.mpr ⟨hGS, hGXW⟩
        exact Finset.mem_biUnion.mpr ⟨G, hGR, hxG⟩
      · ext q
        constructor
        · intro hq
          obtain ⟨hqR, hqM⟩ := Finset.mem_sdiff.mp hq
          rw [← hXU]
          exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (hRXW hqR)).1, hqM⟩
        · intro hqU
          obtain ⟨P, hPC, hP⟩ := htrace q hqU
          obtain ⟨G, hGS, hqG, hGU, hGP⟩ := ((hC q hqU P).mp hPC).1
          have hGXW : G ⊆ X ∩ W := by
            intro y hyG
            by_cases hyM : y ∈ M
            · have hyP : y ∈ P := by
                rw [← hGP]
                exact Finset.mem_inter.mpr ⟨hyG, hyM⟩
              exact hBF (hP hyP)
            · exact hUXW (hGU (Finset.mem_sdiff.mpr ⟨hyG, hyM⟩))
          have hGR : G ∈ R := Finset.mem_filter.mpr ⟨hGS, hGXW⟩
          have hqM := hqU
          rw [← hXU] at hqM
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨G, hGR, hqG⟩, (Finset.mem_sdiff.mp hqM).2⟩

theorem realized_residual_cut_exact_rectangle_complement (L A D : Finset (Finset α)) (B : Finset α) (hc : UC L) (hsplit : ∀ R ∈ L, R ∩ B ∈ L ∧ R \ B ∈ L) (hA : A ⊆ L.image (fun R => R ∩ B)) (hD : D ⊆ L.image (fun R => R \ B)) : (L.filter (fun R => R ∩ B ∉ A ∨ R \ B ∉ D)).card + A.card * D.card = (L.image (fun R => R ∩ B)).card * (L.image (fun R => R \ B)).card := by
    have hrec : ∀ R : Finset α, (R ∩ B) ∪ (R \ B) = R := by
      intro R
      ext x
      by_cases hx : x ∈ B <;> simp [hx]
    have hcount : ∀ E P Q : Finset (Finset α),
        P ⊆ L.image (fun R => R ∩ B) →
        Q ⊆ L.image (fun R => R \ B) →
        (∀ R, R ∈ E ↔ R ∈ L ∧ R ∩ B ∈ P ∧ R \ B ∈ Q) →
        E.card = P.card * Q.card := by
      intro E P Q hP hQ hE
      rw [← Finset.card_product]
      refine Finset.card_bij (fun R _ => (R ∩ B, R \ B)) ?_ ?_ ?_
      · intro R hR
        exact Finset.mem_product.mpr ((hE R).mp hR).2
      · intro R hR Z hZ heq
        have he := congrArg (fun t : Finset α × Finset α => t.1 ∪ t.2) heq
        change (R ∩ B) ∪ (R \ B) = (Z ∩ B) ∪ (Z \ B) at he
        rw [hrec R, hrec Z] at he
        exact he
      · rintro ⟨X, Y⟩ hXY
        obtain ⟨hX, hY⟩ := Finset.mem_product.mp hXY
        change X ∈ P at hX
        change Y ∈ Q at hY
        obtain ⟨R, hR, hr⟩ := Finset.mem_image.mp (hP hX)
        obtain ⟨Z, hZ, hz⟩ := Finset.mem_image.mp (hQ hY)
        subst X
        subst Y
        have hl : ((R ∩ B) ∪ (Z \ B)) ∩ B = R ∩ B := by
          ext x
          by_cases hx : x ∈ B <;> simp [hx]
        have hd : ((R ∩ B) ∪ (Z \ B)) \ B = Z \ B := by
          ext x
          by_cases hx : x ∈ B <;> simp [hx]
        have hm : (R ∩ B) ∪ (Z \ B) ∈ E := by
          apply (hE _).mpr
          refine ⟨hc _ (hsplit R hR).1 _ (hsplit Z hZ).2, ?_, ?_⟩
          · rw [hl]
            exact hX
          · rw [hd]
            exact hY
        refine ⟨(R ∩ B) ∪ (Z \ B), hm, ?_⟩
        change (((R ∩ B) ∪ (Z \ B)) ∩ B, ((R ∩ B) ∪ (Z \ B)) \ B) = (R ∩ B, Z \ B)
        rw [hl, hd]
    have htotal : L.card = (L.image (fun R => R ∩ B)).card *
        (L.image (fun R => R \ B)).card := by
      apply hcount L _ _ (fun _ h => h) (fun _ h => h)
      intro R
      constructor
      · intro hR
        exact ⟨hR, Finset.mem_image.mpr ⟨R, hR, rfl⟩,
          Finset.mem_image.mpr ⟨R, hR, rfl⟩⟩
      · intro h
        exact h.1
    have hactive : (L.filter (fun R => R ∩ B ∈ A ∧ R \ B ∈ D)).card =
        A.card * D.card := by
      apply hcount _ A D hA hD
      intro R
      exact Finset.mem_filter
    have hcomp : L.filter (fun R => R ∩ B ∉ A ∨ R \ B ∉ D) =
        L.filter (fun R => ¬ (R ∩ B ∈ A ∧ R \ B ∈ D)) := by
      ext R
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨hR, h⟩
        refine ⟨hR, ?_⟩
        intro hboth
        rcases h with ha | hd
        · exact ha hboth.1
        · exact hd hboth.2
      · rintro ⟨hR, h⟩
        refine ⟨hR, ?_⟩
        by_cases ha : R ∩ B ∈ A
        · exact Or.inr (fun hd => h ⟨ha, hd⟩)
        · exact Or.inl ha
    rw [hcomp, ← hactive, ← htotal, Nat.add_comm]
    exact Finset.card_filter_add_card_filter_not (s := L)
      (fun R => R ∩ B ∈ A ∧ R \ B ∈ D)

theorem unsupported_exterior_point_forces_comparable_labels_and_off_triple_escape (S : Finset (Finset α)) (T X W : Finset α) (x : α) (hx : x ∉ T) (hunsupported : ∀ I ∈ S, x ∈ I → ¬ I ⊆ X ∩ W) (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ A ∈ S, ∀ B ∈ S, a ∈ A → b ∉ A → b ∈ B → a ∉ B → ¬ Relation.ReflTransGen (fun V Z : Finset α => V ∈ S ∧ Z ∈ S ∧ ((V ∩ Z) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ Z ∨ b ∉ Z)) A B) : ∀ G ∈ S, ∀ K ∈ S, x ∈ G → x ∈ K → G ⊆ X → K ⊆ W → (G ∩ T ⊆ K ∩ T ∧ (G \ W).Nonempty ∧ (G \ W) ∩ T = ∅) ∨ (K ∩ T ⊆ G ∩ T ∧ (K \ X).Nonempty ∧ (K \ X) ∩ T = ∅) := by
    intro G hGS K hKS hxG hxK hGX hKW
    have hcomp : G ∩ T ⊆ K ∩ T ∨ K ∩ T ⊆ G ∩ T := by
      by_cases hGK : G ∩ T ⊆ K ∩ T
      · exact Or.inl hGK
      right
      by_contra hKG
      obtain ⟨a, haGT, haKT⟩ := Finset.not_subset.mp hGK
      obtain ⟨b, hbKT, hbGT⟩ := Finset.not_subset.mp hKG
      obtain ⟨haG, haT⟩ := Finset.mem_inter.mp haGT
      obtain ⟨hbK, hbT⟩ := Finset.mem_inter.mp hbKT
      have haK : a ∉ K := by
        intro h
        exact haKT (Finset.mem_inter.mpr ⟨h, haT⟩)
      have hbG : b ∉ G := by
        intro h
        exact hbGT (Finset.mem_inter.mpr ⟨h, hbT⟩)
      have hab : a ≠ b := by
        intro heq
        exact hbG (heq ▸ haG)
      apply hsep a haT b hbT hab G hGS K hKS haG hbG hbK haK
      apply Relation.ReflTransGen.single
      exact ⟨hGS, hKS, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxG, hxK⟩, hx⟩⟩, Or.inr hbG, Or.inl haK⟩
    rcases hcomp with hGK | hKG
    · left
      refine ⟨hGK, ?_, ?_⟩
      · have hn : ¬ G ⊆ W := by
          intro hGW
          apply hunsupported G hGS hxG
          intro y hy
          exact Finset.mem_inter.mpr ⟨hGX hy, hGW hy⟩
        obtain ⟨y, hyG, hyW⟩ := Finset.not_subset.mp hn
        exact ⟨y, Finset.mem_sdiff.mpr ⟨hyG, hyW⟩⟩
      · apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨y, hy⟩
        obtain ⟨hyGW, hyT⟩ := Finset.mem_inter.mp hy
        obtain ⟨hyG, hyW⟩ := Finset.mem_sdiff.mp hyGW
        exact hyW (hKW (Finset.mem_inter.mp (hGK (Finset.mem_inter.mpr ⟨hyG, hyT⟩))).1)
    · right
      refine ⟨hKG, ?_, ?_⟩
      · have hn : ¬ K ⊆ X := by
          intro hKX
          apply hunsupported K hKS hxK
          intro y hy
          exact Finset.mem_inter.mpr ⟨hKX hy, hKW hy⟩
        obtain ⟨y, hyK, hyX⟩ := Finset.not_subset.mp hn
        exact ⟨y, Finset.mem_sdiff.mpr ⟨hyK, hyX⟩⟩
      · apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨y, hy⟩
        obtain ⟨hyKX, hyT⟩ := Finset.mem_inter.mp hy
        obtain ⟨hyK, hyX⟩ := Finset.mem_sdiff.mp hyKX
        exact hyX (hGX (Finset.mem_inter.mp (hKG (Finset.mem_inter.mpr ⟨hyK, hyT⟩))).1)

theorem split_generated_residuals_ranked_ownership_rectangle_bound (H S I K L J A D : Finset (Finset α)) (Y B : Finset α) (p q r : α) (rank : Finset α → ℕ) (hgen : ∀ X, X ∈ H ↔ ∃ R ⊆ S, R.biUnion id = X) (hL : ∀ R, R ∈ L ↔ ∃ E ⊆ I, E.biUnion id \ Y = R) (hcut : ∀ P ∈ I, P \ Y ⊆ B ∨ (P \ Y) ∩ B = ∅) (hK : K ⊆ H) (hearlier : ∀ Z ∈ K, rank Z < rank Y → p ∉ Z ∧ q ∈ Z ∧ r ∈ Z) (hlocalq : ∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → q ∈ G → p ∉ G → G \ Y ⊆ B) (hlocalr : ∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → r ∈ G → p ∉ G → (G \ Y) ∩ B = ∅) (hA : A = (L.image (fun R => R ∩ B)).filter (fun P => ∃ G ∈ S, q ∈ G ∧ p ∉ G ∧ G \ Y ⊆ P)) (hD : D = (L.image (fun R => R \ B)).filter (fun P => ∃ G ∈ S, r ∈ G ∧ p ∉ G ∧ G \ Y ⊆ P)) : (L.image (fun R => R ∩ B)).card * (L.image (fun R => R \ B)).card ≤ (L.filter (fun R => ∀ Z ∈ K, rank Z < rank Y → Y ∪ R ∉ J.image (fun Q => Z ∪ Q))).card + A.card * D.card := by
    have hmem : ∀ E : Finset (Finset α), ∀ x : α,
        x ∈ E.biUnion id \ Y ↔ ∃ P ∈ E, x ∈ P \ Y := by
      intro E x
      constructor
      · intro hx
        obtain ⟨hxE, hxY⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨P, hP, hxP⟩ := Finset.mem_biUnion.mp hxE
        exact ⟨P, hP, Finset.mem_sdiff.mpr ⟨hxP, hxY⟩⟩
      · rintro ⟨P, hP, hxP⟩
        obtain ⟨hx, hxY⟩ := Finset.mem_sdiff.mp hxP
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hP, hx⟩, hxY⟩
    have hc : UC L := by
      intro R hR Z hZ
      obtain ⟨E, hE, he⟩ := (hL R).mp hR
      obtain ⟨F, hF, hf⟩ := (hL Z).mp hZ
      subst R
      subst Z
      apply (hL _).mpr
      refine ⟨E ∪ F, Finset.union_subset hE hF, ?_⟩
      ext x
      rw [hmem, Finset.mem_union, hmem, hmem]
      constructor
      · rintro ⟨P, hP, hx⟩
        rcases Finset.mem_union.mp hP with hp | hp
        · exact Or.inl ⟨P, hp, hx⟩
        · exact Or.inr ⟨P, hp, hx⟩
      · rintro (⟨P, hp, hx⟩ | ⟨P, hp, hx⟩)
        · exact ⟨P, Finset.mem_union.mpr (Or.inl hp), hx⟩
        · exact ⟨P, Finset.mem_union.mpr (Or.inr hp), hx⟩
    have hsplit : ∀ R ∈ L, R ∩ B ∈ L ∧ R \ B ∈ L := by
      intro R hR
      obtain ⟨E, hE, he⟩ := (hL R).mp hR
      subst R
      constructor
      · apply (hL _).mpr
        refine ⟨E.filter (fun P => P \ Y ⊆ B), ?_, ?_⟩
        · intro P hP
          exact hE (Finset.mem_filter.mp hP).1
        · ext x
          rw [hmem, Finset.mem_inter, hmem]
          constructor
          · rintro ⟨P, hP, hx⟩
            obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hP
            exact ⟨⟨P, hp, hx⟩, hs hx⟩
          · rintro ⟨⟨P, hp, hx⟩, hxB⟩
            rcases hcut P (hE hp) with hs | hd
            · exact ⟨P, Finset.mem_filter.mpr ⟨hp, hs⟩, hx⟩
            · have hz : x ∈ (P \ Y) ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩
              rw [hd] at hz
              simp at hz
      · apply (hL _).mpr
        refine ⟨E.filter (fun P => (P \ Y) ∩ B = ∅), ?_, ?_⟩
        · intro P hP
          exact hE (Finset.mem_filter.mp hP).1
        · ext x
          rw [hmem, Finset.mem_sdiff, hmem]
          constructor
          · rintro ⟨P, hP, hx⟩
            obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hP
            refine ⟨⟨P, hp, hx⟩, ?_⟩
            intro hxB
            have hz : x ∈ (P \ Y) ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩
            rw [hd] at hz
            simp at hz
          · rintro ⟨⟨P, hp, hx⟩, hxB⟩
            rcases hcut P (hE hp) with hs | hd
            · exact False.elim (hxB (hs hx))
            · exact ⟨P, Finset.mem_filter.mpr ⟨hp, hd⟩, hx⟩
    have hprod : (L.image (fun R => R ∩ B)).card *
        (L.image (fun R => R \ B)).card ≤ L.card := by
      have he := realized_residual_cut_exact_rectangle_complement L ∅ ∅ B hc hsplit
        (Finset.empty_subset _) (Finset.empty_subset _)
      rw [← he, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
      apply Finset.card_le_card
      intro R hR
      exact (Finset.mem_filter.mp hR).1
    have hloss := ranked_residual_losses_bounded_by_opposite_activation_product
      H S K L J Y B p q r rank hgen hK hearlier hlocalq hlocalr
    rw [← hA, ← hD] at hloss
    have hpart := Finset.card_filter_add_card_filter_not (s := L)
      (fun R => ∃ Z ∈ K, rank Z < rank Y ∧ Y ∪ R ∈ J.image (fun Q => Z ∪ Q))
    apply le_trans hprod
    rw [← hpart, Nat.add_comm]
    refine Nat.add_le_add ?_ hloss
    apply Finset.card_le_card
    intro R hR
    obtain ⟨hr, hn⟩ := Finset.mem_filter.mp hR
    exact Finset.mem_filter.mpr ⟨hr, fun Z hZ hlt hm => hn ⟨Z, hZ, hlt, hm⟩⟩

theorem connected_two_ceiling_generators_uniform_off_triple_escape (S R : Finset (Finset α)) (T X W : Finset α) (hR : R ⊆ S) (hcover : ∀ G ∈ R, G ⊆ X ∨ G ⊆ W) (hconn : ∀ G ∈ R, ∀ K ∈ R, Relation.ReflTransGen (fun V Z : Finset α => V ∈ R ∧ Z ∈ R ∧ ((V ∩ Z) \ T).Nonempty) G K) (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ G ∈ S, ∀ K ∈ S, a ∈ G → b ∉ G → b ∈ K → a ∉ K → ¬ Relation.ReflTransGen (fun V Z : Finset α => V ∈ S ∧ Z ∈ S ∧ ((V ∩ Z) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ Z ∨ b ∉ Z)) G K) : (∀ G ∈ R, G ⊆ X → (G \ W) ∩ T = ∅) ∨ (∀ K ∈ R, K ⊆ W → (K \ X) ∩ T = ∅) := by
    by_cases hex : ∃ G ∈ R, G ⊆ X ∧ ((G \ W) ∩ T).Nonempty
    · right
      obtain ⟨G, hGR, hGX, a, ha⟩ := hex
      obtain ⟨haGW, haT⟩ := Finset.mem_inter.mp ha
      obtain ⟨haG, haW⟩ := Finset.mem_sdiff.mp haGW
      have haX : a ∈ X := hGX haG
      intro K hKR hKW
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨b, hb⟩
      obtain ⟨hbKX, hbT⟩ := Finset.mem_inter.mp hb
      obtain ⟨hbK, hbX⟩ := Finset.mem_sdiff.mp hbKX
      have hab : a ≠ b := by
        intro heq
        exact hbX (heq ▸ haX)
      have hbG : b ∉ G := by
        intro h
        exact hbX (hGX h)
      have haK : a ∉ K := by
        intro h
        exact haW (hKW h)
      have hmiss : ∀ V ∈ R, a ∉ V ∨ b ∉ V := by
        intro V hVR
        rcases hcover V hVR with hVX | hVW
        · right
          intro h
          exact hbX (hVX h)
        · left
          intro h
          exact haW (hVW h)
      apply hsep a haT b hbT hab G (hR hGR) K (hR hKR) haG hbG hbK haK
      refine Relation.ReflTransGen.mono (r := fun V Z : Finset α => V ∈ R ∧ Z ∈ R ∧ ((V ∩ Z) \ T).Nonempty) ?_ G K (hconn G hGR K hKR)
      intro V Z hVZ
      obtain ⟨hVR, hZR, hover⟩ := hVZ
      exact ⟨hR hVR, hR hZR, hover, hmiss V hVR, hmiss Z hZR⟩
    · left
      intro G hGR hGX
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro hne
      exact hex ⟨G, hGR, hGX, hne⟩

theorem connected_unsupported_points_admit_uniform_escape_cover (S R : Finset (Finset α)) (T X W N : Finset α) (hR : R ⊆ S) (hcover : ∀ G ∈ R, G ⊆ X ∨ G ⊆ W) (hconn : ∀ G ∈ R, ∀ K ∈ R, Relation.ReflTransGen (fun V Z : Finset α => V ∈ R ∧ Z ∈ R ∧ ((V ∩ Z) \ T).Nonempty) G K) (hsep : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ G ∈ S, ∀ K ∈ S, a ∈ G → b ∉ G → b ∈ K → a ∉ K → ¬ Relation.ReflTransGen (fun V Z : Finset α => V ∈ S ∧ Z ∈ S ∧ ((V ∩ Z) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ Z ∨ b ∉ Z)) G K) (hN : ∀ x ∈ N, (∃ G ∈ R, x ∈ G ∧ G ⊆ X) ∧ (∃ K ∈ R, x ∈ K ∧ K ⊆ W)) (hunsupported : ∀ x ∈ N, ∀ G ∈ S, x ∈ G → ¬ G ⊆ X ∩ W) : ∃ D ⊆ R, N ⊆ D.biUnion id ∧ (∀ G ∈ D, ∃ x ∈ N, x ∈ G ∧ ∀ K ∈ D, x ∈ K → K = G) ∧ (((∀ G ∈ D, G ⊆ X ∧ (G \ W).Nonempty ∧ (G \ W) ∩ T = ∅)) ∨ (∀ G ∈ D, G ⊆ W ∧ (G \ X).Nonempty ∧ (G \ X) ∩ T = ∅)) := by
    classical
    have hthin : ∀ n : ℕ, ∀ A : Finset (Finset α), A.card ≤ n → N ⊆ A.biUnion id → ∃ D ⊆ A, N ⊆ D.biUnion id ∧ (∀ G ∈ D, ∃ x ∈ N, x ∈ G ∧ ∀ K ∈ D, x ∈ K → K = G) := by
      intro n
      induction n with
      | zero =>
        intro A hcard hNA
        refine ⟨A, fun _ h => h, hNA, ?_⟩
        intro G hGA
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨G, hGA⟩
        omega
      | succ n ih =>
        intro A hcard hNA
        by_cases hrem : ∃ G ∈ A, N ⊆ (A.erase G).biUnion id
        · obtain ⟨G, hGA, hcov⟩ := hrem
          have hlt : (A.erase G).card < A.card := Finset.card_lt_card (Finset.erase_ssubset hGA)
          have hle : (A.erase G).card ≤ n := by omega
          obtain ⟨D, hD, hND, hpriv⟩ := ih (A.erase G) hle hcov
          refine ⟨D, ?_, hND, hpriv⟩
          intro K hKD
          exact (Finset.mem_erase.mp (hD hKD)).2
        · refine ⟨A, fun _ h => h, hNA, ?_⟩
          intro G hGA
          by_contra hno
          apply hrem
          refine ⟨G, hGA, ?_⟩
          intro x hx
          by_contra hmiss
          have honly : ∀ K ∈ A, x ∈ K → K = G := by
            intro K hKA hxK
            by_contra hne
            exact hmiss (Finset.mem_biUnion.mpr ⟨K, Finset.mem_erase.mpr ⟨hne, hKA⟩, hxK⟩)
          obtain ⟨K, hKA, hxK⟩ := Finset.mem_biUnion.mp (hNA hx)
          have hxG : x ∈ G := by
            rw [← honly K hKA hxK]
            exact hxK
          exact hno ⟨x, hx, hxG, honly⟩
    rcases connected_two_ceiling_generators_uniform_off_triple_escape S R T X W hR hcover hconn hsep with hX | hW
    · let A := R.filter (fun G => G ⊆ X)
      have hcov : N ⊆ A.biUnion id := by
        intro x hx
        obtain ⟨G, hGR, hxG, hGX⟩ := (hN x hx).1
        exact Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGR, hGX⟩, hxG⟩
      obtain ⟨D, hD, hND, hprivate⟩ := hthin A.card A (Nat.le_refl _) hcov
      refine ⟨D, ?_, hND, hprivate, Or.inl ?_⟩
      · intro G hGD
        exact (Finset.mem_filter.mp (hD hGD)).1
      · intro G hGD
        obtain ⟨hGR, hGX⟩ := Finset.mem_filter.mp (hD hGD)
        obtain ⟨x, hxN, hxG, _⟩ := hprivate G hGD
        refine ⟨hGX, ?_, hX G hGR hGX⟩
        by_contra hempty
        have hGW : G ⊆ W := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hempty)
        apply hunsupported x hxN G (hR hGR) hxG
        intro y hy
        exact Finset.mem_inter.mpr ⟨hGX hy, hGW hy⟩
    · let A := R.filter (fun G => G ⊆ W)
      have hcov : N ⊆ A.biUnion id := by
        intro x hx
        obtain ⟨G, hGR, hxG, hGW⟩ := (hN x hx).2
        exact Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGR, hGW⟩, hxG⟩
      obtain ⟨D, hD, hND, hprivate⟩ := hthin A.card A (Nat.le_refl _) hcov
      refine ⟨D, ?_, hND, hprivate, Or.inr ?_⟩
      · intro G hGD
        exact (Finset.mem_filter.mp (hD hGD)).1
      · intro G hGD
        obtain ⟨hGR, hGW⟩ := Finset.mem_filter.mp (hD hGD)
        obtain ⟨x, hxN, hxG, _⟩ := hprivate G hGD
        refine ⟨hGW, ?_, hW G hGR hGW⟩
        by_contra hempty
        have hGX : G ⊆ X := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hempty)
        apply hunsupported x hxN G (hR hGR) hxG
        intro y hy
        exact Finset.mem_inter.mpr ⟨hGX hy, hGW hy⟩

theorem ranked_residual_losses_bounded_by_third_witness_activation_fibers (H S K L J A D : Finset (Finset α)) (Y B : Finset α) (p q r s : α) (rank : Finset α → ℕ) (hgen : ∀ X, X ∈ H ↔ ∃ E ⊆ S, E.biUnion id = X) (hK : K ⊆ H) (hearlier : ∀ Z ∈ K, rank Z < rank Y → p ∉ Z ∧ q ∈ Z ∧ r ∈ Z ∧ s ∈ Z) (hlocalq : ∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → q ∈ G → p ∉ G → G \ Y ⊆ B) (hlocalr : ∀ R ∈ L, ∀ G ∈ S, G ⊆ Y ∪ R → r ∈ G → p ∉ G → (G \ Y) ∩ B = ∅) (hA : A = (L.image (fun R => R ∩ B)).filter (fun P => ∃ G ∈ S, q ∈ G ∧ p ∉ G ∧ G \ Y ⊆ P)) (hD : D = (L.image (fun R => R \ B)).filter (fun Q => ∃ G ∈ S, r ∈ G ∧ p ∉ G ∧ G \ Y ⊆ Q)) : (L.filter (fun R => ∃ Z ∈ K, rank Z < rank Y ∧ Y ∪ R ∈ J.image (fun W => Z ∪ W))).card ≤ ∑ P ∈ A, (D.filter (fun Q => ∃ G ∈ S, s ∈ G ∧ p ∉ G ∧ (G \ Y) ∩ B ⊆ P ∧ (G \ Y) \ B ⊆ Q)).card := by
    let F : Finset α → Finset (Finset α) := fun P =>
      D.filter (fun Q => ∃ G ∈ S, s ∈ G ∧ p ∉ G ∧ (G \ Y) ∩ B ⊆ P ∧ (G \ Y) \ B ⊆ Q)
    let U : Finset α → Finset (Finset α) := fun P =>
      (F P).image (fun Q => P ∪ Q)
    have hsum : ∀ E : Finset (Finset α),
        (∑ P ∈ E, (U P).card) ≤ ∑ P ∈ E, (F P).card := by
      intro E
      induction E using Finset.induction_on with
      | empty => simp
      | insert P E hP ih =>
        rw [Finset.sum_insert hP, Finset.sum_insert hP]
        have hi : (U P).card ≤ (F P).card := by
          change ((F P).image (fun Q => P ∪ Q)).card ≤ (F P).card
          exact Finset.card_image_le
        exact Nat.add_le_add hi ih
    have hupper : (A.biUnion U).card ≤ ∑ P ∈ A, (F P).card := by
      exact le_trans Finset.card_biUnion_le (hsum A)
    refine le_trans ?_ hupper
    apply Finset.card_le_card
    intro R hR
    obtain ⟨hRL, Z, hZ, hlt, hjoin⟩ := Finset.mem_filter.mp hR
    obtain ⟨W, hW, heq⟩ := Finset.mem_image.mp hjoin
    obtain ⟨hp, hq, hr, hs⟩ := hearlier Z hZ hlt
    obtain ⟨E, hE, hEZ⟩ := (hgen Z).mp (hK hZ)
    have hsupport : ∀ t ∈ Z, ∃ G ∈ S, t ∈ G ∧ p ∉ G ∧
        G ⊆ Y ∪ R ∧ G \ Y ⊆ R := by
      intro t ht
      rw [← hEZ] at ht
      obtain ⟨G, hGE, htG⟩ := Finset.mem_biUnion.mp ht
      have hGZ : G ⊆ Z := by
        intro x hx
        rw [← hEZ]
        exact Finset.mem_biUnion.mpr ⟨G, hGE, hx⟩
      have hGR : G ⊆ Y ∪ R := by
        intro x hx
        rw [← heq]
        exact Finset.mem_union.mpr (Or.inl (hGZ hx))
      refine ⟨G, hE hGE, htG, fun hx => hp (hGZ hx), hGR, ?_⟩
      intro x hx
      obtain ⟨hxG, hxY⟩ := Finset.mem_sdiff.mp hx
      rcases Finset.mem_union.mp (hGR hxG) with hy | hz
      · exact False.elim (hxY hy)
      · exact hz
    obtain ⟨G, hG, hqG, hpG, hGR, hGY⟩ := hsupport q hq
    obtain ⟨I, hI, hrI, hpI, hIR, hIY⟩ := hsupport r hr
    obtain ⟨N, hN, hsN, hpN, hNR, hNY⟩ := hsupport s hs
    have hleft : R ∩ B ∈ A := by
      rw [hA]
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨R, hRL, rfl⟩,
        G, hG, hqG, hpG, ?_⟩
      intro x hx
      exact Finset.mem_inter.mpr ⟨hGY hx, hlocalq R hRL G hG hGR hqG hpG hx⟩
    have hright : R \ B ∈ D := by
      rw [hD]
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨R, hRL, rfl⟩,
        I, hI, hrI, hpI, ?_⟩
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hIY hx, ?_⟩
      intro hxB
      have hz : x ∈ (I \ Y) ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩
      rw [hlocalr R hRL I hI hIR hrI hpI] at hz
      exact Finset.notMem_empty x hz
    have hfiber : R \ B ∈ F (R ∩ B) := by
      change R \ B ∈ D.filter (fun Q => ∃ G ∈ S, s ∈ G ∧ p ∉ G ∧
        (G \ Y) ∩ B ⊆ R ∩ B ∧ (G \ Y) \ B ⊆ Q)
      refine Finset.mem_filter.mpr ⟨hright, N, hN, hsN, hpN, ?_, ?_⟩
      · intro x hx
        obtain ⟨hxN, hxB⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨hNY hxN, hxB⟩
      · intro x hx
        obtain ⟨hxN, hxB⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hNY hxN, hxB⟩
    refine Finset.mem_biUnion.mpr ⟨R ∩ B, hleft, ?_⟩
    change R ∈ (F (R ∩ B)).image (fun Q => (R ∩ B) ∪ Q)
    refine Finset.mem_image.mpr ⟨R \ B, hfiber, ?_⟩
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hi | hd
      · exact (Finset.mem_inter.mp hi).1
      · exact (Finset.mem_sdiff.mp hd).1
    · intro hx
      by_cases hb : x ∈ B
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hx, hb⟩))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, hb⟩))

theorem third_witness_transversal_excludes_activated_lower_rectangle (S A D : Finset (Finset α)) (Y B P₀ C : Finset α) (p s : α) (hP₀ : P₀ ∈ A) (hcut : ∀ G ∈ S, s ∈ G → p ∉ G → (G \ Y) ∩ B ⊆ P₀ → (((G \ Y) \ B) ∩ C).Nonempty) : (∑ P ∈ A, (D.filter (fun Q => ∃ G ∈ S, s ∈ G ∧ p ∉ G ∧ (G \ Y) ∩ B ⊆ P ∧ (G \ Y) \ B ⊆ Q)).card) + (A.filter (fun P => P ⊆ P₀)).card * (D.filter (fun Q => Q ∩ C = ∅)).card ≤ A.card * D.card := by
    let F : Finset α → Finset (Finset α) := fun P =>
      D.filter (fun Q => ∃ G ∈ S, s ∈ G ∧ p ∉ G ∧ (G \ Y) ∩ B ⊆ P ∧ (G \ Y) \ B ⊆ Q)
    let E := D.filter (fun Q => Q ∩ C = ∅)
    have hF : ∀ P : Finset α, F P ⊆ D := by
      intro P Q hQ
      exact (Finset.mem_filter.mp hQ).1
    have hE : E ⊆ D := by
      intro Q hQ
      exact (Finset.mem_filter.mp hQ).1
    have hpair : ∀ P : Finset α, P ⊆ P₀ → (F P).card + E.card ≤ D.card := by
      intro P hP
      have hd : Disjoint (F P) E := by
        apply Finset.disjoint_left.mpr
        intro Q hQ hQE
        obtain ⟨_, G, hG, hs, hp, hL, hR⟩ := Finset.mem_filter.mp hQ
        obtain ⟨x, hx⟩ := hcut G hG hs hp (fun _ ht => hP (hL ht))
        obtain ⟨hxR, hxC⟩ := Finset.mem_inter.mp hx
        have hxQ : x ∈ Q ∩ C := Finset.mem_inter.mpr ⟨hR hxR, hxC⟩
        have heq : Q ∩ C = ∅ := (Finset.mem_filter.mp hQE).2
        rw [heq] at hxQ
        exact Finset.notMem_empty x hxQ
      rw [← Finset.card_union_of_disjoint hd]
      apply Finset.card_le_card
      intro Q hQ
      rcases Finset.mem_union.mp hQ with h | h
      · exact hF P h
      · exact hE h
    have hsum : ∀ I : Finset (Finset α),
        (∑ P ∈ I, (F P).card) + (I.filter (fun P => P ⊆ P₀)).card * E.card ≤
          I.card * D.card := by
      intro I
      induction I using Finset.induction_on with
      | empty => simp
      | insert P I hP ih =>
        rw [Finset.sum_insert hP, Finset.card_insert_of_notMem hP,
          Nat.add_mul, one_mul]
        by_cases hPP : P ⊆ P₀
        · have hn : P ∉ I.filter (fun R => R ⊆ P₀) := by
            intro h
            exact hP (Finset.mem_filter.mp h).1
          rw [Finset.filter_insert, if_pos hPP, Finset.card_insert_of_notMem hn,
            Nat.add_mul, one_mul]
          have hb := hpair P hPP
          omega
        · rw [Finset.filter_insert, if_neg hPP]
          have hb : (F P).card ≤ D.card := Finset.card_le_card (hF P)
          omega
    exact hsum A

theorem minimum_escape_cover_blocks_all_smaller_residuals (R : Finset (Finset α)) (W N : Finset α) (hcover : ∀ x ∈ N, ∃ G ∈ R, x ∈ G) : ∃ D ⊆ R, N ⊆ D.biUnion id ∧ (∀ G ∈ D, ∃ x ∈ N, x ∈ G ∧ ∀ K ∈ D, x ∈ K → K = G) ∧ (∀ E ⊆ R, N ⊆ E.biUnion id → (D.biUnion id \ W).card ≤ (E.biUnion id \ W).card) ∧ ∀ Q : Finset α, Q.card < (D.biUnion id \ W).card → ∃ x ∈ N, ∀ G ∈ R, x ∈ G → ¬ G \ W ⊆ Q := by
    classical
    have hleast : ∀ (P : Finset (Finset α) → Prop) (f : Finset (Finset α) → ℕ), ∀ n : ℕ, (∃ A, P A ∧ f A ≤ n) → ∃ A, P A ∧ ∀ E, P E → f A ≤ f E := by
      intro P f n
      induction n with
      | zero =>
        intro hex
        obtain ⟨A, hA, hle⟩ := hex
        refine ⟨A, hA, ?_⟩
        intro E hE
        omega
      | succ n ih =>
        intro hex
        by_cases h : ∃ A, P A ∧ f A ≤ n
        · exact ih h
        · obtain ⟨A, hA, hle⟩ := hex
          refine ⟨A, hA, ?_⟩
          intro E hE
          have hn : ¬ f E ≤ n := by
            intro he
            exact h ⟨E, hE, he⟩
          omega
    let P : Finset (Finset α) → Prop := fun E => E ⊆ R ∧ N ⊆ E.biUnion id
    let cost : Finset (Finset α) → ℕ := fun E => (E.biUnion id \ W).card
    have hPR : P R := by
      refine ⟨fun _ h => h, ?_⟩
      intro x hx
      obtain ⟨G, hGR, hxG⟩ := hcover x hx
      exact Finset.mem_biUnion.mpr ⟨G, hGR, hxG⟩
    obtain ⟨A, hPA, hAmin⟩ := hleast P cost (cost R) ⟨R, hPR, Nat.le_refl _⟩
    let M : Finset (Finset α) → Prop := fun E => P E ∧ cost E ≤ cost A
    have hMA : M A := ⟨hPA, Nat.le_refl _⟩
    obtain ⟨D, hMD, hDmin⟩ := hleast M (fun E => E.card) A.card ⟨A, hMA, Nat.le_refl _⟩
    have hDR : D ⊆ R := hMD.1.1
    have hND : N ⊆ D.biUnion id := hMD.1.2
    have hbest : ∀ E ⊆ R, N ⊆ E.biUnion id → cost D ≤ cost E := by
      intro E hER hNE
      exact Nat.le_trans hMD.2 (hAmin E ⟨hER, hNE⟩)
    refine ⟨D, hDR, hND, ?_, hbest, ?_⟩
    · intro G hGD
      by_contra hno
      have hcov : N ⊆ (D.erase G).biUnion id := by
        intro x hx
        by_contra hmiss
        have honly : ∀ K ∈ D, x ∈ K → K = G := by
          intro K hKD hxK
          by_contra hne
          exact hmiss (Finset.mem_biUnion.mpr ⟨K, Finset.mem_erase.mpr ⟨hne, hKD⟩, hxK⟩)
        obtain ⟨K, hKD, hxK⟩ := Finset.mem_biUnion.mp (hND hx)
        have hxG : x ∈ G := by
          rw [← honly K hKD hxK]
          exact hxK
        exact hno ⟨x, hx, hxG, honly⟩
      have hsub : D.erase G ⊆ R := by
        intro K hK
        exact hDR (Finset.mem_erase.mp hK).2
      have hunion : (D.erase G).biUnion id ⊆ D.biUnion id := by
        intro x hx
        obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hx
        exact Finset.mem_biUnion.mpr ⟨K, (Finset.mem_erase.mp hK).2, hxK⟩
      have hcost : cost (D.erase G) ≤ cost D := by
        apply Finset.card_le_card
        exact Finset.sdiff_subset_sdiff hunion (fun _ h => h)
      have herase : M (D.erase G) := ⟨⟨hsub, hcov⟩, Nat.le_trans hcost hMD.2⟩
      have hle : D.card ≤ (D.erase G).card := hDmin (D.erase G) herase
      have hlt : (D.erase G).card < D.card := Finset.card_erase_lt_of_mem hGD
      omega
    · intro Q hQ
      by_contra hnone
      let E := R.filter (fun G => G \ W ⊆ Q)
      have hER : E ⊆ R := by
        intro G hG
        exact (Finset.mem_filter.mp hG).1
      have hNE : N ⊆ E.biUnion id := by
        intro x hx
        by_contra hmiss
        apply hnone
        refine ⟨x, hx, ?_⟩
        intro G hGR hxG hfit
        exact hmiss (Finset.mem_biUnion.mpr ⟨G, Finset.mem_filter.mpr ⟨hGR, hfit⟩, hxG⟩)
      have hescape : E.biUnion id \ W ⊆ Q := by
        intro x hx
        obtain ⟨hxE, hxW⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨G, hGE, hxG⟩ := Finset.mem_biUnion.mp hxE
        have hfit : G \ W ⊆ Q := (Finset.mem_filter.mp hGE).2
        exact hfit (Finset.mem_sdiff.mpr ⟨hxG, hxW⟩)
      have hle : (D.biUnion id \ W).card ≤ Q.card :=
        Nat.le_trans (hbest E hER hNE) (Finset.card_le_card hescape)
      omega

theorem minimal_activated_right_projection_forces_common_retained_bridge (S I D : Finset (Finset α)) (Y B Q : Finset α) (p r : α) (hD : ∀ W, W ∈ D ↔ (∃ E ⊆ I, (E.biUnion id \ Y) \ B = W) ∧ ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ W) (hQ : Q ∈ D) (hmin : ∀ W ∈ D, W ⊆ Q → Q ⊆ W) : ∀ K ∈ S, r ∈ K → p ∉ K → K \ Y ⊆ Q → ∀ x ∈ Q, ∃ P ∈ I, x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q ∧ (((P \ Y) \ B) ∩ (K \ Y)).Nonempty := by
    intro K hKS hr hp hKQ x hx
    obtain ⟨⟨E, hEI, hEQ⟩, _⟩ := (hD Q).mp hQ
    have hmem : ∀ (R : Finset (Finset α)) (t : α),
        t ∈ (R.biUnion id \ Y) \ B ↔ ∃ P ∈ R, t ∈ (P \ Y) \ B := by
      intro R t
      constructor
      · intro ht
        obtain ⟨htY, htB⟩ := Finset.mem_sdiff.mp ht
        obtain ⟨htR, hnY⟩ := Finset.mem_sdiff.mp htY
        obtain ⟨P, hPR, htP⟩ := Finset.mem_biUnion.mp htR
        exact ⟨P, hPR, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨htP, hnY⟩, htB⟩⟩
      · rintro ⟨P, hPR, ht⟩
        obtain ⟨htY, htB⟩ := Finset.mem_sdiff.mp ht
        obtain ⟨htP, hnY⟩ := Finset.mem_sdiff.mp htY
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨P, hPR, htP⟩, hnY⟩, htB⟩
    have hE : ∀ t : α, t ∈ Q ↔ ∃ P ∈ E, t ∈ (P \ Y) \ B := by
      intro t
      rw [← hEQ]
      exact hmem E t
    let F := E.filter (fun P => (((P \ Y) \ B) ∩ (K \ Y)).Nonempty)
    let W := (F.biUnion id \ Y) \ B
    have hFE : F ⊆ E := Finset.filter_subset _ E
    have hWQ : W ⊆ Q := by
      intro t ht
      obtain ⟨P, hPF, htP⟩ := (hmem F t).mp ht
      exact (hE t).mpr ⟨P, hFE hPF, htP⟩
    have hKW : K \ Y ⊆ W := by
      intro t ht
      obtain ⟨P, hPE, htP⟩ := (hE t).mp (hKQ ht)
      have hPF : P ∈ F := by
        apply Finset.mem_filter.mpr
        exact ⟨hPE, t, Finset.mem_inter.mpr ⟨htP, ht⟩⟩
      exact (hmem F t).mpr ⟨P, hPF, htP⟩
    have hWD : W ∈ D := by
      apply (hD W).mpr
      exact ⟨⟨F, fun _ h => hEI (hFE h), rfl⟩, K, hKS, hr, hp, hKW⟩
    have hxW : x ∈ W := hmin W hWD hWQ hx
    obtain ⟨P, hPF, hxP⟩ := (hmem F x).mp hxW
    obtain ⟨hPE, hhit⟩ := Finset.mem_filter.mp hPF
    refine ⟨P, hEI hPE, hxP, ?_, hhit⟩
    intro t ht
    exact (hE t).mpr ⟨P, hPE, ht⟩

theorem separated_opposite_demands_admit_strictly_smaller_realized_activation (S I R : Finset (Finset α)) (T W N : Finset α) (a b r s : α) (hR : R ⊆ S) (hI : I ⊆ S) (hs : s ∈ N) (hr : r ∈ N) (hcover : ∀ x ∈ N, ∃ G ∈ R, x ∈ G ∧ G \ W ⊆ I.biUnion id \ W) (hoff : (I.biUnion id \ W) ∩ T = ∅) (hneutral : ∀ J ∈ I, a ∉ J ∨ b ∉ J) (hleft : ∀ G ∈ R, r ∈ G → a ∈ G ∧ b ∉ G) (hright : ∀ G ∈ R, s ∈ G → b ∈ G ∧ a ∉ G ∧ (G \ W).Nonempty) (hsep : ∀ G ∈ S, ∀ K ∈ S, a ∈ G → b ∉ G → b ∈ K → a ∉ K → ¬ Relation.ReflTransGen (fun V Z : Finset α => V ∈ S ∧ Z ∈ S ∧ ((V ∩ Z) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ Z ∨ b ∉ Z)) G K) : ∃ E ⊆ I, (∃ G ∈ R, r ∈ G ∧ G \ W ⊆ E.biUnion id \ W) ∧ (∀ K ∈ R, s ∈ K → ¬ K \ W ⊆ E.biUnion id \ W) ∧ E.biUnion id \ W ⊂ I.biUnion id \ W := by
    classical
    obtain ⟨G, hGR, hrG, hGI⟩ := hcover r hr
    obtain ⟨haG, hbG⟩ := hleft G hGR hrG
    let E := I.filter (fun J => ((G \ W) ∩ J).Nonempty)
    have hEI : E ⊆ I := by
      intro J hJ
      exact (Finset.mem_filter.mp hJ).1
    have hsub : E.biUnion id \ W ⊆ I.biUnion id \ W := by
      intro x hx
      obtain ⟨hxE, hxW⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨J, hJE, hxJ⟩ := Finset.mem_biUnion.mp hxE
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨J, hEI hJE, hxJ⟩, hxW⟩
    have hGE : G \ W ⊆ E.biUnion id \ W := by
      intro x hx
      obtain ⟨hxI, hxW⟩ := Finset.mem_sdiff.mp (hGI hx)
      obtain ⟨J, hJI, hxJ⟩ := Finset.mem_biUnion.mp hxI
      have hJE : J ∈ E := by
        exact Finset.mem_filter.mpr ⟨hJI, x, Finset.mem_inter.mpr ⟨hx, hxJ⟩⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨J, hJE, hxJ⟩, hxW⟩
    have hnotT : ∀ x ∈ I.biUnion id \ W, x ∉ T := by
      intro x hx hxT
      have h : x ∈ (I.biUnion id \ W) ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
      rw [hoff] at h
      simp at h
    have hblock : ∀ K ∈ R, s ∈ K → ¬ K \ W ⊆ E.biUnion id \ W := by
      intro K hKR hsK hKE
      obtain ⟨hbK, haK, hneK⟩ := hright K hKR hsK
      obtain ⟨y, hy⟩ := hneK
      have hyT : y ∉ T := hnotT y (hsub (hKE hy))
      obtain ⟨J, hJE, hyJ⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hKE hy)).1
      obtain ⟨hJI, hmeet⟩ := Finset.mem_filter.mp hJE
      obtain ⟨x, hx⟩ := hmeet
      obtain ⟨hxGW, hxJ⟩ := Finset.mem_inter.mp hx
      have hxT : x ∉ T := hnotT x (hGI hxGW)
      have hxG : x ∈ G := (Finset.mem_sdiff.mp hxGW).1
      have hyK : y ∈ K := (Finset.mem_sdiff.mp hy).1
      have hJS : J ∈ S := hI hJI
      have hJn : a ∉ J ∨ b ∉ J := hneutral J hJI
      apply hsep G (hR hGR) K (hR hKR) haG hbG hbK haK
      refine Relation.ReflTransGen.tail (b := J) ?_ ?_
      · apply Relation.ReflTransGen.single
        exact ⟨hR hGR, hJS, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxG, hxJ⟩, hxT⟩⟩, Or.inr hbG, hJn⟩
      · exact ⟨hJS, hR hKR, ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hyJ, hyK⟩, hyT⟩⟩, hJn, Or.inl haK⟩
    refine ⟨E, hEI, ⟨G, hGR, hrG, hGE⟩, hblock, ?_⟩
    obtain ⟨K, hKR, hsK, hKI⟩ := hcover s hs
    refine ⟨hsub, ?_⟩
    intro hrev
    exact hblock K hKR hsK (fun _ hx => hrev (hKI hx))

theorem opposite_third_escape_forces_joint_label_retained_bridges (S I D : Finset (Finset α)) (T Y B Q : Finset α) (a b p r s : α) (hI : I ⊆ S) (hD : ∀ W, W ∈ D ↔ (∃ E ⊆ I, (E.biUnion id \ Y) \ B = W) ∧ ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ W) (hQ : Q ∈ D) (hmin : ∀ W ∈ D, W ⊆ Q → Q ⊆ W) (hoff : Q ∩ T = ∅) (hsep : ∀ G ∈ S, ∀ K ∈ S, a ∈ G → b ∉ G → b ∈ K → a ∉ K → ¬ Relation.ReflTransGen (fun V Z : Finset α => V ∈ S ∧ Z ∈ S ∧ ((V ∩ Z) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ Z ∨ b ∉ Z)) G K) : ∀ K ∈ S, r ∈ K → p ∉ K → K \ Y ⊆ Q → b ∈ K → a ∉ K → ∀ G ∈ S, s ∈ G → p ∉ G → a ∈ G → b ∉ G → (G \ Y) \ B ⊆ Q → ∀ x ∈ (G \ Y) \ B, ∃ P ∈ I, a ∈ P ∧ b ∈ P ∧ x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q ∧ (((P \ Y) \ B) ∩ (K \ Y)).Nonempty := by
    intro K hKS hrK hpK hKQ hbK haK G hGS hsG hpG haG hbG hGQ x hx
    obtain ⟨P, hPI, hxP, hPQ, hhit⟩ :=
      minimal_activated_right_projection_forces_common_retained_bridge
        S I D Y B Q p r hD hQ hmin K hKS hrK hpK hKQ x (hGQ hx)
    have hPS : P ∈ S := hI hPI
    have hout : ∀ t ∈ Q, t ∉ T := by
      intro t ht htT
      have ht' : t ∈ Q ∩ T := Finset.mem_inter.mpr ⟨ht, htT⟩
      rw [hoff] at ht'
      exact Finset.notMem_empty t ht'
    have hxG : x ∈ G := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
    have hxP' : x ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxP).1).1
    have hGP : ((G ∩ P) \ T).Nonempty := by
      exact ⟨x, Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨hxG, hxP'⟩, hout x (hGQ hx)⟩⟩
    have hPK : ((P ∩ K) \ T).Nonempty := by
      obtain ⟨y, hy⟩ := hhit
      obtain ⟨hyP, hyK⟩ := Finset.mem_inter.mp hy
      have hyP' : y ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyP).1).1
      have hyK' : y ∈ K := (Finset.mem_sdiff.mp hyK).1
      exact ⟨y, Finset.mem_sdiff.mpr
        ⟨Finset.mem_inter.mpr ⟨hyP', hyK'⟩, hout y (hKQ hyK)⟩⟩
    have hnotneutral : ¬ (a ∉ P ∨ b ∉ P) := by
      intro hn
      apply hsep G hGS K hKS haG hbG hbK haK
      have hpath : Relation.ReflTransGen
          (fun V Z : Finset α => V ∈ S ∧ Z ∈ S ∧ ((V ∩ Z) \ T).Nonempty ∧
            (a ∉ V ∨ b ∉ V) ∧ (a ∉ Z ∨ b ∉ Z)) G P := by
        exact Relation.ReflTransGen.single ⟨hGS, hPS, hGP, Or.inr hbG, hn⟩
      exact Relation.ReflTransGen.tail hpath ⟨hPS, hKS, hPK, hn, Or.inl haK⟩
    have haP : a ∈ P := by
      by_contra ha
      exact hnotneutral (Or.inl ha)
    have hbP : b ∈ P := by
      by_contra hb
      exact hnotneutral (Or.inr hb)
    exact ⟨P, hPI, haP, hbP, hxP, hPQ, hhit⟩

theorem minimal_prescribed_projection_forces_joint_support_per_opposite_point (S I : Finset (Finset α)) (T Y B Q K G : Finset α) (a b : α) (hI : I ⊆ S) (hK : K ∈ S) (hG : G ∈ S) (hKa : a ∈ K) (hKb : b ∉ K) (hGb : b ∈ G) (hGa : a ∉ G) (hreal : ∃ E ⊆ I, (E.biUnion id \ Y) \ B = Q) (hfit : (K \ Y) \ B ⊆ Q) (hopp : (G \ Y) \ B ⊆ Q) (hoff : Q ∩ T = ∅) (hmin : ∀ E ⊆ I, (K \ Y) \ B ⊆ (E.biUnion id \ Y) \ B → (E.biUnion id \ Y) \ B ⊆ Q → Q ⊆ (E.biUnion id \ Y) \ B) (hsep : ∀ U ∈ S, ∀ V ∈ S, a ∈ U → b ∉ U → b ∈ V → a ∉ V → ¬ Relation.ReflTransGen (fun P R : Finset α => P ∈ S ∧ R ∈ S ∧ ((P ∩ R) \ T).Nonempty ∧ (a ∉ P ∨ b ∉ P) ∧ (a ∉ R ∨ b ∉ R)) U V) : ∀ y ∈ (G \ Y) \ B, ∃ x ∈ (K \ Y) \ B, (∃ P ∈ I, x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q) ∧ ∀ P ∈ I, x ∈ (P \ Y) \ B → (P \ Y) \ B ⊆ Q → y ∈ (P \ Y) \ B ∧ a ∈ P ∧ b ∈ P := by
    classical
    intro y hy
    have hyQ : y ∈ Q := hopp hy
    obtain ⟨hyGY, hyB⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hyG, hyY⟩ := Finset.mem_sdiff.mp hyGY
    let D := I.filter (fun P => (P \ Y) \ B ⊆ Q ∧ y ∉ P)
    have hDI : D ⊆ I := by
      intro P hP
      exact (Finset.mem_filter.mp hP).1
    have hDQ : (D.biUnion id \ Y) \ B ⊆ Q := by
      intro z hz
      obtain ⟨hzDY, hzB⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hzD, hzY⟩ := Finset.mem_sdiff.mp hzDY
      obtain ⟨P, hPD, hzP⟩ := Finset.mem_biUnion.mp hzD
      have hPQ : (P \ Y) \ B ⊆ Q := (Finset.mem_filter.mp hPD).2.1
      exact hPQ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzP, hzY⟩, hzB⟩)
    have hmiss : ¬ (K \ Y) \ B ⊆ (D.biUnion id \ Y) \ B := by
      intro hcover
      have hyD := hmin D hDI hcover hDQ hyQ
      obtain ⟨hyDY, _⟩ := Finset.mem_sdiff.mp hyD
      obtain ⟨hyU, _⟩ := Finset.mem_sdiff.mp hyDY
      obtain ⟨P, hPD, hyP⟩ := Finset.mem_biUnion.mp hyU
      exact (Finset.mem_filter.mp hPD).2.2 hyP
    have hex : ∃ x ∈ (K \ Y) \ B, x ∉ (D.biUnion id \ Y) \ B := by
      by_contra hn
      apply hmiss
      intro x hx
      by_contra hxD
      exact hn ⟨x, hx, hxD⟩
    obtain ⟨x, hx, hxD⟩ := hex
    have hxQ : x ∈ Q := hfit hx
    obtain ⟨hxKY, hxB⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hxK, hxY⟩ := Finset.mem_sdiff.mp hxKY
    have hnotT : ∀ z ∈ Q, z ∉ T := by
      intro z hz hzT
      have hzQT : z ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hz, hzT⟩
      rw [hoff] at hzQT
      simp at hzQT
    have hxT : x ∉ T := hnotT x hxQ
    have hyT : y ∉ T := hnotT y hyQ
    refine ⟨x, hx, ?_, ?_⟩
    · obtain ⟨E, hEI, hEQ⟩ := hreal
      have hxE : x ∈ (E.biUnion id \ Y) \ B := by
        rw [hEQ]
        exact hxQ
      obtain ⟨hxEY, _⟩ := Finset.mem_sdiff.mp hxE
      obtain ⟨hxU, _⟩ := Finset.mem_sdiff.mp hxEY
      obtain ⟨P, hPE, hxP⟩ := Finset.mem_biUnion.mp hxU
      refine ⟨P, hEI hPE, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxP, hxY⟩, hxB⟩, ?_⟩
      intro z hz
      obtain ⟨hzPY, hzB⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hzP, hzY⟩ := Finset.mem_sdiff.mp hzPY
      rw [← hEQ]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hPE, hzP⟩, hzY⟩, hzB⟩
    · intro P hPI hxProj hPQ
      have hxP : x ∈ P := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxProj).1).1
      have hyP : y ∈ P := by
        by_contra hn
        have hPD : P ∈ D := Finset.mem_filter.mpr ⟨hPI, hPQ, hn⟩
        apply hxD
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hPD, hxP⟩, hxY⟩, hxB⟩
      have hPS : P ∈ S := hI hPI
      have hjoint : ¬ (a ∉ P ∨ b ∉ P) := by
        intro hn
        apply hsep K hK G hG hKa hKb hGb hGa
        refine Relation.ReflTransGen.tail (b := P) ?_ ?_
        · apply Relation.ReflTransGen.single
          exact ⟨hK, hPS, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxK, hxP⟩, hxT⟩⟩, Or.inr hKb, hn⟩
        · exact ⟨hPS, hG, ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hyP, hyG⟩, hyT⟩⟩, hn, Or.inl hGa⟩
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hyP, hyY⟩, hyB⟩, ?_, ?_⟩
      · by_contra ha
        exact hjoint (Or.inl ha)
      · by_contra hb
        exact hjoint (Or.inr hb)

theorem neutral_realized_minimal_activations_jointly_block_opposite_escapes (S I D E : Finset (Finset α)) (T Y B : Finset α) (a b p r : α) (hI : I ⊆ S) (hD : ∀ W, W ∈ D ↔ (∃ F ⊆ I, (F.biUnion id \ Y) \ B = W) ∧ ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ W) (hE : E ⊆ D) (hmin : ∀ Q ∈ E, ∀ W ∈ D, W ⊆ Q → Q ⊆ W) (hoff : ∀ Q ∈ E, Q ∩ T = ∅) (hneutral : ∀ Q ∈ E, ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ Q ∧ b ∈ K ∧ a ∉ K ∧ ∀ x ∈ K \ Y, ∃ J ∈ I, x ∈ (J \ Y) \ B ∧ (J \ Y) \ B ⊆ Q ∧ (a ∉ J ∨ b ∉ J)) (hsep : ∀ G ∈ S, ∀ K ∈ S, a ∈ G → b ∉ G → b ∈ K → a ∉ K → ¬ Relation.ReflTransGen (fun V Z : Finset α => V ∈ S ∧ Z ∈ S ∧ ((V ∩ Z) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ Z ∨ b ∉ Z)) G K) : ∀ G ∈ S, a ∈ G → b ∉ G → ((G \ Y) \ B) ∩ E.biUnion id = ∅ := by
    classical
    intro G hGS haG hbG
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyG, hyE⟩ := Finset.mem_inter.mp hy
    obtain ⟨Q, hQE, hyQ⟩ := Finset.mem_biUnion.mp hyE
    change y ∈ Q at hyQ
    obtain ⟨K, hKS, hrK, hpK, hKQ, hbK, haK, hcover⟩ := hneutral Q hQE
    let F := I.filter (fun J => (J \ Y) \ B ⊆ Q ∧ (a ∉ J ∨ b ∉ J) ∧ (((J \ Y) \ B) ∩ (K \ Y)).Nonempty)
    let W := (F.biUnion id \ Y) \ B
    have hFI : F ⊆ I := Finset.filter_subset _ _
    have hWQ : W ⊆ Q := by
      intro x hx
      obtain ⟨hxFY, hxB⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hxF, hxY⟩ := Finset.mem_sdiff.mp hxFY
      obtain ⟨J, hJF, hxJ⟩ := Finset.mem_biUnion.mp hxF
      change x ∈ J at hxJ
      have hJQ := (Finset.mem_filter.mp hJF).2.1
      exact hJQ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxJ, hxY⟩, hxB⟩)
    have hKW : K \ Y ⊆ W := by
      intro x hxK
      obtain ⟨J, hJI, hxJ, hJQ, hnJ⟩ := hcover x hxK
      have hJF : J ∈ F := by
        exact Finset.mem_filter.mpr ⟨hJI, hJQ, hnJ, x, Finset.mem_inter.mpr ⟨hxJ, hxK⟩⟩
      obtain ⟨hxJY, hxB⟩ := Finset.mem_sdiff.mp hxJ
      obtain ⟨hxJ', hxY⟩ := Finset.mem_sdiff.mp hxJY
      have hxF : x ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨J, hJF, hxJ'⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxF, hxY⟩, hxB⟩
    have hWD : W ∈ D := by
      apply (hD W).mpr
      exact ⟨⟨F, hFI, rfl⟩, K, hKS, hrK, hpK, hKW⟩
    have hyW : y ∈ W := hmin Q hQE W hWD hWQ hyQ
    have hyF := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyW).1).1
    obtain ⟨J, hJF, hyJ⟩ := Finset.mem_biUnion.mp hyF
    change y ∈ J at hyJ
    obtain ⟨hJI, hJQ, hnJ, hhit⟩ := Finset.mem_filter.mp hJF
    have hJS : J ∈ S := hI hJI
    have hout : ∀ t ∈ Q, t ∉ T := by
      intro t ht htT
      have ht' : t ∈ Q ∩ T := Finset.mem_inter.mpr ⟨ht, htT⟩
      rw [hoff Q hQE] at ht'
      exact Finset.notMem_empty t ht'
    have hyG' : y ∈ G := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyG).1).1
    have hGJ : ((G ∩ J) \ T).Nonempty := by
      exact ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hyG', hyJ⟩, hout y hyQ⟩⟩
    have hJK : ((J ∩ K) \ T).Nonempty := by
      obtain ⟨x, hx⟩ := hhit
      obtain ⟨hxJ, hxK⟩ := Finset.mem_inter.mp hx
      have hxJ' : x ∈ J := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxJ).1).1
      have hxK' : x ∈ K := (Finset.mem_sdiff.mp hxK).1
      exact ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxJ', hxK'⟩, hout x (hKQ hxK)⟩⟩
    apply hsep G hGS K hKS haG hbG hbK haK
    have hpath : Relation.ReflTransGen
        (fun V Z : Finset α => V ∈ S ∧ Z ∈ S ∧ ((V ∩ Z) \ T).Nonempty ∧
          (a ∉ V ∨ b ∉ V) ∧ (a ∉ Z ∨ b ∉ Z)) G J := by
      exact Relation.ReflTransGen.single ⟨hGS, hJS, hGJ, Or.inr hbG, hnJ⟩
    exact Relation.ReflTransGen.tail hpath ⟨hJS, hKS, hJK, hnJ, Or.inl haK⟩

theorem colliding_nonjoint_rows_force_incompatible_joint_supports (I : Finset (Finset α)) (Y B K Q R C : Finset α) (a b : α) (hQ : ∃ E ⊆ I, (E.biUnion id \ Y) \ B = Q) (hR : ∃ E ⊆ I, (E.biUnion id \ Y) \ B = R) (hKQ : (K \ Y) \ B ⊆ Q) (hKR : (K \ Y) \ B ⊆ R) (hmin : ∀ E ⊆ I, (K \ Y) \ B ⊆ (E.biUnion id \ Y) \ B → (E.biUnion id \ Y) \ B ⊆ Q → Q ⊆ (E.biUnion id \ Y) \ B) (hCQ : ∀ x, x ∈ C ↔ ∃ P ∈ I, (a ∉ P ∨ b ∉ P) ∧ x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q) (hCR : ∀ x, x ∈ C ↔ ∃ P ∈ I, (a ∉ P ∨ b ∉ P) ∧ x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ R) : ∀ y ∈ Q \ R, ∃ x ∈ ((K \ Y) \ B) \ C, (∃ P ∈ I, x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q) ∧ (∃ P ∈ I, x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ R) ∧ (∀ P ∈ I, x ∈ (P \ Y) \ B → (P \ Y) \ B ⊆ Q → a ∈ P ∧ b ∈ P ∧ y ∈ (P \ Y) \ B) ∧ ∀ P ∈ I, x ∈ (P \ Y) \ B → (P \ Y) \ B ⊆ R → a ∈ P ∧ b ∈ P ∧ (((P \ Y) \ B) \ Q).Nonempty := by
    classical
    intro y hy
    obtain ⟨hyQ, hyR⟩ := Finset.mem_sdiff.mp hy
    have hmem : ∀ (E : Finset (Finset α)) (z : α), z ∈ (E.biUnion id \ Y) \ B ↔ ∃ P ∈ E, z ∈ (P \ Y) \ B := by
      intro E z
      constructor
      · intro hz
        obtain ⟨hzEY, hzB⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨hzE, hzY⟩ := Finset.mem_sdiff.mp hzEY
        obtain ⟨P, hPE, hzP⟩ := Finset.mem_biUnion.mp hzE
        exact ⟨P, hPE, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzP, hzY⟩, hzB⟩⟩
      · rintro ⟨P, hPE, hz⟩
        obtain ⟨hzPY, hzB⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨hzP, hzY⟩ := Finset.mem_sdiff.mp hzPY
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hPE, hzP⟩, hzY⟩, hzB⟩
    let D := I.filter (fun P => (P \ Y) \ B ⊆ Q ∧ y ∉ (P \ Y) \ B)
    have hDI : D ⊆ I := by
      intro P hP
      exact (Finset.mem_filter.mp hP).1
    have hDQ : (D.biUnion id \ Y) \ B ⊆ Q := by
      intro z hz
      obtain ⟨P, hPD, hzP⟩ := (hmem D z).mp hz
      exact (Finset.mem_filter.mp hPD).2.1 hzP
    have hmiss : ¬ (K \ Y) \ B ⊆ (D.biUnion id \ Y) \ B := by
      intro hcover
      have hyD := hmin D hDI hcover hDQ hyQ
      obtain ⟨P, hPD, hyP⟩ := (hmem D y).mp hyD
      exact (Finset.mem_filter.mp hPD).2.2 hyP
    obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr hmiss
    obtain ⟨hxK, hxD⟩ := Finset.mem_sdiff.mp hx
    have hforce : ∀ P ∈ I, x ∈ (P \ Y) \ B → (P \ Y) \ B ⊆ Q → y ∈ (P \ Y) \ B := by
      intro P hPI hxP hPQ
      by_contra hyP
      have hPD : P ∈ D := Finset.mem_filter.mpr ⟨hPI, hPQ, hyP⟩
      exact hxD ((hmem D x).mpr ⟨P, hPD, hxP⟩)
    have hyC : y ∉ C := by
      intro hyC'
      obtain ⟨P, _, _, hyP, hPR⟩ := (hCR y).mp hyC'
      exact hyR (hPR hyP)
    have hxC : x ∉ C := by
      intro hxC'
      obtain ⟨P, hPI, hn, hxP, hPQ⟩ := (hCQ x).mp hxC'
      exact hyC ((hCQ y).mpr ⟨P, hPI, hn, hforce P hPI hxP hPQ, hPQ⟩)
    have hsupport : ∀ W : Finset α, (∃ E ⊆ I, (E.biUnion id \ Y) \ B = W) → x ∈ W → ∃ P ∈ I, x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ W := by
      intro W hW hxW
      obtain ⟨E, hEI, hEW⟩ := hW
      have hxE : x ∈ (E.biUnion id \ Y) \ B := by
        rw [hEW]
        exact hxW
      obtain ⟨P, hPE, hxP⟩ := (hmem E x).mp hxE
      refine ⟨P, hEI hPE, hxP, ?_⟩
      intro z hz
      rw [← hEW]
      exact (hmem E z).mpr ⟨P, hPE, hz⟩
    refine ⟨x, Finset.mem_sdiff.mpr ⟨hxK, hxC⟩, hsupport Q hQ (hKQ hxK), hsupport R hR (hKR hxK), ?_, ?_⟩
    · intro P hPI hxP hPQ
      refine ⟨?_, ?_, hforce P hPI hxP hPQ⟩
      · by_contra ha
        exact hxC ((hCQ x).mpr ⟨P, hPI, Or.inl ha, hxP, hPQ⟩)
      · by_contra hb
        exact hxC ((hCQ x).mpr ⟨P, hPI, Or.inr hb, hxP, hPQ⟩)
    · intro P hPI hxP hPR
      refine ⟨?_, ?_, ?_⟩
      · by_contra ha
        exact hxC ((hCR x).mpr ⟨P, hPI, Or.inl ha, hxP, hPR⟩)
      · by_contra hb
        exact hxC ((hCR x).mpr ⟨P, hPI, Or.inr hb, hxP, hPR⟩)
      · apply Finset.sdiff_nonempty.mpr
        intro hPQ
        exact hyR (hPR (hforce P hPI hxP hPQ))

theorem colliding_minimal_projections_force_joint_support_without_common_refinement (I : Finset (Finset α)) (Y B N Q R : Finset α) (a b : α) (hQ : ∃ E ⊆ I, (E.biUnion id \ Y) \ B = Q) (hR : ∃ E ⊆ I, (E.biUnion id \ Y) \ B = R) (hNQ : N ⊆ Q) (hNR : N ⊆ R) (hminQ : ∀ E ⊆ I, N ⊆ (E.biUnion id \ Y) \ B → (E.biUnion id \ Y) \ B ⊆ Q → Q ⊆ (E.biUnion id \ Y) \ B) (hne : ¬ Q ⊆ R) (hcommon : ∀ P ∈ I, a ∉ P ∨ b ∉ P → ((P \ Y) \ B ⊆ Q ↔ (P \ Y) \ B ⊆ R)) : ∃ x ∈ N, (∃ P ∈ I, x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q) ∧ (∃ K ∈ I, x ∈ (K \ Y) \ B ∧ (K \ Y) \ B ⊆ R) ∧ (∀ P ∈ I, x ∈ (P \ Y) \ B → ((P \ Y) \ B ⊆ Q ∨ (P \ Y) \ B ⊆ R) → a ∈ P ∧ b ∈ P) ∧ ∀ J ∈ I, x ∈ (J \ Y) \ B → ¬ (J \ Y) \ B ⊆ Q ∩ R := by
    classical
    let D := I.filter (fun J => (J \ Y) \ B ⊆ Q ∩ R)
    have hDI : D ⊆ I := Finset.filter_subset _ _
    have hsub : (D.biUnion id \ Y) \ B ⊆ Q ∩ R := by
      intro z hz
      obtain ⟨hzDY, hzB⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hzD, hzY⟩ := Finset.mem_sdiff.mp hzDY
      obtain ⟨J, hJD, hzJ⟩ := Finset.mem_biUnion.mp hzD
      change z ∈ J at hzJ
      have hJ := (Finset.mem_filter.mp hJD).2
      exact hJ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzJ, hzY⟩, hzB⟩)
    have hmiss : ∃ x ∈ N, x ∉ (D.biUnion id \ Y) \ B := by
      by_contra h
      have hcov : N ⊆ (D.biUnion id \ Y) \ B := by
        intro x hx
        by_contra hxD
        exact h ⟨x, hx, hxD⟩
      have hDQ : (D.biUnion id \ Y) \ B ⊆ Q := by
        intro z hz
        exact (Finset.mem_inter.mp (hsub hz)).1
      have hQD := hminQ D hDI hcov hDQ
      apply hne
      intro z hz
      exact (Finset.mem_inter.mp (hsub (hQD hz))).2
    obtain ⟨x, hxN, hxD⟩ := hmiss
    have hno : ∀ J ∈ I, x ∈ (J \ Y) \ B → ¬ (J \ Y) \ B ⊆ Q ∩ R := by
      intro J hJI hxJ hfit
      have hJD : J ∈ D := Finset.mem_filter.mpr ⟨hJI, hfit⟩
      obtain ⟨hxJY, hxB⟩ := Finset.mem_sdiff.mp hxJ
      obtain ⟨hxJ', hxY⟩ := Finset.mem_sdiff.mp hxJY
      have hxU : x ∈ D.biUnion id := Finset.mem_biUnion.mpr ⟨J, hJD, hxJ'⟩
      exact hxD (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxU, hxY⟩, hxB⟩)
    have hsupp : ∀ W : Finset α, (∃ E ⊆ I, (E.biUnion id \ Y) \ B = W) →
        x ∈ W → ∃ P ∈ I, x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ W := by
      intro W hW hxW
      obtain ⟨E, hEI, he⟩ := hW
      rw [← he] at hxW ⊢
      obtain ⟨hxEY, hxB⟩ := Finset.mem_sdiff.mp hxW
      obtain ⟨hxE, hxY⟩ := Finset.mem_sdiff.mp hxEY
      obtain ⟨P, hPE, hxP⟩ := Finset.mem_biUnion.mp hxE
      change x ∈ P at hxP
      refine ⟨P, hEI hPE, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxP, hxY⟩, hxB⟩, ?_⟩
      intro z hz
      obtain ⟨hzPY, hzB⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hzP, hzY⟩ := Finset.mem_sdiff.mp hzPY
      have hzE : z ∈ E.biUnion id := Finset.mem_biUnion.mpr ⟨P, hPE, hzP⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzE, hzY⟩, hzB⟩
    refine ⟨x, hxN, hsupp Q hQ (hNQ hxN), hsupp R hR (hNR hxN), ?_, hno⟩
    intro P hPI hxP hfit
    have hn : ¬ (a ∉ P ∨ b ∉ P) := by
      intro hneutral
      have he := hcommon P hPI hneutral
      apply hno P hPI hxP
      rcases hfit with hPQ | hPR
      · exact Finset.subset_inter hPQ (he.mp hPQ)
      · exact Finset.subset_inter (he.mpr hPR) hPR
    constructor
    · by_contra ha
      exact hn (Or.inl ha)
    · by_contra hb
      exact hn (Or.inr hb)

theorem common_nonjoint_fiber_embeds_in_minimal_joint_escape_covers (I E H : Finset (Finset α)) (Y B K C : Finset α) (a b : α) (hH : ∀ W, W ∈ H ↔ ∃ F ⊆ I, (∀ P ∈ F, a ∈ P ∧ b ∈ P) ∧ ((F.biUnion id \ Y) \ B) \ C = W) (hreal : ∀ Q ∈ E, ∃ F ⊆ I, (F.biUnion id \ Y) \ B = Q) (hfit : ∀ Q ∈ E, (K \ Y) \ B ⊆ Q) (hmin : ∀ Q ∈ E, ∀ F ⊆ I, (K \ Y) \ B ⊆ (F.biUnion id \ Y) \ B → (F.biUnion id \ Y) \ B ⊆ Q → Q ⊆ (F.biUnion id \ Y) \ B) (hC : ∀ Q ∈ E, ∀ x, x ∈ C ↔ ∃ P ∈ I, (a ∉ P ∨ b ∉ P) ∧ x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q) : (∀ Q ∈ E, Q \ C ∈ H ∧ ∀ W ∈ H, ((K \ Y) \ B) \ C ⊆ W → W ⊆ Q \ C → Q \ C ⊆ W) ∧ E.card ≤ (H.filter (fun W => ((K \ Y) \ B) \ C ⊆ W ∧ ∀ V ∈ H, ((K \ Y) \ B) \ C ⊆ V → V ⊆ W → W ⊆ V)).card := by
    classical
    have hmem : ∀ (F : Finset (Finset α)) (x : α), x ∈ (F.biUnion id \ Y) \ B ↔ ∃ P ∈ F, x ∈ (P \ Y) \ B := by
      intro F x
      constructor
      · intro hx
        obtain ⟨hxFY, hxB⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hxF, hxY⟩ := Finset.mem_sdiff.mp hxFY
        obtain ⟨P, hPF, hxP⟩ := Finset.mem_biUnion.mp hxF
        exact ⟨P, hPF, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxP, hxY⟩, hxB⟩⟩
      · rintro ⟨P, hPF, hx⟩
        obtain ⟨hxPY, hxB⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hxP, hxY⟩ := Finset.mem_sdiff.mp hxPY
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hPF, hxP⟩, hxY⟩, hxB⟩
    have hCQ : ∀ Q ∈ E, C ⊆ Q := by
      intro Q hQ x hx
      obtain ⟨P, _, _, hxP, hPQ⟩ := (hC Q hQ x).mp hx
      exact hPQ hxP
    have hmain : ∀ Q ∈ E, Q \ C ∈ H ∧ ∀ W ∈ H, ((K \ Y) \ B) \ C ⊆ W → W ⊆ Q \ C → Q \ C ⊆ W := by
      intro Q hQ
      constructor
      · obtain ⟨F, hFI, hFQ⟩ := hreal Q hQ
        have hcompat : ∀ P ∈ F, (P \ Y) \ B ⊆ Q := by
          intro P hPF x hx
          rw [← hFQ]
          exact (hmem F x).mpr ⟨P, hPF, hx⟩
        let J := F.filter (fun P => a ∈ P ∧ b ∈ P)
        refine (hH (Q \ C)).mpr ⟨J, ?_, ?_, ?_⟩
        · intro P hPJ
          exact hFI (Finset.mem_filter.mp hPJ).1
        · intro P hPJ
          exact (Finset.mem_filter.mp hPJ).2
        · ext x
          constructor
          · intro hx
            obtain ⟨hxJ, hxC⟩ := Finset.mem_sdiff.mp hx
            obtain ⟨P, hPJ, hxP⟩ := (hmem J x).mp hxJ
            exact Finset.mem_sdiff.mpr ⟨hcompat P (Finset.mem_filter.mp hPJ).1 hxP, hxC⟩
          · intro hx
            obtain ⟨hxQ, hxC⟩ := Finset.mem_sdiff.mp hx
            rw [← hFQ] at hxQ
            obtain ⟨P, hPF, hxP⟩ := (hmem F x).mp hxQ
            have haP : a ∈ P := by
              by_contra ha
              exact hxC ((hC Q hQ x).mpr ⟨P, hFI hPF, Or.inl ha, hxP, hcompat P hPF⟩)
            have hbP : b ∈ P := by
              by_contra hb
              exact hxC ((hC Q hQ x).mpr ⟨P, hFI hPF, Or.inr hb, hxP, hcompat P hPF⟩)
            have hPJ : P ∈ J := Finset.mem_filter.mpr ⟨hPF, haP, hbP⟩
            exact Finset.mem_sdiff.mpr ⟨(hmem J x).mpr ⟨P, hPJ, hxP⟩, hxC⟩
      · intro W hW hKW hWQ
        obtain ⟨F, hFI, _, hFW⟩ := (hH W).mp hW
        let D := I.filter (fun P => (P \ Y) \ B ⊆ C ∪ W)
        have hDI : D ⊆ I := Finset.filter_subset _ _
        have hD : (D.biUnion id \ Y) \ B = C ∪ W := by
          apply Finset.Subset.antisymm
          · intro x hx
            obtain ⟨P, hPD, hxP⟩ := (hmem D x).mp hx
            exact (Finset.mem_filter.mp hPD).2 hxP
          · apply Finset.union_subset
            · intro x hx
              obtain ⟨P, hPI, hn, hxP, hPQ⟩ := (hC Q hQ x).mp hx
              have hPD : P ∈ D := by
                refine Finset.mem_filter.mpr ⟨hPI, ?_⟩
                intro z hz
                exact Finset.mem_union.mpr (Or.inl ((hC Q hQ z).mpr ⟨P, hPI, hn, hz, hPQ⟩))
              exact (hmem D x).mpr ⟨P, hPD, hxP⟩
            · intro x hx
              rw [← hFW] at hx
              obtain ⟨hxF, _⟩ := Finset.mem_sdiff.mp hx
              obtain ⟨P, hPF, hxP⟩ := (hmem F x).mp hxF
              have hPD : P ∈ D := by
                refine Finset.mem_filter.mpr ⟨hFI hPF, ?_⟩
                intro z hz
                by_cases hzC : z ∈ C
                · exact Finset.mem_union.mpr (Or.inl hzC)
                · apply Finset.mem_union.mpr
                  right
                  rw [← hFW]
                  exact Finset.mem_sdiff.mpr ⟨(hmem F z).mpr ⟨P, hPF, hz⟩, hzC⟩
              exact (hmem D x).mpr ⟨P, hPD, hxP⟩
        have hcover : (K \ Y) \ B ⊆ (D.biUnion id \ Y) \ B := by
          rw [hD]
          intro x hx
          by_cases hxC : x ∈ C
          · exact Finset.mem_union.mpr (Or.inl hxC)
          · exact Finset.mem_union.mpr (Or.inr (hKW (Finset.mem_sdiff.mpr ⟨hx, hxC⟩)))
        have hsmall : (D.biUnion id \ Y) \ B ⊆ Q := by
          rw [hD]
          apply Finset.union_subset (hCQ Q hQ)
          intro x hx
          exact (Finset.mem_sdiff.mp (hWQ hx)).1
        have hlarge := hmin Q hQ D hDI hcover hsmall
        rw [hD] at hlarge
        intro x hx
        obtain ⟨hxQ, hxC⟩ := Finset.mem_sdiff.mp hx
        exact (Finset.mem_union.mp (hlarge hxQ)).resolve_left hxC
    refine ⟨hmain, ?_⟩
    apply Finset.card_le_card_of_injOn (fun Q : Finset α => Q \ C)
    · intro Q hQ
      refine Finset.mem_filter.mpr ⟨(hmain Q hQ).1, ?_, (hmain Q hQ).2⟩
      intro x hx
      obtain ⟨hxK, hxC⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨hfit Q hQ hxK, hxC⟩
    · intro Q hQ R hR heq
      change Q \ C = R \ C at heq
      apply Finset.Subset.antisymm
      · intro x hx
        by_cases hxC : x ∈ C
        · exact hCQ R hR hxC
        · have hxD : x ∈ Q \ C := Finset.mem_sdiff.mpr ⟨hx, hxC⟩
          rw [heq] at hxD
          exact (Finset.mem_sdiff.mp hxD).1
      · intro x hx
        by_cases hxC : x ∈ C
        · exact hCQ Q hQ hxC
        · have hxD : x ∈ R \ C := Finset.mem_sdiff.mpr ⟨hx, hxC⟩
          rw [← heq] at hxD
          exact (Finset.mem_sdiff.mp hxD).1

theorem neutral_minima_union_deducts_third_activation_lower_rectangle (S I A D E : Finset (Finset α)) (T Y B P₀ : Finset α) (a b p r s : α) (hI : I ⊆ S) (hD : ∀ W, W ∈ D ↔ (∃ F ⊆ I, (F.biUnion id \ Y) \ B = W) ∧ ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ W) (hE : E ⊆ D) (hmin : ∀ Q ∈ E, ∀ W ∈ D, W ⊆ Q → Q ⊆ W) (hoff : ∀ Q ∈ E, Q ∩ T = ∅) (hneutral : ∀ Q ∈ E, ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ Q ∧ b ∈ K ∧ a ∉ K ∧ ∀ x ∈ K \ Y, ∃ J ∈ I, x ∈ (J \ Y) \ B ∧ (J \ Y) \ B ⊆ Q ∧ (a ∉ J ∨ b ∉ J)) (hsep : ∀ G ∈ S, ∀ K ∈ S, a ∈ G → b ∉ G → b ∈ K → a ∉ K → ¬ Relation.ReflTransGen (fun V Z : Finset α => V ∈ S ∧ Z ∈ S ∧ ((V ∩ Z) \ T).Nonempty ∧ (a ∉ V ∨ b ∉ V) ∧ (a ∉ Z ∨ b ∉ Z)) G K) (hP₀ : P₀ ∈ A) (hthird : ∀ G ∈ S, s ∈ G → p ∉ G → (G \ Y) ∩ B ⊆ P₀ → a ∈ G ∧ b ∉ G ∧ ((G \ Y) \ B).Nonempty) : (∑ P ∈ A, (D.filter (fun Q => ∃ G ∈ S, s ∈ G ∧ p ∉ G ∧ (G \ Y) ∩ B ⊆ P ∧ (G \ Y) \ B ⊆ Q)).card) + (A.filter (fun P => P ⊆ P₀)).card * (D.filter (fun Q => Q ⊆ E.biUnion id)).card ≤ A.card * D.card := by
    classical
    let C := S.biUnion id \ E.biUnion id
    have hblock := neutral_realized_minimal_activations_jointly_block_opposite_escapes
      S I D E T Y B a b p r hI hD hE hmin hoff hneutral hsep
    have hcut : ∀ G ∈ S, s ∈ G → p ∉ G → (G \ Y) ∩ B ⊆ P₀ →
        (((G \ Y) \ B) ∩ C).Nonempty := by
      intro G hGS hsG hpG hfit
      obtain ⟨haG, hbG, x, hx⟩ := hthird G hGS hsG hpG hfit
      have hxG : x ∈ G := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
      have hxS : x ∈ S.biUnion id := Finset.mem_biUnion.mpr ⟨G, hGS, hxG⟩
      have hxU : x ∉ E.biUnion id := by
        intro hxE
        have hi : x ∈ ((G \ Y) \ B) ∩ E.biUnion id := Finset.mem_inter.mpr ⟨hx, hxE⟩
        rw [hblock G hGS haG hbG] at hi
        simp at hi
      have hxC : x ∈ C := Finset.mem_sdiff.mpr ⟨hxS, hxU⟩
      exact ⟨x, Finset.mem_inter.mpr ⟨hx, hxC⟩⟩
    have hbound := third_witness_transversal_excludes_activated_lower_rectangle
      S A D Y B P₀ C p s hP₀ hcut
    have hsub : D.filter (fun Q => Q ⊆ E.biUnion id) ⊆
        D.filter (fun Q => Q ∩ C = ∅) := by
      intro Q hQ
      obtain ⟨hQD, hQU⟩ := Finset.mem_filter.mp hQ
      refine Finset.mem_filter.mpr ⟨hQD, ?_⟩
      ext x
      constructor
      · intro hx
        obtain ⟨hxQ, hxC⟩ := Finset.mem_inter.mp hx
        exact False.elim ((Finset.mem_sdiff.mp hxC).2 (hQU hxQ))
      · intro hx
        simp at hx
    refine le_trans ?_ hbound
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card hsub)) _

theorem minimal_joint_residual_avoiding_lift_iff_demand_support (I : Finset (Finset α)) (Y B C N U W : Finset α) (a b : α) (hN : N ⊆ U) (hmin : ∀ F ⊆ I, (∀ P ∈ F, a ∈ P ∧ b ∈ P) → N ⊆ ((F.biUnion id \ Y) \ B) \ C → ((F.biUnion id \ Y) \ B) \ C ⊆ U → U ⊆ ((F.biUnion id \ Y) \ B) \ C) : (∃ F ⊆ I, (∀ P ∈ F, a ∈ P ∧ b ∈ P) ∧ ((F.biUnion id \ Y) \ B) \ C = U ∧ F.biUnion id ∩ W = ∅) ↔ ∀ x ∈ N, ∃ P ∈ I, a ∈ P ∧ b ∈ P ∧ x ∈ ((P \ Y) \ B) \ C ∧ ((P \ Y) \ B) \ C ⊆ U ∧ P ∩ W = ∅ := by
    classical
    have hmem : ∀ (F : Finset (Finset α)) (x : α), x ∈ ((F.biUnion id \ Y) \ B) \ C ↔ ∃ P ∈ F, x ∈ ((P \ Y) \ B) \ C := by
      intro F x
      constructor
      · intro hx
        obtain ⟨hxB, hxC⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hxY, hxb⟩ := Finset.mem_sdiff.mp hxB
        obtain ⟨hxF, hxy⟩ := Finset.mem_sdiff.mp hxY
        obtain ⟨P, hPF, hxP⟩ := Finset.mem_biUnion.mp hxF
        exact ⟨P, hPF, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxP, hxy⟩, hxb⟩, hxC⟩⟩
      · rintro ⟨P, hPF, hx⟩
        obtain ⟨hxB, hxC⟩ := Finset.mem_sdiff.mp hx
        obtain ⟨hxY, hxb⟩ := Finset.mem_sdiff.mp hxB
        obtain ⟨hxP, hxy⟩ := Finset.mem_sdiff.mp hxY
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hPF, hxP⟩, hxy⟩, hxb⟩, hxC⟩
    have hdisj : ∀ F : Finset (Finset α), F.biUnion id ∩ W = ∅ ↔ ∀ P ∈ F, P ∩ W = ∅ := by
      intro F
      constructor
      · intro hF P hPF
        ext x
        constructor
        · intro hx
          obtain ⟨hxP, hxW⟩ := Finset.mem_inter.mp hx
          have hxF : x ∈ F.biUnion id ∩ W := Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hPF, hxP⟩, hxW⟩
          rw [hF] at hxF
          exact hxF
        · intro hx
          exact (Finset.notMem_empty x hx).elim
      · intro hF
        ext x
        constructor
        · intro hx
          obtain ⟨hxF, hxW⟩ := Finset.mem_inter.mp hx
          obtain ⟨P, hPF, hxP⟩ := Finset.mem_biUnion.mp hxF
          have hxPW : x ∈ P ∩ W := Finset.mem_inter.mpr ⟨hxP, hxW⟩
          rw [hF P hPF] at hxPW
          exact hxPW
        · intro hx
          exact (Finset.notMem_empty x hx).elim
    constructor
    · rintro ⟨F, hFI, hjoint, hFU, hFW⟩ x hxN
      have hxU := hN hxN
      rw [← hFU] at hxU
      obtain ⟨P, hPF, hxP⟩ := (hmem F x).mp hxU
      refine ⟨P, hFI hPF, (hjoint P hPF).1, (hjoint P hPF).2, hxP, ?_, (hdisj F).mp hFW P hPF⟩
      intro y hy
      rw [← hFU]
      exact (hmem F y).mpr ⟨P, hPF, hy⟩
    · intro hsupport
      let F := I.filter (fun P => a ∈ P ∧ b ∈ P ∧ ((P \ Y) \ B) \ C ⊆ U ∧ P ∩ W = ∅)
      have hFI : F ⊆ I := Finset.filter_subset _ _
      have hjoint : ∀ P ∈ F, a ∈ P ∧ b ∈ P := by
        intro P hPF
        obtain ⟨_, ha, hb, _, _⟩ := Finset.mem_filter.mp hPF
        exact ⟨ha, hb⟩
      have hcover : N ⊆ ((F.biUnion id \ Y) \ B) \ C := by
        intro x hxN
        obtain ⟨P, hPI, ha, hb, hxP, hPU, hPW⟩ := hsupport x hxN
        have hPF : P ∈ F := Finset.mem_filter.mpr ⟨hPI, ha, hb, hPU, hPW⟩
        exact (hmem F x).mpr ⟨P, hPF, hxP⟩
      have hfit : ((F.biUnion id \ Y) \ B) \ C ⊆ U := by
        intro x hx
        obtain ⟨P, hPF, hxP⟩ := (hmem F x).mp hx
        exact (Finset.mem_filter.mp hPF).2.2.2.1 hxP
      refine ⟨F, hFI, hjoint, Finset.Subset.antisymm hfit (hmin F hFI hjoint hcover hfit), ?_⟩
      apply (hdisj F).mpr
      intro P hPF
      exact (Finset.mem_filter.mp hPF).2.2.2.2

theorem distinct_minimal_nonjoint_fiber_rows_have_disjoint_joint_color_spectra (I : Finset (Finset α)) (Y B K Q R C : Finset α) (a b : α) (color : α → Finset α → ℕ) (hQ : ∃ E ⊆ I, (E.biUnion id \ Y) \ B = Q) (hR : ∃ E ⊆ I, (E.biUnion id \ Y) \ B = R) (hKQ : (K \ Y) \ B ⊆ Q) (hKR : (K \ Y) \ B ⊆ R) (hmin : ∀ E ⊆ I, (K \ Y) \ B ⊆ (E.biUnion id \ Y) \ B → (E.biUnion id \ Y) \ B ⊆ Q → Q ⊆ (E.biUnion id \ Y) \ B) (hCQ : ∀ x, x ∈ C ↔ ∃ P ∈ I, (a ∉ P ∨ b ∉ P) ∧ x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q) (hCR : ∀ x, x ∈ C ↔ ∃ P ∈ I, (a ∉ P ∨ b ∉ P) ∧ x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ R) (hne : ¬ Q ⊆ R) (hrefine : ∀ x ∈ ((K \ Y) \ B) \ C, ∀ P ∈ I, ∀ V ∈ I, a ∈ P → b ∈ P → a ∈ V → b ∈ V → x ∈ (P \ Y) \ B → x ∈ (V \ Y) \ B → color x P = color x V → ∃ J ∈ I, x ∈ (J \ Y) \ B ∧ (J \ Y) \ B ⊆ ((P \ Y) \ B) ∩ ((V \ Y) \ B)) : ∃ x ∈ ((K \ Y) \ B) \ C, (∃ P ∈ I, a ∈ P ∧ b ∈ P ∧ x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q) ∧ (∃ V ∈ I, a ∈ V ∧ b ∈ V ∧ x ∈ (V \ Y) \ B ∧ (V \ Y) \ B ⊆ R) ∧ ∀ P ∈ I, ∀ V ∈ I, x ∈ (P \ Y) \ B → (P \ Y) \ B ⊆ Q → x ∈ (V \ Y) \ B → (V \ Y) \ B ⊆ R → color x P ≠ color x V := by
    obtain ⟨y, hyQ, hyR⟩ := Finset.not_subset.mp hne
    have hy : y ∈ Q \ R := Finset.mem_sdiff.mpr ⟨hyQ, hyR⟩
    obtain ⟨x, hx, hleft, hright, hforceQ, hforceR⟩ :=
      colliding_nonjoint_rows_force_incompatible_joint_supports
        I Y B K Q R C a b hQ hR hKQ hKR hmin hCQ hCR y hy
    refine ⟨x, hx, ?_, ?_, ?_⟩
    · obtain ⟨P, hPI, hxP, hPQ⟩ := hleft
      obtain ⟨haP, hbP, _⟩ := hforceQ P hPI hxP hPQ
      exact ⟨P, hPI, haP, hbP, hxP, hPQ⟩
    · obtain ⟨V, hVI, hxV, hVR⟩ := hright
      obtain ⟨haV, hbV, _⟩ := hforceR V hVI hxV hVR
      exact ⟨V, hVI, haV, hbV, hxV, hVR⟩
    · intro P hPI V hVI hxP hPQ hxV hVR heq
      obtain ⟨haP, hbP, _⟩ := hforceQ P hPI hxP hPQ
      obtain ⟨haV, hbV, _⟩ := hforceR V hVI hxV hVR
      obtain ⟨J, hJI, hxJ, hJ⟩ :=
        hrefine x hx P hPI V hVI haP hbP haV hbV hxP hxV heq
      have hJQ : (J \ Y) \ B ⊆ Q := by
        intro z hz
        exact hPQ (Finset.mem_inter.mp (hJ hz)).1
      have hyJ : y ∈ (J \ Y) \ B := (hforceQ J hJI hxJ hJQ).2.2
      exact hyR (hVR (Finset.mem_inter.mp (hJ hyJ)).2)

theorem neutral_minima_union_forces_empty_opposite_residual (S I D E : Finset (Finset α)) (T Y B G : Finset α) (a b p r : α) (hI : I ⊆ S) (hD : ∀ W, W ∈ D ↔ (∃ F ⊆ I, (F.biUnion id \ Y) \ B = W) ∧ ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ W) (hE : E ⊆ D) (hmin : ∀ Q ∈ E, ∀ W ∈ D, W ⊆ Q → Q ⊆ W) (hoff : ∀ Q ∈ E, Q ∩ T = ∅) (hneutral : ∀ Q ∈ E, ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ Q ∧ b ∈ K ∧ a ∉ K ∧ ∀ x ∈ K \ Y, ∃ J ∈ I, x ∈ (J \ Y) \ B ∧ (J \ Y) \ B ⊆ Q ∧ (a ∉ J ∨ b ∉ J)) (hsep : ∀ U ∈ S, ∀ V ∈ S, a ∈ U → b ∉ U → b ∈ V → a ∉ V → ¬ Relation.ReflTransGen (fun P R : Finset α => P ∈ S ∧ R ∈ S ∧ ((P ∩ R) \ T).Nonempty ∧ (a ∉ P ∨ b ∉ P) ∧ (a ∉ R ∨ b ∉ R)) U V) (hG : G ∈ S) (haG : a ∈ G) (hbG : b ∉ G) (hfit : (G \ Y) \ B ⊆ E.biUnion id) : (G \ Y) \ B = ∅ := by
    classical
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨Q, hQE, hyQ⟩ := Finset.mem_biUnion.mp (hfit hy)
    change y ∈ Q at hyQ
    obtain ⟨K, hKS, hrK, hpK, hKQ, hbK, haK, hsupp⟩ := hneutral Q hQE
    let F := I.filter (fun J => (J \ Y) \ B ⊆ Q ∧ (a ∉ J ∨ b ∉ J) ∧ ∃ x ∈ K \ Y, x ∈ J)
    have hFI : F ⊆ I := Finset.filter_subset _ _
    have hcover : K \ Y ⊆ (F.biUnion id \ Y) \ B := by
      intro x hx
      obtain ⟨J, hJI, hxJ, hJQ, hnJ⟩ := hsupp x hx
      obtain ⟨hxJY, hxB⟩ := Finset.mem_sdiff.mp hxJ
      obtain ⟨hxJ', hxY⟩ := Finset.mem_sdiff.mp hxJY
      have hJF : J ∈ F := Finset.mem_filter.mpr ⟨hJI, hJQ, hnJ, x, hx, hxJ'⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨J, hJF, hxJ'⟩, hxY⟩, hxB⟩
    have hsub : (F.biUnion id \ Y) \ B ⊆ Q := by
      intro z hz
      obtain ⟨hzY, hzB⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hzF, hzy⟩ := Finset.mem_sdiff.mp hzY
      obtain ⟨J, hJF, hzJ⟩ := Finset.mem_biUnion.mp hzF
      have hJQ : (J \ Y) \ B ⊆ Q := (Finset.mem_filter.mp hJF).2.1
      exact hJQ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzJ, hzy⟩, hzB⟩)
    have hFD : (F.biUnion id \ Y) \ B ∈ D := by
      apply (hD _).mpr
      exact ⟨⟨F, hFI, rfl⟩, K, hKS, hrK, hpK, hcover⟩
    have hQF := hmin Q hQE _ hFD hsub
    have hyF := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hQF hyQ)).1).1
    obtain ⟨J, hJF, hyJ⟩ := Finset.mem_biUnion.mp hyF
    change y ∈ J at hyJ
    obtain ⟨hJI, _, hnJ, x, hxK, hxJ⟩ := Finset.mem_filter.mp hJF
    have hJS : J ∈ S := hI hJI
    have hyG : y ∈ G := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
    have hyT : y ∉ T := by
      intro hyt
      have hmem : y ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hyQ, hyt⟩
      rw [hoff Q hQE] at hmem
      exact Finset.notMem_empty y hmem
    have hxT : x ∉ T := by
      intro hxt
      have hmem : x ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hKQ hxK, hxt⟩
      rw [hoff Q hQE] at hmem
      exact Finset.notMem_empty x hmem
    have hxK' : x ∈ K := (Finset.mem_sdiff.mp hxK).1
    apply hsep G hG K hKS haG hbG hbK haK
    apply Relation.ReflTransGen.trans (b := J)
    · apply Relation.ReflTransGen.single
      exact ⟨hG, hJS, ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hyG, hyJ⟩, hyT⟩⟩, Or.inr hbG, hnJ⟩
    · apply Relation.ReflTransGen.single
      exact ⟨hJS, hKS, ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hxJ, hxK'⟩, hxT⟩⟩, hnJ, Or.inl haK⟩

theorem neutral_minima_activation_iff_realized_empty_residual_threshold (S I D E : Finset (Finset α)) (T Y B P₀ P Q : Finset α) (a b p r s : α) (hI : I ⊆ S) (hD : ∀ W, W ∈ D ↔ (∃ F ⊆ I, (F.biUnion id \ Y) \ B = W) ∧ ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ W) (hE : E ⊆ D) (hmin : ∀ V ∈ E, ∀ W ∈ D, W ⊆ V → V ⊆ W) (hoff : ∀ V ∈ E, V ∩ T = ∅) (hneutral : ∀ V ∈ E, ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ V ∧ b ∈ K ∧ a ∉ K ∧ ∀ x ∈ K \ Y, ∃ J ∈ I, x ∈ (J \ Y) \ B ∧ (J \ Y) \ B ⊆ V ∧ (a ∉ J ∨ b ∉ J)) (hsep : ∀ U ∈ S, ∀ V ∈ S, a ∈ U → b ∉ U → b ∈ V → a ∉ V → ¬ Relation.ReflTransGen (fun J R : Finset α => J ∈ S ∧ R ∈ S ∧ ((J ∩ R) \ T).Nonempty ∧ (a ∉ J ∨ b ∉ J) ∧ (a ∉ R ∨ b ∉ R)) U V) (hthird : ∀ G ∈ S, s ∈ G → p ∉ G → (G \ Y) ∩ B ⊆ P₀ → ((G \ Y) \ B).Nonempty → a ∈ G ∧ b ∉ G) (hP : P ⊆ P₀) (hQ : Q ⊆ E.biUnion id) : (∃ G ∈ S, s ∈ G ∧ p ∉ G ∧ (G \ Y) ∩ B ⊆ P ∧ (G \ Y) \ B ⊆ Q) ↔ ∃ U ∈ (S.filter (fun G => s ∈ G ∧ p ∉ G ∧ (G \ Y) \ B = ∅)).image (fun G => (G \ Y) ∩ B), U ⊆ P := by
    constructor
    · rintro ⟨G, hGS, hsG, hpG, hGP, hGQ⟩
      have hempty : (G \ Y) \ B = ∅ := by
        by_contra hne
        obtain ⟨haG, hbG⟩ := hthird G hGS hsG hpG (Finset.Subset.trans hGP hP) (Finset.nonempty_iff_ne_empty.mpr hne)
        exact hne (neutral_minima_union_forces_empty_opposite_residual S I D E T Y B G a b p r hI hD hE hmin hoff hneutral hsep hGS haG hbG (Finset.Subset.trans hGQ hQ))
      refine ⟨(G \ Y) ∩ B, Finset.mem_image.mpr ?_, hGP⟩
      exact ⟨G, Finset.mem_filter.mpr ⟨hGS, hsG, hpG, hempty⟩, rfl⟩
    · rintro ⟨U, hU, hUP⟩
      obtain ⟨G, hGF, heq⟩ := Finset.mem_image.mp hU
      obtain ⟨hGS, hsG, hpG, hempty⟩ := Finset.mem_filter.mp hGF
      change (G \ Y) ∩ B = U at heq
      rw [← heq] at hUP
      refine ⟨G, hGS, hsG, hpG, hUP, ?_⟩
      rw [hempty]
      exact Finset.empty_subset Q

theorem disjoint_joint_support_spectra_bound_fiber_volume (E : Finset (Finset α)) (N : Finset α) (palette : α → Finset ℕ) (spectrum : Finset α → α → Finset ℕ) (hsub : ∀ Q ∈ E, ∀ x ∈ N, spectrum Q x ⊆ palette x) (hsep : ∀ Q ∈ E, ∀ R ∈ E, Q ≠ R → ∃ x ∈ N, spectrum Q x ∩ spectrum R x = ∅) : (∑ Q ∈ E, ∏ x ∈ N, (spectrum Q x).card) ≤ ∏ x ∈ N, (palette x).card := by
    have hconst (t : Finset ℕ) (k : ℕ) : (∑ c ∈ t, k) = t.card * k := by
      refine Finset.induction_on t ?_ ?_
      · simp
      · intro c u hc hu
        rw [Finset.sum_insert hc, Finset.card_insert_of_notMem hc, hu, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    revert E
    refine Finset.induction_on N ?_ ?_
    · intro E hsub hsep
      have he : E.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro Q hQ R hR
        by_contra hne
        obtain ⟨x, hx, hd⟩ := hsep Q hQ R hR hne
        exact Finset.notMem_empty x hx
      simp only [Finset.prod_empty]
      rw [← Finset.card_eq_sum_ones]
      exact he
    · intro x M hx ih E hsub hsep
      have hf (c : ℕ) :
          (∑ Q ∈ E, if c ∈ spectrum Q x then ∏ y ∈ M, (spectrum Q y).card else 0) ≤
            ∏ y ∈ M, (palette y).card := by
        rw [← Finset.sum_filter (fun Q => c ∈ spectrum Q x) (fun Q => ∏ y ∈ M, (spectrum Q y).card)]
        apply ih
        · intro Q hQ y hy
          exact hsub Q (Finset.mem_filter.mp hQ).1 y (Finset.mem_insert_of_mem hy)
        · intro Q hQ R hR hne
          obtain ⟨hQE, hcQ⟩ := Finset.mem_filter.mp hQ
          obtain ⟨hRE, hcR⟩ := Finset.mem_filter.mp hR
          obtain ⟨y, hy, hd⟩ := hsep Q hQE R hRE hne
          rcases Finset.mem_insert.mp hy with hyx | hyM
          · subst y
            have hc : c ∈ spectrum Q x ∩ spectrum R x := Finset.mem_inter.mpr ⟨hcQ, hcR⟩
            rw [hd] at hc
            exact False.elim (Finset.notMem_empty c hc)
          · exact ⟨y, hyM, hd⟩
      have hcount (t : Finset ℕ) :
          (∑ Q ∈ E, ∑ c ∈ t, if c ∈ spectrum Q x then ∏ y ∈ M, (spectrum Q y).card else 0) ≤
            t.card * ∏ y ∈ M, (palette y).card := by
        refine Finset.induction_on t ?_ ?_
        · simp
        · intro c u hc hu
          rw [Finset.card_insert_of_notMem hc, Nat.add_mul, Nat.one_mul]
          rw [Nat.add_comm (u.card * ∏ y ∈ M, (palette y).card)]
          simp only [Finset.sum_insert hc, Finset.sum_add_distrib]
          exact Nat.add_le_add (hf c) hu
      rw [Finset.prod_insert hx]
      refine le_trans (le_of_eq ?_) (hcount (palette x))
      apply Finset.sum_congr rfl
      intro Q hQ
      have hfilter : (palette x).filter (fun c => c ∈ spectrum Q x) = spectrum Q x := by
        apply Finset.ext
        intro c
        rw [Finset.mem_filter]
        exact ⟨fun h => h.2, fun hc => ⟨hsub Q hQ x (Finset.mem_insert_self x M) hc, hc⟩⟩
      rw [Finset.prod_insert hx]
      rw [← Finset.sum_filter (fun c => c ∈ spectrum Q x) (fun c => ∏ y ∈ M, (spectrum Q y).card)]
      rw [hfilter]
      exact (hconst (spectrum Q x) (∏ y ∈ M, (spectrum Q y).card)).symm

theorem minimal_left_activation_collision_forces_unshared_threshold_coordinate (S I A : Finset (Finset α)) (Y B P R : Finset α) (p s : α) (hA : ∀ W, W ∈ A ↔ (∃ F ⊆ I, (F.biUnion id \ Y) ∩ B = W) ∧ ∃ G ∈ S, s ∈ G ∧ p ∉ G ∧ (G \ Y) \ B = ∅ ∧ (G \ Y) ∩ B ⊆ W) (hP : P ∈ A) (hR : R ∈ A) (hmin : ∀ W ∈ A, W ⊆ P → P ⊆ W) (hne : ¬ P ⊆ R) : ∀ G ∈ S, s ∈ G → p ∉ G → (G \ Y) \ B = ∅ → (G \ Y) ∩ B ⊆ P → ∃ x ∈ (G \ Y) ∩ B, (∃ J ∈ I, x ∈ (J \ Y) ∩ B ∧ (J \ Y) ∩ B ⊆ P) ∧ ∀ K ∈ I, x ∈ (K \ Y) ∩ B → ¬ (K \ Y) ∩ B ⊆ P ∩ R := by
    intro G hGS hsG hpG hempty hGP
    let D := I.filter (fun J => (J \ Y) ∩ B ⊆ P ∩ R)
    let W := (D.biUnion id \ Y) ∩ B
    have hDI : D ⊆ I := by
      intro J hJ
      exact (Finset.mem_filter.mp hJ).1
    have hW : W ⊆ P ∩ R := by
      intro x hx
      obtain ⟨hxD, hxB⟩ := Finset.mem_inter.mp hx
      obtain ⟨hxU, hxY⟩ := Finset.mem_sdiff.mp hxD
      obtain ⟨J, hJD, hxJ⟩ := Finset.mem_biUnion.mp hxU
      have hfit := (Finset.mem_filter.mp hJD).2
      exact hfit (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxJ, hxY⟩, hxB⟩)
    have hWP : W ⊆ P := by
      intro x hx
      exact (Finset.mem_inter.mp (hW hx)).1
    have hWR : W ⊆ R := by
      intro x hx
      exact (Finset.mem_inter.mp (hW hx)).2
    have hmiss : ∃ x ∈ (G \ Y) ∩ B, x ∉ W := by
      by_contra hn
      have hcover : (G \ Y) ∩ B ⊆ W := by
        intro x hx
        by_contra hxW
        exact hn ⟨x, hx, hxW⟩
      have hWA : W ∈ A := by
        exact (hA W).mpr ⟨⟨D, hDI, rfl⟩, G, hGS, hsG, hpG, hempty, hcover⟩
      have hPW := hmin W hWA hWP
      apply hne
      intro x hx
      exact hWR (hPW hx)
    obtain ⟨x, hx, hxW⟩ := hmiss
    refine ⟨x, hx, ?_, ?_⟩
    · obtain ⟨F, hFI, hF⟩ := ((hA P).mp hP).1
      have hxP := hGP hx
      rw [← hF] at hxP
      obtain ⟨hxD, hxB⟩ := Finset.mem_inter.mp hxP
      obtain ⟨hxU, hxY⟩ := Finset.mem_sdiff.mp hxD
      obtain ⟨J, hJF, hxJ⟩ := Finset.mem_biUnion.mp hxU
      refine ⟨J, hFI hJF, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxJ, hxY⟩, hxB⟩, ?_⟩
      intro y hy
      obtain ⟨hyD, hyB⟩ := Finset.mem_inter.mp hy
      obtain ⟨hyJ, hyY⟩ := Finset.mem_sdiff.mp hyD
      rw [← hF]
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨J, hJF, hyJ⟩, hyY⟩, hyB⟩
    · intro K hKI hxK hfit
      have hKD : K ∈ D := Finset.mem_filter.mpr ⟨hKI, hfit⟩
      obtain ⟨hxD, hxB⟩ := Finset.mem_inter.mp hxK
      obtain ⟨hxK', hxY⟩ := Finset.mem_sdiff.mp hxD
      apply hxW
      exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨K, hKD, hxK'⟩, hxY⟩, hxB⟩

theorem neutral_lower_rectangle_inactive_pairs_eq_threshold_complement_product (S I A D E : Finset (Finset α)) (T Y B P₀ : Finset α) (a b p r s : α) (hI : I ⊆ S) (hD : ∀ W, W ∈ D ↔ (∃ F ⊆ I, (F.biUnion id \ Y) \ B = W) ∧ ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ W) (hE : E ⊆ D) (hmin : ∀ V ∈ E, ∀ W ∈ D, W ⊆ V → V ⊆ W) (hoff : ∀ V ∈ E, V ∩ T = ∅) (hneutral : ∀ V ∈ E, ∃ K ∈ S, r ∈ K ∧ p ∉ K ∧ K \ Y ⊆ V ∧ b ∈ K ∧ a ∉ K ∧ ∀ x ∈ K \ Y, ∃ J ∈ I, x ∈ (J \ Y) \ B ∧ (J \ Y) \ B ⊆ V ∧ (a ∉ J ∨ b ∉ J)) (hsep : ∀ U ∈ S, ∀ V ∈ S, a ∈ U → b ∉ U → b ∈ V → a ∉ V → ¬ Relation.ReflTransGen (fun J R : Finset α => J ∈ S ∧ R ∈ S ∧ ((J ∩ R) \ T).Nonempty ∧ (a ∉ J ∨ b ∉ J) ∧ (a ∉ R ∨ b ∉ R)) U V) (hthird : ∀ G ∈ S, s ∈ G → p ∉ G → (G \ Y) ∩ B ⊆ P₀ → ((G \ Y) \ B).Nonempty → a ∈ G ∧ b ∉ G) : (((A.filter (fun P => P ⊆ P₀)) ×ˢ (D.filter (fun Q => Q ⊆ E.biUnion id))).filter (fun z => ¬ ∃ G ∈ S, s ∈ G ∧ p ∉ G ∧ (G \ Y) ∩ B ⊆ z.1 ∧ (G \ Y) \ B ⊆ z.2)) = (A.filter (fun P => P ⊆ P₀ ∧ ¬ ∃ U ∈ (S.filter (fun G => s ∈ G ∧ p ∉ G ∧ (G \ Y) \ B = ∅)).image (fun G => (G \ Y) ∩ B), U ⊆ P)) ×ˢ (D.filter (fun Q => Q ⊆ E.biUnion id)) := by
    apply Finset.ext
    intro z
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hA, hP⟩, ⟨hDz, hQ⟩⟩, hn⟩
      have he := neutral_minima_activation_iff_realized_empty_residual_threshold S I D E T Y B P₀ z.1 z.2 a b p r s hI hD hE hmin hoff hneutral hsep hthird hP hQ
      exact ⟨⟨hA, hP, (not_congr he).mp hn⟩, hDz, hQ⟩
    · rintro ⟨⟨hA, hP, hn⟩, hDz, hQ⟩
      have he := neutral_minima_activation_iff_realized_empty_residual_threshold S I D E T Y B P₀ z.1 z.2 a b p r s hI hD hE hmin hoff hneutral hsep hthird hP hQ
      exact ⟨⟨⟨hA, hP⟩, ⟨hDz, hQ⟩⟩, (not_congr he).mpr hn⟩

theorem minimal_left_activations_separate_variable_demand_spectra (S I A : Finset (Finset α)) (Y B P R G H : Finset α) (p s : α) (color : α → Finset α → ℕ) (spectrum : Finset α → Finset α → α → Finset ℕ) (hA : ∀ W, W ∈ A ↔ (∃ F ⊆ I, (F.biUnion id \ Y) ∩ B = W) ∧ ∃ J ∈ S, s ∈ J ∧ p ∉ J ∧ (J \ Y) \ B = ∅ ∧ (J \ Y) ∩ B ⊆ W) (hP : P ∈ A) (hR : R ∈ A) (hmin : ∀ W ∈ A, W ⊆ P → P ⊆ W) (hne : ¬ P ⊆ R) (hG : G ∈ S) (hsG : s ∈ G) (hpG : p ∉ G) (heG : (G \ Y) \ B = ∅) (hGP : (G \ Y) ∩ B ⊆ P) (hHR : (H \ Y) ∩ B ⊆ R) (hspec : ∀ W J x c, c ∈ spectrum W J x ↔ (c = 0 ∧ x ∉ (J \ Y) ∩ B) ∨ ∃ V ∈ I, x ∈ (V \ Y) ∩ B ∧ (V \ Y) ∩ B ⊆ W ∧ c = color x V + 1) (hrefine : ∀ x ∈ (G \ Y) ∩ B, ∀ U ∈ I, ∀ V ∈ I, x ∈ (U \ Y) ∩ B → x ∈ (V \ Y) ∩ B → color x U = color x V → ∃ J ∈ I, x ∈ (J \ Y) ∩ B ∧ (J \ Y) ∩ B ⊆ ((U \ Y) ∩ B) ∩ ((V \ Y) ∩ B)) : ∃ x ∈ (G \ Y) ∩ B, (spectrum P G x).Nonempty ∧ (spectrum R H x).Nonempty ∧ spectrum P G x ∩ spectrum R H x = ∅ := by
    obtain ⟨x, hxG, ⟨U, hUI, hxU, hUP⟩, hblock⟩ :=
      minimal_left_activation_collision_forces_unshared_threshold_coordinate
        S I A Y B P R p s hA hP hR hmin hne G hG hsG hpG heG hGP
    refine ⟨x, hxG, ?_, ?_, ?_⟩
    · refine ⟨color x U + 1, ?_⟩
      exact (hspec P G x (color x U + 1)).mpr (Or.inr ⟨U, hUI, hxU, hUP, rfl⟩)
    · by_cases hxH : x ∈ (H \ Y) ∩ B
      · obtain ⟨F, hFI, hF⟩ := ((hA R).mp hR).1
        have hxR := hHR hxH
        rw [← hF] at hxR
        obtain ⟨hxD, hxB⟩ := Finset.mem_inter.mp hxR
        obtain ⟨hxUnion, hxY⟩ := Finset.mem_sdiff.mp hxD
        obtain ⟨V, hVF, hxV⟩ := Finset.mem_biUnion.mp hxUnion
        have hxVB : x ∈ (V \ Y) ∩ B :=
          Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxV, hxY⟩, hxB⟩
        have hVR : (V \ Y) ∩ B ⊆ R := by
          intro y hy
          obtain ⟨hyD, hyB⟩ := Finset.mem_inter.mp hy
          obtain ⟨hyV, hyY⟩ := Finset.mem_sdiff.mp hyD
          rw [← hF]
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨V, hVF, hyV⟩, hyY⟩, hyB⟩
        refine ⟨color x V + 1, ?_⟩
        exact (hspec R H x (color x V + 1)).mpr (Or.inr ⟨V, hFI hVF, hxVB, hVR, rfl⟩)
      · refine ⟨0, ?_⟩
        exact (hspec R H x 0).mpr (Or.inl ⟨rfl, hxH⟩)
    · apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨hcP, hcR⟩ := Finset.mem_inter.mp hc
      rcases (hspec P G x c).mp hcP with hzero | ⟨V, hVI, hxV, hVP, hcV⟩
      · exact hzero.2 hxG
      · rcases (hspec R H x c).mp hcR with hzero | ⟨W, hWI, hxW, hWR, hcW⟩
        · exact Nat.succ_ne_zero (color x V) (hcV.symm.trans hzero.1)
        · have hcolor : color x V = color x W :=
            Nat.succ.inj (hcV.symm.trans hcW)
          obtain ⟨J, hJI, hxJ, hsub⟩ := hrefine x hxG V hVI W hWI hxV hxW hcolor
          apply hblock J hJI hxJ
          intro y hy
          obtain ⟨hyV, hyW⟩ := Finset.mem_inter.mp (hsub hy)
          exact Finset.mem_inter.mpr ⟨hVP hyV, hWR hyW⟩

theorem minimal_projection_collision_splits_nonjoint_escape_or_joint_color_separation (I : Finset (Finset α)) (Y B K Q R : Finset α) (a b : α) (color : α → Finset α → ℕ) (hQ : ∃ E ⊆ I, (E.biUnion id \ Y) \ B = Q) (hR : ∃ E ⊆ I, (E.biUnion id \ Y) \ B = R) (hKQ : (K \ Y) \ B ⊆ Q) (hKR : (K \ Y) \ B ⊆ R) (hmin : ∀ E ⊆ I, (K \ Y) \ B ⊆ (E.biUnion id \ Y) \ B → (E.biUnion id \ Y) \ B ⊆ Q → Q ⊆ (E.biUnion id \ Y) \ B) (hrefine : ∀ x ∈ (K \ Y) \ B, ∀ P ∈ I, ∀ V ∈ I, a ∈ P → b ∈ P → a ∈ V → b ∈ V → x ∈ (P \ Y) \ B → x ∈ (V \ Y) \ B → color x P = color x V → ∃ J ∈ I, x ∈ (J \ Y) \ B ∧ (J \ Y) \ B ⊆ ((P \ Y) \ B) ∩ ((V \ Y) \ B)) : ∀ y ∈ Q \ R, ∃ x ∈ (K \ Y) \ B, (∀ P ∈ I, x ∈ (P \ Y) \ B → (P \ Y) \ B ⊆ Q → y ∈ (P \ Y) \ B) ∧ ((∃ P ∈ I, (a ∉ P ∨ b ∉ P) ∧ x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q) ∨ (∃ V ∈ I, (a ∉ V ∨ b ∉ V) ∧ x ∈ (V \ Y) \ B ∧ (V \ Y) \ B ⊆ R) ∨ ((∃ P ∈ I, a ∈ P ∧ b ∈ P ∧ x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q) ∧ (∃ V ∈ I, a ∈ V ∧ b ∈ V ∧ x ∈ (V \ Y) \ B ∧ (V \ Y) \ B ⊆ R) ∧ ∀ P ∈ I, ∀ V ∈ I, x ∈ (P \ Y) \ B → (P \ Y) \ B ⊆ Q → x ∈ (V \ Y) \ B → (V \ Y) \ B ⊆ R → color x P ≠ color x V)) := by
    intro y hy
    have hmem : ∀ (E : Finset (Finset α)) (z : α), z ∈ (E.biUnion id \ Y) \ B ↔ ∃ P ∈ E, z ∈ (P \ Y) \ B := by
      intro E z
      constructor
      · intro hz
        obtain ⟨hzY, hzB⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨hzE, hzy⟩ := Finset.mem_sdiff.mp hzY
        obtain ⟨P, hPE, hzP⟩ := Finset.mem_biUnion.mp hzE
        exact ⟨P, hPE, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hzP, hzy⟩, hzB⟩⟩
      · rintro ⟨P, hPE, hzP⟩
        obtain ⟨hzY, hzB⟩ := Finset.mem_sdiff.mp hzP
        obtain ⟨hz, hzy⟩ := Finset.mem_sdiff.mp hzY
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hPE, hz⟩, hzy⟩, hzB⟩
    let F := I.filter (fun P => (P \ Y) \ B ⊆ Q ∧ y ∉ (P \ Y) \ B)
    have hFI : F ⊆ I := Finset.filter_subset _ _
    have hFQ : (F.biUnion id \ Y) \ B ⊆ Q := by
      intro z hz
      obtain ⟨P, hPF, hzP⟩ := (hmem F z).mp hz
      exact (Finset.mem_filter.mp hPF).2.1 hzP
    have hex : ∃ x ∈ (K \ Y) \ B, ∀ P ∈ I, x ∈ (P \ Y) \ B → (P \ Y) \ B ⊆ Q → y ∈ (P \ Y) \ B := by
      apply Classical.byContradiction
      intro hn
      have hcover : (K \ Y) \ B ⊆ (F.biUnion id \ Y) \ B := by
        intro x hx
        apply Classical.byContradiction
        intro hmiss
        apply hn
        refine ⟨x, hx, ?_⟩
        intro P hPI hxP hPQ
        apply Classical.byContradiction
        intro hyP
        exact hmiss ((hmem F x).mpr ⟨P, Finset.mem_filter.mpr ⟨hPI, hPQ, hyP⟩, hxP⟩)
      have hyF := hmin F hFI hcover hFQ (Finset.mem_sdiff.mp hy).1
      obtain ⟨P, hPF, hyP⟩ := (hmem F y).mp hyF
      exact (Finset.mem_filter.mp hPF).2.2 hyP
    obtain ⟨x, hx, hforce⟩ := hex
    refine ⟨x, hx, hforce, ?_⟩
    have hsupport : ∀ W : Finset α, (∃ E ⊆ I, (E.biUnion id \ Y) \ B = W) → x ∈ W → ∃ P ∈ I, x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ W := by
      intro W hW hxW
      obtain ⟨E, hEI, hEW⟩ := hW
      rw [← hEW] at hxW ⊢
      obtain ⟨P, hPE, hxP⟩ := (hmem E x).mp hxW
      refine ⟨P, hEI hPE, hxP, ?_⟩
      intro z hz
      exact (hmem E z).mpr ⟨P, hPE, hz⟩
    by_cases hnQ : ∃ P ∈ I, (a ∉ P ∨ b ∉ P) ∧ x ∈ (P \ Y) \ B ∧ (P \ Y) \ B ⊆ Q
    · exact Or.inl hnQ
    apply Or.inr
    by_cases hnR : ∃ V ∈ I, (a ∉ V ∨ b ∉ V) ∧ x ∈ (V \ Y) \ B ∧ (V \ Y) \ B ⊆ R
    · exact Or.inl hnR
    apply Or.inr
    have hjQ : ∀ P ∈ I, x ∈ (P \ Y) \ B → (P \ Y) \ B ⊆ Q → a ∈ P ∧ b ∈ P := by
      intro P hPI hxP hPQ
      constructor
      · apply Classical.byContradiction
        intro ha
        exact hnQ ⟨P, hPI, Or.inl ha, hxP, hPQ⟩
      · apply Classical.byContradiction
        intro hb
        exact hnQ ⟨P, hPI, Or.inr hb, hxP, hPQ⟩
    have hjR : ∀ V ∈ I, x ∈ (V \ Y) \ B → (V \ Y) \ B ⊆ R → a ∈ V ∧ b ∈ V := by
      intro V hVI hxV hVR
      constructor
      · apply Classical.byContradiction
        intro ha
        exact hnR ⟨V, hVI, Or.inl ha, hxV, hVR⟩
      · apply Classical.byContradiction
        intro hb
        exact hnR ⟨V, hVI, Or.inr hb, hxV, hVR⟩
    obtain ⟨P, hPI, hxP, hPQ⟩ := hsupport Q hQ (hKQ hx)
    obtain ⟨V, hVI, hxV, hVR⟩ := hsupport R hR (hKR hx)
    obtain ⟨haP, hbP⟩ := hjQ P hPI hxP hPQ
    obtain ⟨haV, hbV⟩ := hjR V hVI hxV hVR
    refine ⟨⟨P, hPI, haP, hbP, hxP, hPQ⟩, ⟨V, hVI, haV, hbV, hxV, hVR⟩, ?_⟩
    intro U hUI W hWI hxU hUQ hxW hWR heq
    obtain ⟨haU, hbU⟩ := hjQ U hUI hxU hUQ
    obtain ⟨haW, hbW⟩ := hjR W hWI hxW hWR
    obtain ⟨J, hJI, hxJ, hJ⟩ := hrefine x hx U hUI W hWI haU hbU haW hbW hxU hxW heq
    have hJQ : (J \ Y) \ B ⊆ Q := by
      intro z hz
      exact hUQ (Finset.mem_inter.mp (hJ hz)).1
    have hyJ := hforce J hJI hxJ hJQ
    exact (Finset.mem_sdiff.mp hy).2 (hWR (Finset.mem_inter.mp (hJ hyJ)).2)

theorem minimal_retained_support_selector_exact_palette (I M : Finset (Finset α)) (x : α) (hM : ∀ P, P ∈ M ↔ P ∈ I ∧ x ∈ P ∧ ∀ V ∈ I, x ∈ V → V ⊆ P → P ⊆ V) : ∃ select : Finset α → Finset α, (∀ P ∈ I, x ∈ P → select P ∈ M ∧ select P ⊆ P) ∧ (I.filter (fun P => x ∈ P)).image select = M ∧ ∀ P ∈ I, ∀ V ∈ I, x ∈ P → x ∈ V → select P = select V → ∃ J ∈ I, x ∈ J ∧ J ⊆ P ∩ V := by
    classical
    have aux : ∀ n : ℕ, ∀ P ∈ I, x ∈ P → P.card ≤ n → ∃ J ∈ M, J ⊆ P := by
      intro n
      induction n with
      | zero =>
        intro P hPI hxP hcard
        have hpos : 0 < P.card := Finset.card_pos.mpr ⟨x, hxP⟩
        omega
      | succ n ih =>
        intro P hPI hxP hcard
        by_cases h : ∃ V ∈ I, x ∈ V ∧ V ⊆ P ∧ ¬ P ⊆ V
        · obtain ⟨V, hVI, hxV, hVP, hnPV⟩ := h
          have hlt : V.card < P.card :=
            Finset.card_lt_card (show V ⊂ P from ⟨hVP, hnPV⟩)
          have hbound : V.card ≤ n := by omega
          obtain ⟨J, hJM, hJV⟩ := ih V hVI hxV hbound
          exact ⟨J, hJM, fun _ hy => hVP (hJV hy)⟩
        · have hminimal : ∀ V ∈ I, x ∈ V → V ⊆ P → P ⊆ V := by
            intro V hVI hxV hVP
            by_contra hnPV
            exact h ⟨V, hVI, hxV, hVP, hnPV⟩
          exact ⟨P, (hM P).mpr ⟨hPI, hxP, hminimal⟩, fun _ hy => hy⟩
    have hex : ∀ P : Finset α, ∃ J : Finset α, P ∈ I → x ∈ P → J ∈ M ∧ J ⊆ P := by
      intro P
      by_cases h : P ∈ I ∧ x ∈ P
      · obtain ⟨J, hJM, hJP⟩ := aux P.card P h.1 h.2 (Nat.le_refl _)
        exact ⟨J, fun _ _ => ⟨hJM, hJP⟩⟩
      · exact ⟨P, fun hPI hxP => (h ⟨hPI, hxP⟩).elim⟩
    let f : Finset α → Finset α := fun P => Classical.choose (hex P)
    have hf : ∀ P ∈ I, x ∈ P → f P ∈ M ∧ f P ⊆ P := by
      intro P hPI hxP
      exact Classical.choose_spec (hex P) hPI hxP
    refine ⟨f, hf, ?_, ?_⟩
    · apply Finset.ext
      intro J
      constructor
      · intro hJ
        obtain ⟨P, hP, heq⟩ := Finset.mem_image.mp hJ
        obtain ⟨hPI, hxP⟩ := Finset.mem_filter.mp hP
        rw [← heq]
        exact (hf P hPI hxP).1
      · intro hJM
        obtain ⟨hJI, hxJ, hmin⟩ := (hM J).mp hJM
        obtain ⟨hfM, hfJ⟩ := hf J hJI hxJ
        obtain ⟨hfI, hxf, _⟩ := (hM (f J)).mp hfM
        have heq : f J = J := Finset.Subset.antisymm hfJ (hmin (f J) hfI hxf hfJ)
        exact Finset.mem_image.mpr ⟨J, Finset.mem_filter.mpr ⟨hJI, hxJ⟩, heq⟩
    · intro P hPI V hVI hxP hxV heq
      obtain ⟨hfM, hfP⟩ := hf P hPI hxP
      obtain ⟨hfI, hxf, _⟩ := (hM (f P)).mp hfM
      have hfV : f P ⊆ V := by
        rw [heq]
        exact (hf V hVI hxV).2
      exact ⟨f P, hfI, hxf, Finset.subset_inter hfP hfV⟩

theorem nonabundance_forces_exterior_cover_of_minimal_masked_generator (H S : Finset (Finset α)) (G : Finset α) (x : α) (hc : UC H) (hgen : ∀ A, A ∈ H ↔ ∃ R ⊆ S, R.biUnion id = A) (hG : G ∈ S) (hx : x ∈ G) (hrare : ¬ Abundant H x) : ∃ y ∈ G, ∃ J ∈ S, y ∈ J ∧ x ∉ J ∧ (∀ V ∈ S, y ∈ V → V ⊆ J → J ⊆ V) ∧ ∀ z ∈ J \ G, ∃ K ∈ S, z ∈ K ∧ x ∉ K ∧ y ∉ K := by
    apply Classical.byContradiction
    intro hnone
    have hGH : G ∈ H := by
      apply (hgen G).mpr
      refine ⟨{G}, ?_, ?_⟩
      · simpa using hG
      · ext z
        simp
    have hsupp : ∀ A ∈ H, ∀ y ∈ A, ∃ U ∈ S, y ∈ U ∧ U ⊆ A := by
      intro A hA y hy
      obtain ⟨R, hRS, hRA⟩ := (hgen A).mp hA
      rw [← hRA] at hy ⊢
      obtain ⟨U, hUR, hyU⟩ := Finset.mem_biUnion.mp hy
      refine ⟨U, hRS hUR, hyU, ?_⟩
      intro z hz
      exact Finset.mem_biUnion.mpr ⟨U, hUR, hz⟩
    have hsub : ∀ A ∈ H, x ∉ A → ∀ B ∈ H, x ∉ B → A ∪ G = B ∪ G → A ⊆ B := by
      intro A hA hxA B hB hxB heq y hyA
      apply Classical.byContradiction
      intro hyB
      have hyBG : y ∈ B ∪ G := by
        rw [← heq]
        exact Finset.mem_union.mpr (Or.inl hyA)
      have hyG : y ∈ G := (Finset.mem_union.mp hyBG).resolve_left hyB
      obtain ⟨U, hU, hyU, hUA⟩ := hsupp A hA y hyA
      have hbound : ∀ n : ℕ, ∀ J ∈ S, y ∈ J → J ⊆ A → n ≤ J.card := by
        intro n
        induction n with
        | zero =>
          intro J hJ hyJ hJA
          exact Nat.zero_le _
        | succ n ih =>
          intro J hJ hyJ hJA
          apply Classical.byContradiction
          intro hsmall
          apply hnone
          refine ⟨y, hyG, J, hJ, hyJ, fun hxJ => hxA (hJA hxJ), ?_, ?_⟩
          · intro V hV hyV hVJ
            have hlow := ih V hV hyV (fun z hz => hJA (hVJ hz))
            have hle : J.card ≤ V.card := by omega
            have hEq : V = J := (Finset.subset_iff_eq_of_card_le hle).mp hVJ
            subst V
            exact fun z hz => hz
          · intro z hz
            obtain ⟨hzJ, hzG⟩ := Finset.mem_sdiff.mp hz
            have hzBG : z ∈ B ∪ G := by
              rw [← heq]
              exact Finset.mem_union.mpr (Or.inl (hJA hzJ))
            have hzB : z ∈ B := (Finset.mem_union.mp hzBG).resolve_right hzG
            obtain ⟨K, hK, hzK, hKB⟩ := hsupp B hB z hzB
            exact ⟨K, hK, hzK, fun hxK => hxB (hKB hxK), fun hyK => hyB (hKB hyK)⟩
      have hbad := hbound (U.card + 1) U hU hyU hUA
      omega
    have hcount : (H.filter (fun A => x ∉ A)).card ≤ (H.filter (fun A => x ∈ A)).card := by
      apply Finset.card_le_card_of_injOn (fun A => A ∪ G)
      · intro A hA
        change A ∈ H.filter (fun W => x ∉ W) at hA
        exact Finset.mem_filter.mpr ⟨hc A (Finset.mem_filter.mp hA).1 G hGH, Finset.mem_union.mpr (Or.inr hx)⟩
      · intro A hA B hB heq
        change A ∈ H.filter (fun W => x ∉ W) at hA
        change B ∈ H.filter (fun W => x ∉ W) at hB
        change A ∪ G = B ∪ G at heq
        obtain ⟨hAH, hxA⟩ := Finset.mem_filter.mp hA
        obtain ⟨hBH, hxB⟩ := Finset.mem_filter.mp hB
        exact Finset.Subset.antisymm (hsub A hAH hxA B hBH hxB heq) (hsub B hBH hxB A hAH hxA heq.symm)
    apply hrare
    unfold Abundant freq
    have hsum := Finset.card_filter_add_card_filter_not (s := H) (fun A => x ∈ A)
    omega

theorem minimal_nongenerator_activation_splits_into_two_inactive_generated_rows (I L A : Finset (Finset α)) (P : Finset α) (hL : ∀ W, W ∈ L ↔ ∃ E ⊆ I, E.biUnion id = W) (hP : P ∈ L) (hmin : ∀ W ∈ A, W ⊆ P → P ⊆ W) (hne : P.Nonempty) (hnot : P ∉ I) : ∃ U ∈ I, ∃ V ∈ L, U ∈ L \ A ∧ V ∈ L \ A ∧ U ⊂ P ∧ V ⊂ P ∧ U ∪ V = P := by
    obtain ⟨E, hEI, hEP⟩ := (hL P).mp hP
    revert hEI hEP
    induction E using Finset.induction_on with
    | empty =>
      intro _ hEP
      rw [Finset.biUnion_empty] at hEP
      obtain ⟨x, hx⟩ := hne
      rw [← hEP] at hx
      simp at hx
    | insert U E _ ih =>
      intro hEI hEP
      have hUI : U ∈ I := hEI (Finset.mem_insert_self U E)
      have hEI' : E ⊆ I := by
        intro X hX
        exact hEI (Finset.mem_insert.mpr (Or.inr hX))
      by_cases he : E.biUnion id = P
      · exact ih hEI' he
      · rw [Finset.biUnion_insert] at hEP
        change U ∪ E.biUnion id = P at hEP
        have hs : U ⊆ P ∧ E.biUnion id ⊆ P := by
          apply Finset.union_subset_iff.mp
          intro x hx
          rw [← hEP]
          exact hx
        have hnU : ¬ P ⊆ U := by
          intro h
          apply hnot
          rw [← Finset.Subset.antisymm hs.1 h]
          exact hUI
        have hnV : ¬ P ⊆ E.biUnion id := by
          intro h
          exact he (Finset.Subset.antisymm hs.2 h)
        have hUL : U ∈ L := by
          apply (hL U).mpr
          refine ⟨{U}, Finset.singleton_subset_iff.mpr hUI, ?_⟩
          ext x
          simp [Finset.mem_biUnion]
        have hVL : E.biUnion id ∈ L :=
          (hL (E.biUnion id)).mpr ⟨E, hEI', rfl⟩
        have hUA : U ∉ A := by
          intro h
          exact hnU (hmin U h hs.1)
        have hVA : E.biUnion id ∉ A := by
          intro h
          exact hnV (hmin (E.biUnion id) h hs.2)
        exact ⟨U, hUI, E.biUnion id, hVL,
          Finset.mem_sdiff.mpr ⟨hUL, hUA⟩,
          Finset.mem_sdiff.mpr ⟨hVL, hVA⟩,
          ⟨hs.1, hnU⟩, ⟨hs.2, hnV⟩, hEP⟩

theorem masked_collision_iff_canonical_avoiding_row_extension (H S : Finset (Finset α)) (G B : Finset α) (x y : α) (hgen : ∀ A, A ∈ H ↔ ∃ R ⊆ S, R.biUnion id = A) (hy : y ∈ G) (hB : B = (S.filter (fun K => x ∉ K ∧ y ∉ K)).biUnion id) : (∃ U ∈ H, ∃ V ∈ H, x ∉ U ∧ x ∉ V ∧ y ∉ U ∧ y ∈ V ∧ U ∪ G = V ∪ G) ↔ ∃ J ∈ S, y ∈ J ∧ x ∉ J ∧ (∀ K ∈ S, y ∈ K → K ⊆ J → J ⊆ K) ∧ B ∈ H ∧ B ∪ J ∈ H ∧ B ⊂ B ∪ J ∧ x ∉ B ∪ J ∧ B ∪ G = (B ∪ J) ∪ G := by
    have hxB : x ∉ B := by
      intro hx
      rw [hB] at hx
      obtain ⟨K, hK, hxK⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hK).2.1 hxK
    have hyB : y ∉ B := by
      intro hy'
      rw [hB] at hy'
      obtain ⟨K, hK, hyK⟩ := Finset.mem_biUnion.mp hy'
      exact (Finset.mem_filter.mp hK).2.2 hyK
    constructor
    · rintro ⟨U, hU, V, hV, hxU, hxV, hyU, hyV, heq⟩
      have hUB : U ⊆ B := by
        obtain ⟨R, hRS, hRU⟩ := (hgen U).mp hU
        intro z hz
        rw [← hRU] at hz
        obtain ⟨K, hKR, hzK⟩ := Finset.mem_biUnion.mp hz
        have hKU : K ⊆ U := by
          intro w hw
          rw [← hRU]
          exact Finset.mem_biUnion.mpr ⟨K, hKR, hw⟩
        rw [hB]
        exact Finset.mem_biUnion.mpr ⟨K, Finset.mem_filter.mpr ⟨hRS hKR, fun hxK => hxU (hKU hxK), fun hyK => hyU (hKU hyK)⟩, hzK⟩
      obtain ⟨R, hRS, hRV⟩ := (hgen V).mp hV
      have hyR : y ∈ R.biUnion id := by
        rw [hRV]
        exact hyV
      obtain ⟨L, hLR, hyL⟩ := Finset.mem_biUnion.mp hyR
      have hLV : L ⊆ V := by
        intro z hz
        rw [← hRV]
        exact Finset.mem_biUnion.mpr ⟨L, hLR, hz⟩
      have hfind : ∃ J ∈ S, y ∈ J ∧ J ⊆ V ∧ (∀ K ∈ S, y ∈ K → K ⊆ J → J ⊆ K) := by
        apply Classical.byContradiction
        intro hnone
        have hbound : ∀ n : ℕ, ∀ J ∈ S, y ∈ J → J ⊆ V → n ≤ J.card := by
          intro n
          induction n with
          | zero =>
            intro J hJ hyJ hJV
            exact Nat.zero_le _
          | succ n ih =>
            intro J hJ hyJ hJV
            apply Classical.byContradiction
            intro hsmall
            apply hnone
            refine ⟨J, hJ, hyJ, hJV, ?_⟩
            intro K hK hyK hKJ
            have hlow := ih K hK hyK (fun z hz => hJV (hKJ hz))
            have hle : J.card ≤ K.card := by omega
            have hEq : K = J := (Finset.subset_iff_eq_of_card_le hle).mp hKJ
            subst K
            exact fun z hz => hz
        have hbad := hbound (L.card + 1) L (hRS hLR) hyL hLV
        omega
      obtain ⟨J, hJS, hyJ, hJV, hmin⟩ := hfind
      have hxJ : x ∉ J := fun hx => hxV (hJV hx)
      have hBS : S.filter (fun K => x ∉ K ∧ y ∉ K) ⊆ S := Finset.filter_subset _ _
      have hBH : B ∈ H := (hgen B).mpr ⟨_, hBS, hB.symm⟩
      have hBJH : B ∪ J ∈ H := by
        apply (hgen (B ∪ J)).mpr
        refine ⟨insert J (S.filter (fun K => x ∉ K ∧ y ∉ K)), ?_, ?_⟩
        · intro K hK
          rcases Finset.mem_insert.mp hK with hKJ | hKF
          · rw [hKJ]
            exact hJS
          · exact hBS hKF
        · rw [Finset.biUnion_insert, ← hB]
          exact Finset.union_comm J B
      have hsub : B ⊆ B ∪ J := by
        intro z hz
        exact Finset.mem_union.mpr (Or.inl hz)
      have hstrict : B ⊂ B ∪ J := by
        apply (Finset.ssubset_iff_of_subset hsub).mpr
        exact ⟨y, Finset.mem_union.mpr (Or.inr hyJ), hyB⟩
      have hxBJ : x ∉ B ∪ J := by
        intro hx
        rcases Finset.mem_union.mp hx with h | h
        · exact hxB h
        · exact hxJ h
      refine ⟨J, hJS, hyJ, hxJ, hmin, hBH, hBJH, hstrict, hxBJ, ?_⟩
      apply Finset.Subset.antisymm
      · intro z hz
        rcases Finset.mem_union.mp hz with hzB | hzG
        · exact Finset.mem_union.mpr (Or.inl (hsub hzB))
        · exact Finset.mem_union.mpr (Or.inr hzG)
      · intro z hz
        rcases Finset.mem_union.mp hz with hzBJ | hzG
        · rcases Finset.mem_union.mp hzBJ with hzB | hzJ
          · exact Finset.mem_union.mpr (Or.inl hzB)
          · have hzUG : z ∈ U ∪ G := by
              rw [heq]
              exact Finset.mem_union.mpr (Or.inl (hJV hzJ))
            rcases Finset.mem_union.mp hzUG with hzU | hzG
            · exact Finset.mem_union.mpr (Or.inl (hUB hzU))
            · exact Finset.mem_union.mpr (Or.inr hzG)
        · exact Finset.mem_union.mpr (Or.inr hzG)
    · rintro ⟨J, hJS, hyJ, hxJ, hmin, hBH, hBJH, hstrict, hxBJ, heq⟩
      exact ⟨B, hBH, B ∪ J, hBJH, hxB, hxBJ, hyB, Finset.mem_union.mpr (Or.inr hyJ), heq⟩

theorem minimal_nongenerator_activations_double_charge_incomparable_inactive_pairs (I L A M : Finset (Finset α)) (hL : ∀ W, W ∈ L ↔ ∃ E ⊆ I, E.biUnion id = W) (hM : M ⊆ A) (hAL : A ⊆ L) (hmin : ∀ P ∈ M, ∀ W ∈ A, W ⊆ P → P ⊆ W) (hne : ∀ P ∈ M, P.Nonempty) : 2 * (M \ I).card ≤ (((L \ A) ×ˢ (L \ A)).filter (fun z => (z.1 ∈ I ∨ z.2 ∈ I) ∧ ¬ z.1 ⊆ z.2 ∧ ¬ z.2 ⊆ z.1)).card := by
    let D := M \ I
    let C := ((L \ A) ×ˢ (L \ A)).filter (fun z => (z.1 ∈ I ∨ z.2 ∈ I) ∧ ¬ z.1 ⊆ z.2 ∧ ¬ z.2 ⊆ z.1)
    have hex : ∀ P : Finset α, ∃ z : Finset α × Finset α, P ∈ D →
        z ∈ C ∧ (z.2, z.1) ∈ C ∧ z.1 ∪ z.2 = P ∧ ¬ z.1 ⊆ z.2 := by
      intro P
      by_cases hP : P ∈ D
      · obtain ⟨hPM, hPI⟩ := Finset.mem_sdiff.mp hP
        obtain ⟨U, hUI, V, hVL, hUA, hVA, hUP, hVP, hj⟩ :=
          minimal_nongenerator_activation_splits_into_two_inactive_generated_rows
            I L A P hL (hAL (hM hPM)) (hmin P hPM) (hne P hPM) hPI
        have hUV : ¬ U ⊆ V := by
          intro h
          apply hVP.2
          rw [← hj]
          exact Finset.union_subset_iff.mpr ⟨h, fun _ hx => hx⟩
        have hVU : ¬ V ⊆ U := by
          intro h
          apply hUP.2
          rw [← hj]
          exact Finset.union_subset_iff.mpr ⟨fun _ hx => hx, h⟩
        refine ⟨(U, V), fun _ => ⟨?_, ?_, hj, hUV⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hUA, hVA⟩,
            Or.inl hUI, hUV, hVU⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hVA, hUA⟩,
            Or.inr hUI, hVU, hUV⟩
      · exact ⟨(∅, ∅), fun h => (hP h).elim⟩
    let f : Finset α → Finset α × Finset α := fun P => Classical.choose (hex P)
    let g : Finset α → Finset α × Finset α := fun P => ((f P).2, (f P).1)
    let j : Finset α × Finset α → Finset α := fun z => z.1 ∪ z.2
    have hs : ∀ P ∈ D, f P ∈ C ∧ g P ∈ C ∧ j (f P) = P ∧ ¬ (f P).1 ⊆ (f P).2 := by
      intro P hP
      exact Classical.choose_spec (hex P) hP
    have hf : ∀ P ∈ D, j (f P) = P := by
      intro P hP
      exact (hs P hP).2.2.1
    have hg : ∀ P ∈ D, j (g P) = P := by
      intro P hP
      change (f P).2 ∪ (f P).1 = P
      rw [Finset.union_comm]
      exact hf P hP
    have hinj : ∀ u : Finset α → Finset α × Finset α,
        (∀ P ∈ D, j (u P) = P) → Set.InjOn u ↑D := by
      intro u hu P hP Q hQ he
      exact ((hu P hP).symm.trans (congrArg j he)).trans (hu Q hQ)
    have hd : Disjoint (D.image f) (D.image g) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨P, hP, hp⟩ := Finset.mem_image.mp hz
      obtain ⟨Q, hQ, hq⟩ := Finset.mem_image.mp hz'
      have he : f P = g Q := hp.trans hq.symm
      have hpq : P = Q := ((hf P hP).symm.trans (congrArg j he)).trans (hg Q hQ)
      subst Q
      have he' : (f P).1 = (f P).2 := congrArg Prod.fst he
      apply (hs P hP).2.2.2
      intro x hx
      rw [← he']
      exact hx
    have hsub : D.image f ∪ D.image g ⊆ C := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hz
        exact (hs P hP).1
      · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hz
        exact (hs P hP).2.1
    change 2 * D.card ≤ C.card
    calc
      2 * D.card = (D.image f ∪ D.image g).card := by
        rw [Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injOn (hinj f hf),
          Finset.card_image_of_injOn (hinj g hg), two_mul]
      _ ≤ C.card := Finset.card_le_card hsub

theorem triple_counterexample_incidence_minimizer (F : Finset (Finset α)) (hc : UC F) (T : Finset α) (hT : T ∈ F) (ht : T.card = 3) (hbad : ¬ Winner F) : ∃ G : Finset (Finset α), UC G ∧ ¬ Winner G ∧ (∃ S ∈ G, S.card = 3) ∧ (∀ S ∈ G, S.Nonempty → 3 ≤ S.card) ∧ (∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) := by
    classical
    let p : ℕ → Prop := fun n =>
      ∃ G : Finset (Finset α), UC G ∧ ¬ Winner G ∧
        (∃ S ∈ G, S.Nonempty ∧ S.card ≤ 3) ∧ (∑ A ∈ G, A.card) = n
    have hex : ∃ n, p n := by
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      exact ⟨∑ A ∈ F, A.card, F, hc, hbad, ⟨T, hT, hne, by omega⟩, rfl⟩
    obtain ⟨G, hG, hno, hs, hw⟩ := Nat.find_spec hex
    have lower : ∀ S ∈ G, S.Nonempty → 3 ≤ S.card := by
      intro S hS hne
      have hp : 0 < S.card := Finset.card_pos.mpr hne
      by_contra hlt
      have hcases : S.card = 1 ∨ S.card = 2 := by omega
      rcases hcases with hone | htwo
      · obtain ⟨x, heq⟩ := Finset.card_eq_one.mp hone
        rw [heq] at hS
        exact hno ⟨x, singleton_abundant G hG x hS⟩
      · obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp htwo
        rw [heq] at hS
        rcases pair_abundant G hG x y hxy hS with hx | hy
        · exact hno ⟨x, hx⟩
        · exact hno ⟨y, hy⟩
    refine ⟨G, hG, hno, ?_, lower, ?_⟩
    · obtain ⟨S, hS, hne, hle⟩ := hs
      exact ⟨S, hS, Nat.le_antisymm hle (lower S hS hne)⟩
    · intro K hK hsmall hbadK
      rw [hw]
      exact Nat.find_min' hex (m := ∑ A ∈ K, A.card) ⟨K, hK, hbadK, hsmall, rfl⟩

theorem triple_failure_forces_simultaneous_twin_exclusion (F : Finset (Finset α)) (hc : UC F) (hbad : ¬ Winner F) (T : Finset α) (hT : T ∈ F) (ht : T.card = 3) : ∀ x ∈ T, ∃ A ∈ F, Disjoint A T ∧ insert x A ∈ F ∧ A ∪ (T.erase x) ∉ F ∧ ∃ y ∈ T.erase x, ∀ B ∈ F, Disjoint B T → insert y B ∈ F → (B \ A).Nonempty := by
    intro x hx
    have hcard : (T.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hx, ht]
    obtain ⟨y, z, hyz, he⟩ := Finset.card_eq_two.mp hcard
    have hxyz : T = {x, y, z} := by
      rw [← he, Finset.insert_erase hx]
    have hd : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
      apply Finset.card_triple_eq_three_iff.mp
      rw [← hxyz]
      exact ht
    have htri : ({y, z, x} : Finset α) ∈ F := by
      have heq : ({y, z, x} : Finset α) = T := by
        rw [hxyz]
        ext a
        simp [or_comm, or_left_comm, or_assoc]
      rw [heq]
      exact hT
    obtain ⟨A, hA, hy, hz, hxa, hins, hmiss⟩ :
        ∃ A ∈ F, y ∉ A ∧ z ∉ A ∧ x ∉ A ∧ insert x A ∈ F ∧ A ∪ {y, z} ∉ F := by
      by_contra hn
      apply hbad
      apply triple_completed_twins_winner F hc y z x hd.1 hd.2.1 htri
      intro A hA hy hz hxa hi
      by_contra hm
      exact hn ⟨A, hA, hy, hz, hxa, hi, hm⟩
    have hdis : Disjoint A T := by
      rw [hxyz]
      apply Finset.disjoint_left.mpr
      intro a ha hat
      simp only [Finset.mem_insert, Finset.mem_singleton] at hat
      rcases hat with rfl | rfl | rfl
      · exact hxa ha
      · exact hy ha
      · exact hz ha
    refine ⟨A, hA, hdis, hins, ?_, ?_⟩
    · rw [he]
      exact hmiss
    · have hex : ∀ w : α, insert w A ∉ F → ∀ B ∈ F, Disjoint B T →
          insert w B ∈ F → (B \ A).Nonempty := by
        intro w hw B hB hdB hi
        apply Finset.sdiff_nonempty.mpr
        intro hsub
        apply hw
        have hu := hc (insert w B) hi A hA
        rw [Finset.insert_union, Finset.union_comm B A, Finset.union_eq_left.mpr hsub] at hu
        exact hu
      rw [he]
      by_cases hya : insert y A ∈ F
      · refine ⟨z, by simp, hex z ?_⟩
        intro hza
        apply hmiss
        have hu := hc (insert y A) hya (insert z A) hza
        rw [Finset.insert_union, Finset.union_comm A (insert z A), Finset.insert_union] at hu
        have heq : A ∪ ({y, z} : Finset α) = insert y (insert z A) := by
          ext a
          simp [or_comm, or_left_comm, or_assoc]
        rw [heq]
        simpa using hu
      · exact ⟨y, by simp, hex y hya⟩

theorem incidence_minimizer_irreducible_deletion_exact_frequency (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (P : Finset α) (hP : P ∈ G) (hne : P.Nonempty) (hPT : P ≠ T) (hirr : ∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P) : Odd G.card ∧ ∃ x : α, x ∉ P ∧ 2 * freq G x + 1 = G.card := by
    have huc : UC (G.erase P) := by
      intro A hA B hB
      obtain ⟨ha, hAG⟩ := Finset.mem_erase.mp hA
      obtain ⟨hb, hBG⟩ := Finset.mem_erase.mp hB
      refine Finset.mem_erase.mpr ⟨?_, hc A hAG B hBG⟩
      intro heq
      exact (hirr A hAG B hBG heq).elim ha hb
    have hsmall : ∃ S ∈ G.erase P, S.Nonempty ∧ S.card ≤ 3 := by
      refine ⟨T, Finset.mem_erase.mpr ⟨Ne.symm hPT, hT⟩, ?_, by omega⟩
      exact Finset.card_pos.mp (by omega)
    have hwin : Winner (G.erase P) := by
      by_contra hn
      have hle := hmin (G.erase P) huc hsmall hn
      have hsum := Finset.sum_erase_add G (fun A : Finset α => A.card) hP
      have hp : 0 < P.card := Finset.card_pos.mpr hne
      omega
    obtain ⟨x, hx⟩ := hwin
    have hlow : 2 * freq G x < G.card := by
      by_contra h
      exact hbad ⟨x, Nat.le_of_not_gt h⟩
    unfold Abundant at hx
    rw [Finset.card_erase_of_mem hP] at hx
    have havoid : x ∉ P := by
      intro hxp
      have hm : P ∈ G.filter (fun A => x ∈ A) :=
        Finset.mem_filter.mpr ⟨hP, hxp⟩
      have hf : freq (G.erase P) x + 1 = freq G x := by
        unfold freq
        rw [Finset.filter_erase, Finset.card_erase_of_mem hm]
        have hp : 0 < (G.filter (fun A => x ∈ A)).card :=
          Finset.card_pos.mpr ⟨P, hm⟩
        omega
      omega
    have hf : freq (G.erase P) x = freq G x := by
      unfold freq
      rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
      intro hm
      exact havoid (Finset.mem_filter.mp hm).2
    have heq : 2 * freq G x + 1 = G.card := by omega
    refine ⟨?_, x, havoid, heq⟩
    exact ⟨freq G x, by omega⟩

theorem triple_single_collision_forces_unique_exceptional_context (F E : Finset (Finset α)) (hc : UC F) (hbad : ¬ Winner F) (T : Finset α) (hT : T ∈ F) (ht : T.card = 3) (x : α) (hx : x ∈ T) (hE : E ⊆ F.filter (fun A => x ∈ A)) (hseed : T ∈ E) (hu : UC ((F \ E) ∪ E.image (fun A => A.erase x))) (hone : (E.filter (fun A => A.erase x ∈ F)).card = 1) : ∃ A ∈ F, Disjoint A T ∧ insert x A ∈ E ∧ A ∪ (T.erase x) ∉ F ∧ ∀ B ∈ F, Disjoint B T → insert x B ∈ F → B ∪ (T.erase x) ∉ F → B = A := by
    have hEx : ∀ C ∈ E, x ∈ C := by
      intro C hC
      exact (Finset.mem_filter.mp (hE hC)).2
    let H := (F \ E) ∪ E.image (fun A => A.erase x)
    have hpair : T.erase x ∈ H := by
      apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_image.mpr ⟨T, hseed, rfl⟩)
    have hforce : ∀ B ∈ F, Disjoint B T → insert x B ∈ F →
        B ∪ (T.erase x) ∉ F → insert x B ∈ E := by
      intro B hB hd hi hm
      have hxb : x ∉ B := by
        intro hb
        exact Finset.disjoint_left.mp hd hb hx
      have hBH : B ∈ H := by
        apply Finset.mem_union.mpr
        exact Or.inl (Finset.mem_sdiff.mpr ⟨hB, fun he => hxb (hEx B he)⟩)
      have hs : B ∪ (T.erase x) ∈ H := hu B hBH (T.erase x) hpair
      rcases Finset.mem_union.mp hs with hsF | hsE
      · exact (hm (Finset.mem_sdiff.mp hsF).1).elim
      obtain ⟨C, hC, he⟩ := Finset.mem_image.mp hsE
      change C.erase x = B ∪ (T.erase x) at he
      have heq : insert x B ∪ (T.erase x) = C := by
        rw [Finset.insert_union, ← he, Finset.insert_erase (hEx C hC)]
      by_contra hn
      have hiH : insert x B ∈ H := by
        apply Finset.mem_union.mpr
        exact Or.inl (Finset.mem_sdiff.mpr ⟨hi, hn⟩)
      have hCH : C ∈ H := by
        rw [← heq]
        exact hu (insert x B) hiH (T.erase x) hpair
      rcases Finset.mem_union.mp hCH with hCF | hCE
      · exact (Finset.mem_sdiff.mp hCF).2 hC
      · obtain ⟨D, hD, heD⟩ := Finset.mem_image.mp hCE
        change D.erase x = C at heD
        have hxc := hEx C hC
        rw [← heD] at hxc
        exact (Finset.mem_erase.mp hxc).1 rfl
    obtain ⟨A, hA, hdA, hiA, hmA, _⟩ :=
      triple_failure_forces_simultaneous_twin_exclusion F hc hbad T hT ht x hx
    have hAE := hforce A hA hdA hiA hmA
    refine ⟨A, hA, hdA, hAE, hmA, ?_⟩
    intro B hB hdB hiB hmB
    obtain ⟨P, hP⟩ := Finset.card_eq_one.mp hone
    have huniq : ∀ D ∈ F, Disjoint D T → insert x D ∈ E → D = P.erase x := by
      intro D hD hdD hDE
      have hxd : x ∉ D := by
        intro h
        exact Finset.disjoint_left.mp hdD h hx
      have hp : insert x D ∈ E.filter (fun C => C.erase x ∈ F) := by
        apply Finset.mem_filter.mpr
        refine ⟨hDE, ?_⟩
        rw [Finset.erase_insert hxd]
        exact hD
      rw [hP] at hp
      have heq := Finset.mem_singleton.mp hp
      rw [← heq, Finset.erase_insert hxd]
    exact (huniq B hB hdB (hforce B hB hdB hiB hmB)).trans
      (huniq A hA hdA hAE).symm

theorem incidence_minimizer_disjoint_irreducible_exact_frequency (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) : Odd G.card ∧ ∃ P ∈ G, P.Nonempty ∧ Disjoint P T ∧ (∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P) ∧ ∃ x : α, x ∉ P ∧ 2 * freq G x + 1 = G.card := by
    obtain ⟨t, htT⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    obtain ⟨D, hD, hd, hins, _⟩ := triple_failure_forces_simultaneous_twin_exclusion G hc hbad T hT ht t htT
    have hneD : D.Nonempty := by
      by_contra hn
      have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      subst D
      exact hbad ⟨t, singleton_abundant G hc t (by simpa using hins)⟩
    have hrow : ∀ n : ℕ, ∀ E ∈ G, E.Nonempty → Disjoint E T → E.card ≤ n →
        ∃ P ∈ G, P.Nonempty ∧ Disjoint P T ∧ (∀ A ∈ G, A.Nonempty → A ⊆ P → P ⊆ A) := by
      intro n
      induction n with
      | zero =>
        intro E hE he hdis hle
        have hp := Finset.card_pos.mpr he
        omega
      | succ n ih =>
        intro E hE he hdis hle
        by_cases hex : ∃ A ∈ G, A.Nonempty ∧ A ⊂ E
        · obtain ⟨A, hA, ha, hs⟩ := hex
          have hlt := Finset.card_lt_card hs
          exact ih A hA ha (Finset.disjoint_of_subset_left hs.1 hdis) (by omega)
        · refine ⟨E, hE, he, hdis, ?_⟩
          intro A hA ha hs
          by_contra hn
          exact hex ⟨A, hA, ha, hs, hn⟩
    obtain ⟨P, hP, hne, hdis, hleast⟩ := hrow D.card D hD hneD hd (by omega)
    have hirr : ∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P := by
      intro A hA B hB hab
      by_cases ha : A = ∅
      · right
        simpa [ha] using hab
      · have hs : A ⊆ P := by
          rw [← hab]
          exact Finset.subset_union_left
        exact Or.inl (Finset.Subset.antisymm hs (hleast A hA (Finset.nonempty_iff_ne_empty.mpr ha) hs))
    have hPT : P ≠ T := by
      intro heq
      have htp : t ∈ P := by
        rw [heq]
        exact htT
      exact Finset.disjoint_left.mp hdis htp htT
    obtain ⟨hodd, x, hx, hf⟩ := incidence_minimizer_irreducible_deletion_exact_frequency G hc hbad hmin T hT ht P hP hne hPT hirr
    exact ⟨hodd, P, hP, hne, hdis, hirr, x, hx, hf⟩

theorem simultaneous_unique_exceptional_upper_irreducible (F : Finset (Finset α)) (hc : UC F) (hbad : ¬ Winner F) (T : Finset α) (hT : T ∈ F) (ht : T.card = 3) (hu : ∀ x ∈ T, ∃! A : Finset α, A ∈ F ∧ Disjoint A T ∧ insert x A ∈ F ∧ A ∪ (T.erase x) ∉ F) (x : α) (hx : x ∈ T) (D : Finset α) (hD : D ∈ F) (hd : Disjoint D T) (hi : insert x D ∈ F) (hm : D ∪ (T.erase x) ∉ F) : ∀ A ∈ F, ∀ B ∈ F, A ∪ B = insert x D → A = insert x D ∨ B = insert x D := by
    have hfull : ∀ C : Finset α, Disjoint C T → C ∪ T ∈ F → C ∉ F → ∀ w ∈ T, insert w C ∈ F := by
      intro C hdC hCT hnC w hw
      by_contra hnw
      have htwo : (T.erase w).card = 2 := by
        rw [Finset.card_erase_of_mem hw, ht]
      obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp htwo
      have hT' : T = insert w ({p,q} : Finset α) := by
        rw [← he, Finset.insert_erase hw]
      have hwp : w ≠ p := by
        intro h
        have h' : w ∈ T.erase w := by rw [he, h]; simp
        exact (Finset.mem_erase.mp h').1 rfl
      have hwq : w ≠ q := by
        intro h
        have h' : w ∈ T.erase w := by rw [he, h]; simp
        exact (Finset.mem_erase.mp h').1 rfl
      obtain ⟨D', ⟨hD', hd', hi', hm'⟩, hu'⟩ := hu w hw
      let N := F.filter (fun A => p ∉ A ∧ q ∉ A)
      let M := F.filter (fun A => p ∈ A ∧ q ∈ A)
      let f : Finset α → Finset α := fun A =>
        if w ∉ A ∧ insert w A ∈ F then A ∪ {p,q} else A ∪ T
      have hdN : ∀ A ∈ N, Disjoint (A.erase w) T := by
        intro A hA
        obtain ⟨_, hp, hq⟩ := Finset.mem_filter.mp hA
        apply Finset.disjoint_left.mpr
        intro a ha hat
        obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
        rw [hT'] at hat
        simp only [Finset.mem_insert, Finset.mem_singleton] at hat
        rcases hat with rfl | rfl | rfl
        · exact hne rfl
        · exact hp ha
        · exact hq ha
      have hrec : ∀ A ∈ N, f A \ T = A.erase w := by
        intro A hA
        have hdA := hdN A hA
        ext a
        constructor
        · intro ha
          obtain ⟨ha, hat⟩ := Finset.mem_sdiff.mp ha
          apply Finset.mem_erase.mpr
          refine ⟨fun h => hat (h.symm ▸ hw), ?_⟩
          unfold f at ha
          split at ha
          · rcases Finset.mem_union.mp ha with ha | ha
            · exact ha
            · exact (hat (by rw [hT']; exact Finset.mem_insert_of_mem ha)).elim
          · exact (Finset.mem_union.mp ha).resolve_right hat
        · intro ha
          apply Finset.mem_sdiff.mpr
          refine ⟨?_, Finset.disjoint_left.mp hdA ha⟩
          unfold f
          split <;> exact Finset.mem_union_left _ (Finset.mem_erase.mp ha).2
      have hmiss : ∀ A ∈ N, f A ≠ C ∪ T := by
        intro A hA hf
        have heq := hrec A hA
        rw [hf] at heq
        have hc' : (C ∪ T) \ T = C := by
          ext a
          constructor
          · intro ha
            obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp ha
            exact (Finset.mem_union.mp ha).resolve_right hn
          · intro ha
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha, Finset.disjoint_left.mp hdC ha⟩
        rw [hc'] at heq
        have ha := (Finset.mem_filter.mp hA).1
        by_cases h : w ∈ A
        · apply hnw
          rw [heq, Finset.insert_erase h]
          exact ha
        · apply hnC
          rw [heq, Finset.erase_eq_of_notMem h]
          exact ha
      have hinj : ∀ A ∈ N, ∀ B ∈ N, f A = f B → A = B := by
        intro A hA B hB hf
        have hab : A.erase w = B.erase w := by rw [← hrec A hA, ← hrec B hB, hf]
        have hcross : ∀ U V : Finset α, U ∈ F → w ∈ U → w ∉ V → U.erase w = V.erase w → f U ≠ f V := by
          intro U V hU hwU hwV huv hfv
          rw [Finset.erase_eq_of_notMem hwV] at huv
          have hiV : insert w V ∈ F := by rw [← huv, Finset.insert_erase hwU]; exact hU
          have hmem : w ∈ f U := by
            unfold f
            rw [if_neg (fun h => h.1 hwU)]
            exact Finset.mem_union_left _ hwU
          rw [hfv] at hmem
          unfold f at hmem
          rw [if_pos ⟨hwV, hiV⟩] at hmem
          simp [hwV, hwp, hwq] at hmem
        by_cases ha : w ∈ A
        · by_cases hb : w ∈ B
          · rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, hab]
          · exact (hcross A B (Finset.mem_filter.mp hA).1 ha hb hab hf).elim
        · by_cases hb : w ∈ B
          · exact (hcross B A (Finset.mem_filter.mp hB).1 hb ha hab.symm hf.symm).elim
          · rw [Finset.erase_eq_of_notMem ha, Finset.erase_eq_of_notMem hb] at hab
            exact hab
      have hle : (N.erase D').card ≤ (M.erase (C ∪ T)).card := by
        apply Finset.card_le_card_of_injOn f
        · intro A hA
          obtain ⟨hne, hAN⟩ := Finset.mem_erase.mp hA
          have ha := (Finset.mem_filter.mp hAN).1
          apply Finset.mem_erase.mpr
          refine ⟨hmiss A hAN, Finset.mem_filter.mpr ?_⟩
          unfold f
          split
          · rename_i h
            have hdA := hdN A hAN
            rw [Finset.erase_eq_of_notMem h.1] at hdA
            have hfA : A ∪ {p,q} ∈ F := by
              by_contra hn
              apply hne
              apply hu'
              exact ⟨ha, hdA, h.2, by rw [he]; exact hn⟩
            exact ⟨hfA, by simp, by simp⟩
          · exact ⟨hc A ha T hT, by rw [hT']; simp, by rw [hT']; simp⟩
        · intro A hA B hB hf
          exact hinj A (Finset.mem_erase.mp hA).2 B (Finset.mem_erase.mp hB).2 hf
      have hCM : C ∪ T ∈ M := by
        exact Finset.mem_filter.mpr ⟨hCT, by rw [hT']; simp, by rw [hT']; simp⟩
      rw [Finset.card_erase_of_mem hCM] at hle
      have hN : N.card ≤ (N.erase D').card + 1 := by
        by_cases h : D' ∈ N
        · rw [Finset.card_erase_of_mem h]; omega
        · rw [Finset.erase_eq_of_notMem h]; omega
      have hM := Finset.card_pos.mpr ⟨_, hCM⟩
      have hp : 2 * freq F p < F.card := Nat.lt_of_not_ge (fun h => hbad ⟨p, h⟩)
      have hq : 2 * freq F q < F.card := Nat.lt_of_not_ge (fun h => hbad ⟨q, h⟩)
      have e₁ : freq F p + (F.filter (fun A => p ∉ A)).card = F.card := by
        unfold freq
        rw [Finset.card_filter_add_card_filter_not]
      have e₂ : ((F.filter (fun A => p ∉ A)).filter (fun A => q ∈ A)).card + N.card = (F.filter (fun A => p ∉ A)).card := by
        unfold N
        rw [← Finset.filter_filter, Finset.card_filter_add_card_filter_not]
      have e₃ : M.card + ((F.filter (fun A => p ∉ A)).filter (fun A => q ∈ A)).card = freq F q := by
        have e := Finset.card_filter_add_card_filter_not (s := F.filter (fun A => q ∈ A)) (fun A => p ∈ A)
        unfold M freq
        simp only [Finset.filter_filter] at e ⊢
        simpa only [and_comm] using e
      omega
    have hsub : ∀ A ∈ F, A ⊆ insert x D → x ∈ A → A = insert x D := by
      intro A hA hs hxa
      let C := A.erase x
      have hCD : C ⊆ D := by
        intro a ha
        obtain ⟨hne, ha⟩ := Finset.mem_erase.mp ha
        exact (Finset.mem_insert.mp (hs ha)).resolve_left hne
      have hdC : Disjoint C T := Finset.disjoint_left.mpr (fun _ ha => Finset.disjoint_left.mp hd (hCD ha))
      have hiC : insert x C ∈ F := by unfold C; rw [Finset.insert_erase hxa]; exact hA
      have hmC : C ∪ T.erase x ∉ F := by
        intro h
        apply hm
        have huC := hc D hD _ h
        rw [← Finset.union_assoc, Finset.union_eq_left.mpr hCD] at huC
        exact huC
      have hC : C ∈ F := by
        by_contra hn
        have hCT : C ∪ T ∈ F := by
          have h := hc _ hiC T hT
          rw [Finset.insert_union, Finset.insert_eq_of_mem (Finset.mem_union_right C hx)] at h
          exact h
        have htwo : (T.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, ht]
        obtain ⟨p, q, _, he⟩ := Finset.card_eq_two.mp htwo
        have hp : p ∈ T := (Finset.mem_erase.mp (show p ∈ T.erase x by rw [he]; simp)).2
        have hq : q ∈ T := (Finset.mem_erase.mp (show q ∈ T.erase x by rw [he]; simp)).2
        have h := hc _ (hfull C hdC hCT hn p hp) _ (hfull C hdC hCT hn q hq)
        apply hmC
        rw [he]
        have eq : C ∪ {p,q} = insert p C ∪ insert q C := by
          ext a
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [eq]
        exact h
      obtain ⟨W, _, hw⟩ := hu x hx
      have heq := (hw C ⟨hC, hdC, hiC, hmC⟩).trans (hw D ⟨hD, hd, hi, hm⟩).symm
      rw [← heq]
      exact (Finset.insert_erase hxa).symm
    intro A hA B hB he
    have hs := Finset.union_subset_iff.mp (show A ∪ B ⊆ insert x D by rw [he])
    have hxU : x ∈ A ∪ B := by rw [he]; simp
    rcases Finset.mem_union.mp hxU with ha | hb
    · exact Or.inl (hsub A hA hs.1 ha)
    · exact Or.inr (hsub B hB hs.2 hb)

theorem triple_unique_exceptions_force_empty_trace (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (huniq : ∀ x ∈ T, ∃ A ∈ G, Disjoint A T ∧ insert x A ∈ G ∧ A ∪ (T.erase x) ∉ G ∧ ∀ B ∈ G, Disjoint B T → insert x B ∈ G → B ∪ (T.erase x) ∉ G → B = A) : ∀ D ∈ G, D \ T ∈ G := by
    intro D hD
    let C := D \ T
    have hd : Disjoint C T := by
      exact Finset.disjoint_left.mpr (fun a ha => (Finset.mem_sdiff.mp ha).2)
    have hfull : C ∪ T ∈ G := by
      have he : C ∪ T = D ∪ T := by
        ext a
        simp only [C, Finset.mem_union, Finset.mem_sdiff]
        tauto
      rw [he]
      exact hc D hD T hT
    change C ∈ G
    by_contra hn
    have aux : ∀ x ∈ T, insert x C ∈ G ∧ C ∪ T.erase x ∉ G := by
      intro x hx
      obtain ⟨A, hA, ha, hi, hm, hu⟩ := huniq x hx
      have hp : (T.erase x).card = 2 := by
        rw [Finset.card_erase_of_mem hx, ht]
      obtain ⟨y, z, hyz, he⟩ := Finset.card_eq_two.mp hp
      have htx : T = insert x {y,z} := by
        rw [← he, Finset.insert_erase hx]
      have hxy : x ≠ y := by
        intro e
        have h : x ∈ T.erase x := by rw [he, e]; simp
        exact Finset.notMem_erase x T h
      have hxz : x ≠ z := by
        intro e
        have h : x ∈ T.erase x := by rw [he, e]; simp
        exact Finset.notMem_erase x T h
      let L := G.filter (fun B => y ∉ B ∧ z ∉ B)
      let R := G.filter (fun B => y ∈ B ∧ z ∈ B)
      have hcount : R.card < L.card := by
        have fy : 2 * freq G y < G.card := Nat.lt_of_not_ge (fun h => hbad ⟨y,h⟩)
        have fz : 2 * freq G z < G.card := Nat.lt_of_not_ge (fun h => hbad ⟨z,h⟩)
        unfold freq at fy fz
        have e1 := Finset.card_filter_add_card_filter_not (s := G) (fun B => y ∈ B)
        have e2 := Finset.card_filter_add_card_filter_not (s := G.filter (fun B => y ∉ B)) (fun B => z ∈ B)
        have e3 := Finset.card_filter_add_card_filter_not (s := G.filter (fun B => z ∈ B)) (fun B => y ∈ B)
        simp only [Finset.filter_filter] at e2 e3
        have ee : (G.filter (fun B => z ∈ B ∧ y ∉ B)) = G.filter (fun B => y ∉ B ∧ z ∈ B) := by
          ext B
          simp [and_comm]
        have er : (G.filter (fun B => z ∈ B ∧ y ∈ B)) = R := by
          ext B
          simp [R, and_comm]
        rw [ee, er] at e3
        unfold L
        omega
      have hlow : ∀ B ∈ L, B \ T = B.erase x := by
        intro B hb
        obtain ⟨_, byy, bzz⟩ := Finset.mem_filter.mp hb
        ext a
        rw [Finset.mem_sdiff, Finset.mem_erase, htx]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h, h'⟩
          exact ⟨fun e => h' (Or.inl e), h⟩
        · rintro ⟨h, h'⟩
          refine ⟨h', ?_⟩
          rintro (e | e | e)
          · exact h e
          · exact byy (e ▸ h')
          · exact bzz (e ▸ h')
      have hAL : A ∈ L := by
        refine Finset.mem_filter.mpr ⟨hA, ?_, ?_⟩
        · exact fun h => Finset.disjoint_left.mp ha h (by rw [htx]; simp)
        · exact fun h => Finset.disjoint_left.mp ha h (by rw [htx]; simp)
      let f := fun B : Finset α => if B ∪ T.erase x ∈ G then B ∪ T.erase x else B ∪ T
      have hf : ∀ B ∈ L, f B ∈ R ∧ B ⊆ f B ∧ f B ⊆ B ∪ T := by
        intro B hb
        have bg := (Finset.mem_filter.mp hb).1
        have sy : y ∈ T.erase x := by rw [he]; simp
        have sz : z ∈ T.erase x := by rw [he]; simp
        have ss := Finset.erase_subset x T
        unfold f
        split
        · rename_i h
          exact ⟨Finset.mem_filter.mpr ⟨h, Finset.mem_union_right _ sy, Finset.mem_union_right _ sz⟩, Finset.subset_union_left, Finset.union_subset_union (Finset.Subset.refl _) ss⟩
        · exact ⟨Finset.mem_filter.mpr ⟨hc B bg T hT, Finset.mem_union_right _ (ss sy), Finset.mem_union_right _ (ss sz)⟩, Finset.subset_union_left, Finset.Subset.refl _⟩
      have hout : ∀ B ∈ L, f B \ T = B.erase x := by
        intro B hb
        rw [← hlow B hb]
        obtain ⟨_, hs, ht'⟩ := hf B hb
        ext a
        simp only [Finset.mem_sdiff]
        exact ⟨fun h => ⟨(Finset.mem_union.mp (ht' h.1)).resolve_right h.2, h.2⟩, fun h => ⟨hs h.1, h.2⟩⟩
      have hmix : ∀ B ∈ L, ∀ E ∈ L, x ∉ B → x ∈ E → f B = f E → B = A := by
        intro B hb E he' bx ex eq
        have be : B = E.erase x := by
          rw [← hout E he', ← eq, hout B hb, Finset.erase_eq_of_notMem bx]
        have bd : Disjoint B T := by
          have eb := hlow B hb
          rw [Finset.erase_eq_of_notMem bx] at eb
          exact Finset.disjoint_left.mpr (fun a h => (Finset.mem_sdiff.mp (show a ∈ B \ T by rw [eb]; exact h)).2)
        apply hu B (Finset.mem_filter.mp hb).1 bd
        · rw [be, Finset.insert_erase ex]
          exact (Finset.mem_filter.mp he').1
        · intro h
          have xf : x ∈ f B := by rw [eq]; exact (hf E he').2.1 ex
          simp only [f, if_pos h, Finset.mem_union, Finset.notMem_erase, or_false] at xf
          exact bx xf
      have inj : Set.InjOn f ↑(L.erase A) := by
        intro B hb E he' eq
        obtain ⟨bn, bl⟩ := Finset.mem_erase.mp hb
        obtain ⟨en, el⟩ := Finset.mem_erase.mp he'
        have ee : B.erase x = E.erase x := by rw [← hout B bl, ← hout E el, eq]
        by_cases bx : x ∈ B
        · by_cases ex : x ∈ E
          · exact (Finset.insert_erase bx).symm.trans ((congrArg (insert x) ee).trans (Finset.insert_erase ex))
          · exact False.elim (en (hmix E el B bl ex bx eq.symm))
        · by_cases ex : x ∈ E
          · exact False.elim (bn (hmix B bl E el bx ex eq))
          · rwa [Finset.erase_eq_of_notMem bx, Finset.erase_eq_of_notMem ex] at ee
      have sur : ∀ Y ∈ R, ∃ B ∈ L, f B = Y := by
        intro Y hy
        by_contra h
        have le : (L.erase A).card ≤ (R.erase Y).card := by
          apply Finset.card_le_card_of_injOn f _ inj
          intro B hb
          have bl := (Finset.mem_erase.mp hb).2
          exact Finset.mem_erase.mpr ⟨fun e => h ⟨B,bl,e⟩, (hf B bl).1⟩
        rw [Finset.card_erase_of_mem hAL, Finset.card_erase_of_mem hy] at le
        have pos := Finset.card_pos.mpr ⟨Y,hy⟩
        omega
      have pre : ∀ Y ∈ R, Y \ T = C → insert x C ∈ G ∧ x ∈ Y := by
        intro Y hy ey
        obtain ⟨B,bl,eq⟩ := sur Y hy
        have eb : B.erase x = C := by rw [← hout B bl, eq, ey]
        have bg := (Finset.mem_filter.mp bl).1
        have bx : x ∈ B := by
          by_contra b
          rw [Finset.erase_eq_of_notMem b] at eb
          exact hn (eb ▸ bg)
        constructor
        · rw [← eb, Finset.insert_erase bx]
          exact bg
        · rw [← eq]
          exact (hf B bl).2.1 bx
      have ctx : ∀ S : Finset α, S ⊆ T → (C ∪ S) \ T = C := by
        intro S hs
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun h => h.1.resolve_right (fun e => h.2 (hs e)), fun h => ⟨Or.inl h, Finset.disjoint_left.mp hd h⟩⟩
      have yy : y ∈ T.erase x := by rw [he]; simp
      have zz : z ∈ T.erase x := by rw [he]; simp
      have ss := Finset.erase_subset x T
      constructor
      · exact (pre _ (Finset.mem_filter.mpr ⟨hfull, Finset.mem_union_right _ (ss yy), Finset.mem_union_right _ (ss zz)⟩) (ctx T (Finset.Subset.refl _))).1
      · intro h
        have xx := (pre _ (Finset.mem_filter.mpr ⟨h, Finset.mem_union_right _ yy, Finset.mem_union_right _ zz⟩) (ctx _ ss)).2
        exact (Finset.mem_union.mp xx).elim (fun e => Finset.disjoint_left.mp hd e hx) (Finset.notMem_erase x T)
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    have hp : (T.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, ht]
    obtain ⟨y,z,_,he⟩ := Finset.card_eq_two.mp hp
    have hy : y ∈ T := Finset.mem_of_mem_erase (by rw [he]; simp : y ∈ T.erase x)
    have hz : z ∈ T := Finset.mem_of_mem_erase (by rw [he]; simp : z ∈ T.erase x)
    apply (aux x hx).2
    have e : C ∪ T.erase x = insert y C ∪ insert z C := by
      rw [he]
      ext a
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    rw [e]
    exact hc _ (aux y hy).1 _ (aux z hz).1

theorem incidence_minimizer_two_irreducibles_common_omitted_point (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (P Q : Finset α) (hP : P ∈ G) (hQ : Q ∈ G) (hp : P.Nonempty) (hq : Q.Nonempty) (hpT : P ≠ T) (hqT : Q ≠ T) (hpq : P ≠ Q) (hirrP : ∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P) (hirrQ : ∀ A ∈ G, ∀ B ∈ G, A ∪ B = Q → A = Q ∨ B = Q) : ∃ x : α, x ∉ P ∪ Q ∧ 2 * freq G x + 1 = G.card := by
    obtain ⟨⟨k, hk⟩, _⟩ := incidence_minimizer_irreducible_deletion_exact_frequency G hc hbad hmin T hT ht P hP hp hpT hirrP
    have hQ' : Q ∈ G.erase P := Finset.mem_erase.mpr ⟨Ne.symm hpq, hQ⟩
    let K := (G.erase P).erase Q
    have hmem (A : Finset α) : A ∈ K ↔ A ≠ Q ∧ A ≠ P ∧ A ∈ G := by
      simp only [K, Finset.mem_erase]
    have huc : UC K := by
      intro A hA B hB
      obtain ⟨haq, hap, hag⟩ := (hmem A).mp hA
      obtain ⟨hbq, hbp, hbg⟩ := (hmem B).mp hB
      refine (hmem (A ∪ B)).mpr ⟨?_, ?_, hc A hag B hbg⟩
      · intro he
        exact (hirrQ A hag B hbg he).elim haq hbq
      · intro he
        exact (hirrP A hag B hbg he).elim hap hbp
    have hsmall : ∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3 := by
      refine ⟨T, (hmem T).mpr ⟨Ne.symm hqT, Ne.symm hpT, hT⟩, ?_, le_of_eq ht⟩
      exact Finset.card_pos.mp (by omega)
    have hwin : Winner K := by
      by_contra hn
      have hle := hmin K huc hsmall hn
      have hsP := Finset.sum_erase_add G (fun A : Finset α => A.card) hP
      have hsQ := Finset.sum_erase_add (G.erase P) (fun A : Finset α => A.card) hQ'
      change (∑ A ∈ K, A.card) + Q.card = ∑ A ∈ G.erase P, A.card at hsQ
      have hposP := Finset.card_pos.mpr hp
      have hposQ := Finset.card_pos.mpr hq
      omega
    obtain ⟨x, hx⟩ := hwin
    unfold Abundant at hx
    have hcard : K.card = G.card - 1 - 1 := by
      unfold K
      rw [Finset.card_erase_of_mem hQ', Finset.card_erase_of_mem hP]
    have hrare : 2 * freq G x < G.card := Nat.lt_of_not_ge (fun h => hbad ⟨x, h⟩)
    have hsub : K.filter (fun A => x ∈ A) ⊆ G.filter (fun A => x ∈ A) := by
      intro A hA
      obtain ⟨ha, hxa⟩ := Finset.mem_filter.mp hA
      exact Finset.mem_filter.mpr ⟨((hmem A).mp ha).2.2, hxa⟩
    have hle : freq K x ≤ freq G x := Finset.card_le_card hsub
    have heq : freq K x = freq G x := by omega
    have hfilt : K.filter (fun A => x ∈ A) = G.filter (fun A => x ∈ A) := by
      exact Finset.eq_of_subset_of_card_le hsub (le_of_eq heq.symm)
    refine ⟨x, ?_, by omega⟩
    intro hxin
    rcases Finset.mem_union.mp hxin with hxp | hxq
    · have ha : P ∈ G.filter (fun A => x ∈ A) := Finset.mem_filter.mpr ⟨hP, hxp⟩
      rw [← hfilt] at ha
      exact ((hmem P).mp (Finset.mem_filter.mp ha).1).2.1 rfl
    · have ha : Q ∈ G.filter (fun A => x ∈ A) := Finset.mem_filter.mpr ⟨hQ, hxq⟩
      rw [← hfilt] at ha
      exact ((hmem Q).mp (Finset.mem_filter.mp ha).1).1 rfl

theorem incidence_minimizer_no_exterior_unique_small_member (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ x : α, x ∉ T → 2 * freq G x + 1 ≠ G.card) : ∀ S ∈ G, S.Nonempty → S.card ≤ 3 → S = T := by
    have hlarge : ∀ A ∈ G, A.Nonempty → 3 ≤ A.card := by
      intro A hA hn
      have hpos := Finset.card_pos.mpr hn
      have hne1 : A.card ≠ 1 := by
        intro he
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp he
        rw [hx] at hA
        exact hbad ⟨x, singleton_abundant G hc x hA⟩
      have hne2 : A.card ≠ 2 := by
        intro he
        obtain ⟨x, y, hxy, ha⟩ := Finset.card_eq_two.mp he
        rw [ha] at hA
        rcases pair_abundant G hc x y hxy hA with h | h
        · exact hbad ⟨x, h⟩
        · exact hbad ⟨y, h⟩
      omega
    have hirr : ∀ A ∈ G, ∀ B ∈ G, A ∪ B = T → A = T ∨ B = T := by
      intro A hA B hB he
      by_cases ha : A = ∅
      · right
        simpa [ha] using he
      · left
        have hsub : A ⊆ T := by
          rw [← he]
          exact Finset.subset_union_left
        have hge := hlarge A hA (Finset.nonempty_iff_ne_empty.mpr ha)
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
    intro S hS hn hs
    have hge := hlarge S hS hn
    have hs3 : S.card = 3 := by omega
    have htne : T.Nonempty := Finset.card_pos.mp (by omega)
    by_contra hne
    obtain ⟨_, x, hx, he⟩ := incidence_minimizer_irreducible_deletion_exact_frequency G hc hbad hmin S hS hs3 T hT htne (Ne.symm hne) hirr
    exact hno x hx he

theorem incidence_minimizer_no_exterior_double_deletion_nonwinner (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ x : α, x ∉ T → 2 * freq G x + 1 ≠ G.card) (P : Finset α) (hP : P ∈ G) (hp : P ≠ T) (hirr : ∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P) : UC ((G.erase T).erase P) ∧ ¬ Winner ((G.erase T).erase P) := by
    have huniq := incidence_minimizer_no_exterior_unique_small_member G hc hbad hmin T hT ht hno
    have hirrT : ∀ A ∈ G, ∀ B ∈ G, A ∪ B = T → A = T ∨ B = T := by
      intro A hA B hB he
      by_cases ha : A = ∅
      · right
        simpa [ha] using he
      · left
        have hsub : A ⊆ T := by
          rw [← he]
          exact Finset.subset_union_left
        have hle := Finset.card_le_card hsub
        exact huniq A hA (Finset.nonempty_iff_ne_empty.mpr ha) (by omega)
    have hPe : P ∈ G.erase T := Finset.mem_erase.mpr ⟨hp, hP⟩
    constructor
    · intro A hA B hB
      obtain ⟨haP, ha⟩ := Finset.mem_erase.mp hA
      obtain ⟨hbP, hb⟩ := Finset.mem_erase.mp hB
      obtain ⟨haT, haG⟩ := Finset.mem_erase.mp ha
      obtain ⟨hbT, hbG⟩ := Finset.mem_erase.mp hb
      apply Finset.mem_erase.mpr
      constructor
      · intro he
        rcases hirr A haG B hbG he with h | h
        · exact haP h
        · exact hbP h
      · apply Finset.mem_erase.mpr
        constructor
        · intro he
          rcases hirrT A haG B hbG he with h | h
          · exact haT h
          · exact hbT h
        · exact hc A haG B hbG
    · obtain ⟨hodd, _⟩ := incidence_minimizer_disjoint_irreducible_exact_frequency G hc hbad hmin T hT ht
      obtain ⟨k, hk⟩ := hodd
      have hpos : 0 < (G.erase T).card := Finset.card_pos.mpr ⟨P, hPe⟩
      rw [Finset.card_erase_of_mem hT] at hpos
      rintro ⟨x, hx⟩
      unfold Abundant at hx
      rw [Finset.card_erase_of_mem hPe, Finset.card_erase_of_mem hT] at hx
      have hlt : 2 * freq G x < G.card := by
        apply Nat.lt_of_not_ge
        intro h
        exact hbad ⟨x, h⟩
      have hle : freq ((G.erase T).erase P) x ≤ freq (G.erase T) x := by
        unfold freq
        rw [Finset.filter_erase]
        exact Finset.card_le_card (Finset.erase_subset _ _)
      by_cases hxt : x ∈ T
      · have hmem : T ∈ G.filter (fun A => x ∈ A) := Finset.mem_filter.mpr ⟨hT, hxt⟩
        have hdrop : freq (G.erase T) x = freq G x - 1 := by
          unfold freq
          rw [Finset.filter_erase, Finset.card_erase_of_mem hmem]
        omega
      · have hne := hno x hxt
        have hleT : freq (G.erase T) x ≤ freq G x := by
          unfold freq
          rw [Finset.filter_erase]
          exact Finset.card_le_card (Finset.erase_subset _ _)
        omega

theorem incidence_minimizer_singleton_trace_common_omission (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ x : α, x ∉ T → 2 * freq G x + 1 ≠ G.card) (x : α) (hx : x ∈ T) : ∃ P ∈ G, P ∩ T = {x} ∧ (∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P) ∧ ∀ Q ∈ G, Q.Nonempty → x ∉ Q → (∀ A ∈ G, ∀ B ∈ G, A ∪ B = Q → A = Q ∨ B = Q) → ∃ y ∈ T.erase x, y ∉ Q ∧ 2 * freq G y + 1 = G.card := by
    classical
    obtain ⟨D, _, hd, hi, _⟩ := triple_failure_forces_simultaneous_twin_exclusion G hc hbad T hT ht x hx
    have hex : ∃ n : ℕ, ∃ P ∈ G, x ∈ P ∧ P ⊆ insert x D ∧ P.card = n := by
      exact ⟨(insert x D).card, insert x D, hi, Finset.mem_insert_self _ _, fun _ h => h, rfl⟩
    obtain ⟨P, hP, hxp, hsub, hcard⟩ := Nat.find_spec hex
    have hleast : ∀ A ∈ G, x ∈ A → A ⊆ P → A = P := by
      intro A hA hxa hap
      have hle : Nat.find hex ≤ A.card := by
        apply Nat.find_min' hex
        exact ⟨A, hA, hxa, fun _ ha => hsub (hap ha), rfl⟩
      apply Finset.eq_of_subset_of_card_le hap
      rw [hcard]
      exact hle
    have htrace : P ∩ T = {x} := by
      ext y
      rw [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyP, hyT⟩
        rcases Finset.mem_insert.mp (hsub hyP) with he | hyD
        · exact he
        · exact (Finset.disjoint_left.mp hd hyD hyT).elim
      · intro he
        rw [he]
        exact ⟨hxp, hx⟩
    have hpT : P ≠ T := by
      intro he
      have hsing : T = {x} := by
        simpa [he] using htrace
      rw [hsing, Finset.card_singleton] at ht
      omega
    have hirr : ∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P := by
      intro A hA B hB he
      have hxu : x ∈ A ∪ B := by
        rw [he]
        exact hxp
      rcases Finset.mem_union.mp hxu with hxa | hxb
      · left
        apply hleast A hA hxa
        rw [← he]
        exact Finset.subset_union_left
      · right
        apply hleast B hB hxb
        rw [← he]
        exact Finset.subset_union_right
    refine ⟨P, hP, htrace, hirr, ?_⟩
    intro Q hQ hq hxQ hirrQ
    have hqT : Q ≠ T := by
      intro he
      apply hxQ
      rw [he]
      exact hx
    have hpq : P ≠ Q := by
      intro he
      apply hxQ
      rw [← he]
      exact hxp
    obtain ⟨y, hym, hyf⟩ := incidence_minimizer_two_irreducibles_common_omitted_point G hc hbad hmin T hT ht P Q hP hQ ⟨x, hxp⟩ hq hpT hqT hpq hirr hirrQ
    have hyT : y ∈ T := by
      by_contra hy
      exact hno y hy hyf
    have hyx : y ≠ x := by
      intro he
      apply hym
      rw [he]
      exact Finset.mem_union.mpr (Or.inl hxp)
    refine ⟨y, Finset.mem_erase.mpr ⟨hyx, hyT⟩, ?_, hyf⟩
    intro hyQ
    exact hym (Finset.mem_union.mpr (Or.inr hyQ))

theorem incidence_minimizer_simultaneous_twin_frequency_deficit (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) : ∀ x ∈ T, ∃ y ∈ T.erase x, (G.filter (fun A => x ∉ A ∧ insert x A ∈ G ∧ y ∈ A)).card + (G.card - 2 * freq G y) ≤ (G.filter (fun A => x ∉ A ∧ insert x A ∈ G ∧ y ∉ A)).card := by
    intro x hx
    let e : Finset α → Finset α := fun A => A.erase x
    have hcount : ∀ H : Finset (Finset α),
        (H.image e).card + (H.filter (fun A => x ∉ A ∧ insert x A ∈ H)).card = H.card := by
      intro H
      let U := H.filter (fun A => x ∈ A)
      let L := H.filter (fun A => x ∉ A)
      have hi : Set.InjOn e (↑U : Set (Finset α)) := by
        intro A hA B hB he
        have ha : x ∈ A := (Finset.mem_filter.mp (show A ∈ U from hA)).2
        have hb : x ∈ B := (Finset.mem_filter.mp (show B ∈ U from hB)).2
        change A.erase x = B.erase x at he
        calc
          A = insert x (A.erase x) := (Finset.insert_erase ha).symm
          _ = insert x (B.erase x) := by rw [he]
          _ = B := Finset.insert_erase hb
      have hu : U.image e ∪ L = H.image e := by
        ext A
        constructor
        · intro hA
          rcases Finset.mem_union.mp hA with hA | hA
          · obtain ⟨B, hB, he⟩ := Finset.mem_image.mp hA
            exact Finset.mem_image.mpr ⟨B, (Finset.mem_filter.mp hB).1, he⟩
          · obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hA
            exact Finset.mem_image.mpr ⟨A, ha, Finset.erase_eq_of_notMem hn⟩
        · intro hA
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
          by_cases hb : x ∈ B
          · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hb⟩, rfl⟩)
          · refine Finset.mem_union_right _ ?_
            change B.erase x ∈ L
            rw [Finset.erase_eq_of_notMem hb]
            exact Finset.mem_filter.mpr ⟨hB, hb⟩
      have hint : U.image e ∩ L = H.filter (fun A => x ∉ A ∧ insert x A ∈ H) := by
        ext A
        constructor
        · intro hA
          obtain ⟨hiA, hlA⟩ := Finset.mem_inter.mp hA
          obtain ⟨ha, hn⟩ := Finset.mem_filter.mp hlA
          obtain ⟨B, hB, he⟩ := Finset.mem_image.mp hiA
          obtain ⟨hb, hxb⟩ := Finset.mem_filter.mp hB
          refine Finset.mem_filter.mpr ⟨ha, hn, ?_⟩
          change B.erase x = A at he
          rw [← he, Finset.insert_erase hxb]
          exact hb
        · intro hA
          obtain ⟨ha, hn, hiA⟩ := Finset.mem_filter.mp hA
          apply Finset.mem_inter.mpr
          refine ⟨Finset.mem_image.mpr ⟨insert x A, ?_, ?_⟩, Finset.mem_filter.mpr ⟨ha, hn⟩⟩
          · exact Finset.mem_filter.mpr ⟨hiA, Finset.mem_insert_self _ _⟩
          · change (insert x A).erase x = A
            ext a
            by_cases ha' : a = x
            · subst a
              simp [hn]
            · simp [ha']
      have hc' := Finset.card_union_add_card_inter (U.image e) L
      rw [hu, hint, Finset.card_image_of_injOn hi] at hc'
      exact hc'.trans (Finset.card_filter_add_card_filter_not (s := H) (fun A => x ∈ A))
    have huc : UC (G.image e) := by
      intro A hA B hB
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
      exact Finset.mem_image.mpr ⟨C ∪ D, hc C hC D hD, Finset.erase_union_distrib C D x⟩
    have htwo : (T.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hx, ht]
    obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp htwo
    have hpqG : ({p,q} : Finset α) ∈ G.image e := Finset.mem_image.mpr ⟨T, hT, he⟩
    have hwin : ∃ y ∈ T.erase x, Abundant (G.image e) y := by
      rw [he]
      rcases pair_abundant (G.image e) huc p q hpq hpqG with hp | hq
      · exact ⟨p, by simp, hp⟩
      · exact ⟨q, by simp, hq⟩
    obtain ⟨y, hy, hw⟩ := hwin
    refine ⟨y, hy, ?_⟩
    have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
    let D := G.filter (fun A => x ∉ A ∧ insert x A ∈ G)
    have hyimg : (G.filter (fun A => y ∈ A)).image e = (G.image e).filter (fun A => y ∈ A) := by
      ext A
      constructor
      · intro hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hb, hyb⟩ := Finset.mem_filter.mp hB
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨B, hb, rfl⟩, Finset.mem_erase.mpr ⟨hyx, hyb⟩⟩
      · intro hA
        obtain ⟨ha, hya⟩ := Finset.mem_filter.mp hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ha
        change y ∈ B.erase x at hya
        exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, (Finset.mem_erase.mp hya).2⟩, rfl⟩
    have hyfilter : (G.filter (fun A => y ∈ A)).filter (fun A => x ∉ A ∧ insert x A ∈ G.filter (fun B => y ∈ B)) = D.filter (fun A => y ∈ A) := by
      ext A
      simp only [D, Finset.mem_filter, Finset.mem_insert, hyx, false_or]
      constructor
      · rintro ⟨⟨ha, hya⟩, hn, hiA, _⟩
        exact ⟨⟨ha, hn, hiA⟩, hya⟩
      · rintro ⟨⟨ha, hn, hiA⟩, hya⟩
        exact ⟨⟨ha, hya⟩, hn, hiA, hya⟩
    have hin : D.filter (fun A => y ∈ A) = G.filter (fun A => x ∉ A ∧ insert x A ∈ G ∧ y ∈ A) := by
      ext A
      simp only [D, Finset.mem_filter, and_assoc]
    have hout : D.filter (fun A => y ∉ A) = G.filter (fun A => x ∉ A ∧ insert x A ∈ G ∧ y ∉ A) := by
      ext A
      simp only [D, Finset.mem_filter, and_assoc]
    have htotal : (G.image e).card + D.card = G.card := hcount G
    have hf := hcount (G.filter (fun A => y ∈ A))
    rw [hyimg, hyfilter] at hf
    have hsplit := Finset.card_filter_add_card_filter_not (s := D) (fun A => y ∈ A)
    have hlt : 2 * freq G y < G.card := by
      apply Nat.lt_of_not_ge
      intro h
      exact hbad ⟨y, h⟩
    rw [← hin, ← hout]
    unfold Abundant freq at hw
    unfold freq at hlt ⊢
    omega

theorem incidence_minimizer_no_exterior_pair_trace_split (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ x : α, x ∉ T → 2 * freq G x + 1 ≠ G.card) (x y : α) (hne : x ≠ y) (P : Finset α) (hP : P ∈ G) (hp : P ∩ T = {x,y}) : ∃ A ∈ G, ∃ B ∈ G, A ∩ T = {x} ∧ B ∩ T = {y} ∧ A ∪ B = P := by
    classical
    have hpair : ({x,y} : Finset α).card = 2 := by
      simp [hne]
    have hlt : ({x,y} : Finset α).card < T.card := by
      omega
    obtain ⟨z, hz, hzxy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hxy : ∀ a ∈ ({x,y} : Finset α), a ∈ P ∧ a ∈ T := by
      intro a ha
      apply Finset.mem_inter.mp
      rw [hp]
      exact ha
    have htail : ({x,y} : Finset α) = T.erase z := by
      apply Finset.eq_of_subset_of_card_le
      · intro a ha
        refine Finset.mem_erase.mpr ⟨?_, (hxy a ha).2⟩
        intro he
        apply hzxy
        rw [← he]
        exact ha
      · rw [Finset.card_erase_of_mem hz]
        omega
    have hzP : z ∉ P := by
      intro h
      apply hzxy
      rw [← hp]
      exact Finset.mem_inter.mpr ⟨h, hz⟩
    obtain ⟨_, _, _, _, homit⟩ := incidence_minimizer_singleton_trace_common_omission G hc hbad hmin T hT ht hno z hz
    have cover : ∀ a ∈ P, ∃ Q ∈ G, Q ⊆ P ∧ a ∈ Q ∧ (x ∉ Q ∨ y ∉ Q) := by
      intro a ha
      have hex : ∃ n : ℕ, ∃ Q ∈ G, a ∈ Q ∧ Q ⊆ P ∧ Q.card = n := by
        exact ⟨P.card, P, hP, ha, fun _ h => h, rfl⟩
      obtain ⟨Q, hQ, haQ, hQP, hcard⟩ := Nat.find_spec hex
      have hleast : ∀ R ∈ G, a ∈ R → R ⊆ Q → R = Q := by
        intro R hR haR hRQ
        have hle : Nat.find hex ≤ R.card := by
          apply Nat.find_min' hex
          exact ⟨R, hR, haR, fun _ h => hQP (hRQ h), rfl⟩
        apply Finset.eq_of_subset_of_card_le hRQ
        rw [hcard]
        exact hle
      have hirr : ∀ R ∈ G, ∀ S ∈ G, R ∪ S = Q → R = Q ∨ S = Q := by
        intro R hR S hS he
        have hau : a ∈ R ∪ S := by
          rw [he]
          exact haQ
        rcases Finset.mem_union.mp hau with haR | haS
        · left
          apply hleast R hR haR
          rw [← he]
          exact Finset.subset_union_left
        · right
          apply hleast S hS haS
          rw [← he]
          exact Finset.subset_union_right
      obtain ⟨w, hw, hwQ, _⟩ := homit Q hQ ⟨a, haQ⟩ (fun h => hzP (hQP h)) hirr
      rw [← htail] at hw
      refine ⟨Q, hQ, hQP, haQ, ?_⟩
      rcases Finset.mem_insert.mp hw with he | he
      · left
        rw [← he]
        exact hwQ
      · right
        rw [← Finset.mem_singleton.mp he]
        exact hwQ
    have largest : ∀ b : α, (∃ R ∈ G, R ⊆ P ∧ b ∉ R) →
        ∃ A ∈ G, A ⊆ P ∧ b ∉ A ∧ ∀ Q ∈ G, Q ⊆ P → b ∉ Q → Q ⊆ A := by
      intro b hb
      obtain ⟨R, hR, hRP, hbR⟩ := hb
      have hex : ∃ n : ℕ, ∃ A ∈ G, A ⊆ P ∧ b ∉ A ∧ P.card - A.card = n := by
        exact ⟨P.card - R.card, R, hR, hRP, hbR, rfl⟩
      obtain ⟨A, hA, hAP, hbA, hcard⟩ := Nat.find_spec hex
      refine ⟨A, hA, hAP, hbA, ?_⟩
      intro Q hQ hQP hbQ
      have hu : A ∪ Q ⊆ P := Finset.union_subset hAP hQP
      have hbu : b ∉ A ∪ Q := by
        intro h
        exact (Finset.mem_union.mp h).elim hbA hbQ
      have hle : Nat.find hex ≤ P.card - (A ∪ Q).card := by
        apply Nat.find_min' hex
        exact ⟨A ∪ Q, hc A hA Q hQ, hu, hbu, rfl⟩
      have hbound : (A ∪ Q).card ≤ P.card := Finset.card_le_card hu
      have he : A = A ∪ Q := by
        apply Finset.eq_of_subset_of_card_le Finset.subset_union_left
        omega
      rw [he]
      exact Finset.subset_union_right
    have hx := hxy x (by simp)
    have hy := hxy y (by simp)
    obtain ⟨U, hU, hUP, hxU, hoU⟩ := cover x hx.1
    obtain ⟨V, hV, hVP, hyV, hoV⟩ := cover y hy.1
    have hyU : y ∉ U := hoU.resolve_left (fun h => h hxU)
    have hxV : x ∉ V := hoV.resolve_right (fun h => h hyV)
    obtain ⟨A, hA, hAP, hyA, hmaxA⟩ := largest y ⟨U, hU, hUP, hyU⟩
    obtain ⟨B, hB, hBP, hxB, hmaxB⟩ := largest x ⟨V, hV, hVP, hxV⟩
    have hxA : x ∈ A := hmaxA U hU hUP hyU hxU
    have hyB : y ∈ B := hmaxB V hV hVP hxV hyV
    refine ⟨A, hA, B, hB, ?_, ?_, ?_⟩
    · ext a
      rw [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨haA, haT⟩
        have ha : a ∈ ({x,y} : Finset α) := by
          rw [← hp]
          exact Finset.mem_inter.mpr ⟨hAP haA, haT⟩
        rcases Finset.mem_insert.mp ha with he | he
        · exact he
        · rw [Finset.mem_singleton.mp he] at haA
          exact (hyA haA).elim
      · intro he
        rw [he]
        exact ⟨hxA, hx.2⟩
    · ext a
      rw [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨haB, haT⟩
        have ha : a ∈ ({x,y} : Finset α) := by
          rw [← hp]
          exact Finset.mem_inter.mpr ⟨hBP haB, haT⟩
        rcases Finset.mem_insert.mp ha with he | he
        · rw [he] at haB
          exact (hxB haB).elim
        · exact Finset.mem_singleton.mp he
      · intro he
        rw [he]
        exact ⟨hyB, hy.2⟩
    · apply Finset.Subset.antisymm (Finset.union_subset hAP hBP)
      intro a ha
      obtain ⟨Q, hQ, hQP, haQ, hoQ⟩ := cover a ha
      apply Finset.mem_union.mpr
      rcases hoQ with hxQ | hyQ
      · exact Or.inr (hmaxB Q hQ hQP hxQ haQ)
      · exact Or.inl (hmaxA Q hQ hQP hyQ haQ)

theorem incidence_minimizer_directed_twin_nested_collision (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (x : α) (hx : x ∈ T) : ∃ y ∈ T.erase x, ∀ P ∈ G, P ∩ T = {y} → ∃ A ∈ G, ∃ B ∈ G, A ⊂ B ∧ x ∉ B ∧ y ∉ B ∧ insert x A ∈ G ∧ insert x B ∈ G ∧ B \ A ⊆ P \ T := by
    obtain ⟨y, hy, hdef⟩ := incidence_minimizer_simultaneous_twin_frequency_deficit G hc hbad hmin T hT ht x hx
    refine ⟨y, hy, ?_⟩
    intro P hP htrace
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    have hxP : x ∉ P := by
      intro h
      have hi : x ∈ P ∩ T := Finset.mem_inter.mpr ⟨h, hx⟩
      rw [htrace] at hi
      exact hxy (Finset.mem_singleton.mp hi)
    have hyP : y ∈ P := by
      have hi : y ∈ P ∩ T := by rw [htrace]; exact Finset.mem_singleton_self _
      exact (Finset.mem_inter.mp hi).1
    let L := G.filter (fun A => x ∉ A ∧ insert x A ∈ G ∧ y ∉ A)
    let R := G.filter (fun A => x ∉ A ∧ insert x A ∈ G ∧ y ∈ A)
    change R.card + (G.card - 2 * freq G y) ≤ L.card at hdef
    have hnot : ¬ G.card ≤ 2 * freq G y := fun h => hbad ⟨y, h⟩
    have hjoin : ∀ A B : Finset α, insert x (A ∪ B) = insert x A ∪ B := by
      intro A B
      ext a
      simp only [Finset.mem_insert, Finset.mem_union, or_assoc]
    have hmap : Set.MapsTo (fun A : Finset α => A ∪ P) (↑L : Set (Finset α)) (↑R : Set (Finset α)) := by
      intro A hA
      obtain ⟨ha, hxa, hia, hya⟩ := Finset.mem_filter.mp (show A ∈ L from hA)
      change A ∪ P ∈ R
      refine Finset.mem_filter.mpr ⟨hc A ha P hP, ?_, ?_, Finset.mem_union_right _ hyP⟩
      · intro h
        exact (Finset.mem_union.mp h).elim hxa hxP
      · rw [hjoin]
        exact hc (insert x A) hia P hP
    by_contra hno
    have hsub : ∀ A ∈ L, ∀ B ∈ L, A ∪ P = B ∪ P → B ⊆ A := by
      intro A hA B hB he z hz
      by_contra hzA
      obtain ⟨ha, hxa, hia, hya⟩ := Finset.mem_filter.mp hA
      obtain ⟨hb, hxb, hib, hyb⟩ := Finset.mem_filter.mp hB
      apply hno
      refine ⟨A, ha, A ∪ B, hc A ha B hb, ?_, ?_, ?_, hia, ?_, ?_⟩
      · have hs : A ⊆ A ∪ B := fun a h => Finset.mem_union_left _ h
        exact (Finset.ssubset_iff_of_subset hs).mpr ⟨z, Finset.mem_union_right _ hz, hzA⟩
      · intro h
        exact (Finset.mem_union.mp h).elim hxa hxb
      · intro h
        exact (Finset.mem_union.mp h).elim hya hyb
      · rw [hjoin]
        exact hc (insert x A) hia B hb
      · intro u hu
        obtain ⟨hub, hua⟩ := Finset.mem_sdiff.mp hu
        have huB : u ∈ B := (Finset.mem_union.mp hub).resolve_left hua
        have hup : u ∈ A ∪ P := by
          rw [he]
          exact Finset.mem_union_left _ huB
        have huP : u ∈ P := (Finset.mem_union.mp hup).resolve_left hua
        refine Finset.mem_sdiff.mpr ⟨huP, ?_⟩
        intro huT
        have hi : u ∈ P ∩ T := Finset.mem_inter.mpr ⟨huP, huT⟩
        rw [htrace] at hi
        have huy : u = y := Finset.mem_singleton.mp hi
        subst u
        exact hyb huB
    have hinj : Set.InjOn (fun A : Finset α => A ∪ P) (↑L : Set (Finset α)) := by
      intro A hA B hB he
      change A ∪ P = B ∪ P at he
      exact Finset.Subset.antisymm (hsub B hB A hA he.symm) (hsub A hA B hB he)
    have hle : L.card ≤ R.card := Finset.card_le_card_of_injOn (fun A : Finset α => A ∪ P) hmap hinj
    omega

theorem incidence_minimizer_exceptional_context_forces_full_trace (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ x : α, x ∉ T → 2 * freq G x + 1 ≠ G.card) (x : α) (hx : x ∈ T) (D : Finset α) (hD : D ∈ G) (hd : Disjoint D T) (hi : insert x D ∈ G) (hm : D ∪ (T.erase x) ∉ G) : ∃ y ∈ T.erase x, ∀ P ∈ G, P ⊆ D ∪ T → y ∈ P → T ⊆ P := by
    classical
    have force : ∀ a ∈ T.erase x, insert a D ∉ G → ∀ P ∈ G, P ⊆ D ∪ T → a ∈ P → T ⊆ P := by
      intro a ha hmiss P hP hsub haP
      have haT := (Finset.mem_erase.mp ha).2
      have hai : a ∈ P ∩ T := Finset.mem_inter.mpr ⟨haP, haT⟩
      by_contra hproper
      have hlt : (P ∩ T).card < T.card := by
        by_contra hn
        have he : P ∩ T = T := by
          apply Finset.eq_of_subset_of_card_le
          · intro b hb
            exact (Finset.mem_inter.mp hb).2
          · omega
        apply hproper
        intro b hb
        have hbi : b ∈ P ∩ T := by
          rw [he]
          exact hb
        exact (Finset.mem_inter.mp hbi).1
      have hsing : ∃ A ∈ G, A ⊆ P ∧ A ∩ T = {a} := by
        by_cases ho : ∃ b ∈ P ∩ T, a ≠ b
        · obtain ⟨b, hb, hab⟩ := ho
          have he : P ∩ T = {a,b} := by
            symm
            apply Finset.eq_of_subset_of_card_le
            · intro c hci
              rcases Finset.mem_insert.mp hci with hec | hec
              · rw [hec]
                exact hai
              · rw [Finset.mem_singleton.mp hec]
                exact hb
            · have htwo : ({a,b} : Finset α).card = 2 := by
                simp [hab]
              omega
          obtain ⟨A, hA, B, hB, hAt, hBt, hAB⟩ := incidence_minimizer_no_exterior_pair_trace_split G hc hbad hmin T hT ht hno a b hab P hP he
          refine ⟨A, hA, ?_, hAt⟩
          rw [← hAB]
          exact Finset.subset_union_left
        · refine ⟨P, hP, fun _ h => h, ?_⟩
          ext b
          constructor
          · intro hb
            apply Finset.mem_singleton.mpr
            by_contra hba
            exact ho ⟨b, hb, Ne.symm hba⟩
          · intro hb
            rw [Finset.mem_singleton.mp hb]
            exact hai
      obtain ⟨A, hA, hAP, hAt⟩ := hsing
      have he : D ∪ A = insert a D := by
        ext b
        constructor
        · intro hb
          rcases Finset.mem_union.mp hb with hbD | hbA
          · exact Finset.mem_insert.mpr (Or.inr hbD)
          · rcases Finset.mem_union.mp (hsub (hAP hbA)) with hbD | hbT
            · exact Finset.mem_insert.mpr (Or.inr hbD)
            · have hbi := Finset.mem_inter.mpr ⟨hbA, hbT⟩
              rw [hAt] at hbi
              exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hbi))
        · intro hb
          rcases Finset.mem_insert.mp hb with hba | hbD
          · have haiA : a ∈ A ∩ T := by
              rw [hAt]
              exact Finset.mem_singleton_self a
            rw [hba]
            exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp haiA).1)
          · exact Finset.mem_union.mpr (Or.inl hbD)
      apply hmiss
      rw [← he]
      exact hc D hD A hA
    have htwo : (T.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hx, ht]
    obtain ⟨y, z, hyz, he⟩ := Finset.card_eq_two.mp htwo
    have hy : y ∈ T.erase x := by
      rw [he]
      exact Finset.mem_insert_self y {z}
    have hz : z ∈ T.erase x := by
      rw [he]
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self z))
    by_cases hiy : insert y D ∈ G
    · by_cases hiz : insert z D ∈ G
      · exfalso
        apply hm
        have hu : D ∪ (T.erase x) = insert y D ∪ insert z D := by
          rw [he]
          ext b
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (hb | hb | hb)
            · exact Or.inl (Or.inr hb)
            · exact Or.inl (Or.inl hb)
            · exact Or.inr (Or.inl hb)
          · rintro ((hb | hb) | (hb | hb))
            · exact Or.inr (Or.inl hb)
            · exact Or.inl hb
            · exact Or.inr (Or.inr hb)
            · exact Or.inl hb
        rw [hu]
        exact hc (insert y D) hiy (insert z D) hiz
      · exact ⟨z, hz, force z hz hiz⟩
    · exact ⟨y, hy, force y hy hiy⟩

theorem incidence_minimizer_exceptional_forces_exterior_nested_twins (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ u : α, u ∉ T → 2 * freq G u + 1 ≠ G.card) (x : α) (hx : x ∈ T) (D : Finset α) (hD : D ∈ G) (hd : Disjoint D T) (hi : insert x D ∈ G) (hm : D ∪ (T.erase x) ∉ G) : ∃ y ∈ T.erase x, ∃ z ∈ T.erase y, ∀ P ∈ G, P ∩ T = {z} → ∃ A ∈ G, ∃ B ∈ G, A ⊂ B ∧ y ∉ B ∧ z ∉ B ∧ insert y A ∈ G ∧ insert y B ∈ G ∧ B \ A ⊆ P \ T ∧ (A \ (D ∪ T)).Nonempty := by
    have htwo : (T.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hx, ht]
    have hmiss : ∃ y ∈ T.erase x, insert y D ∉ G := by
      obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp htwo
      by_contra hn
      have hall : ∀ u ∈ T.erase x, insert u D ∈ G := by
        intro u hu
        by_contra hu'
        exact hn ⟨u, hu, hu'⟩
      have ha : insert a D ∈ G := hall a (by rw [he]; simp)
      have hb : insert b D ∈ G := hall b (by rw [he]; simp)
      have heq : D ∪ (T.erase x) = insert a D ∪ insert b D := by
        rw [he]
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (hw | hw | hw)
          · exact Or.inl (Or.inr hw)
          · exact Or.inl (Or.inl hw)
          · exact Or.inr (Or.inl hw)
        · rintro ((hw | hw) | (hw | hw))
          · exact Or.inr (Or.inl hw)
          · exact Or.inl hw
          · exact Or.inr (Or.inr hw)
          · exact Or.inl hw
      apply hm
      rw [heq]
      exact hc (insert a D) ha (insert b D) hb
    obtain ⟨y, hy, hmy⟩ := hmiss
    have hyT : y ∈ T := (Finset.mem_erase.mp hy).2
    obtain ⟨z, hz, hdir⟩ := incidence_minimizer_directed_twin_nested_collision G hc hbad hmin T hT ht y hyT
    refine ⟨y, hy, z, hz, ?_⟩
    intro P hP htrace
    obtain ⟨A, hA, B, hB, hab, hyB, hzB, hiyA, hiyB, hdiff⟩ := hdir P hP htrace
    refine ⟨A, hA, B, hB, hab, hyB, hzB, hiyA, hiyB, hdiff, ?_⟩
    by_contra hne
    have hAs : A ⊆ D ∪ T := by
      intro w hw
      by_contra hw'
      exact hne ⟨w, Finset.mem_sdiff.mpr ⟨hw, hw'⟩⟩
    have hzI : z ∉ insert y A := by
      intro hh
      rcases Finset.mem_insert.mp hh with hzy | hzA
      · exact (Finset.mem_erase.mp hz).1 hzy
      · exact hzB (hab.1 hzA)
    have hyI : y ∈ (insert y A) ∩ T := by
      exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hyT⟩
    have hrow : ∃ R ∈ G, R ∩ T = {y} ∧ R ⊆ insert y A := by
      by_cases ho : ∃ w ∈ (insert y A) ∩ T, w ≠ y
      · obtain ⟨w, hw, hwy⟩ := ho
        have hs : ({y,w} : Finset α) ⊆ (insert y A) ∩ T := by
          intro u hu
          rcases Finset.mem_insert.mp hu with hu | hu
          · subst u
            exact hyI
          · have huw := Finset.mem_singleton.mp hu
            subst u
            exact hw
        have hst : (insert y A) ∩ T ⊆ T.erase z := by
          intro u hu
          obtain ⟨hui, hut⟩ := Finset.mem_inter.mp hu
          refine Finset.mem_erase.mpr ⟨?_, hut⟩
          intro huz
          subst u
          exact hzI hui
        have hcard : ((insert y A) ∩ T).card ≤ 2 := by
          have hh := Finset.card_le_card hst
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mp hz).2, ht] at hh
          exact hh
        have hpair : ({y,w} : Finset α).card = 2 := by
          exact Finset.card_eq_two.mpr ⟨y, w, hwy.symm, rfl⟩
        have hp : (insert y A) ∩ T = {y,w} := by
          symm
          apply Finset.eq_of_subset_of_card_le hs
          rw [hpair]
          exact hcard
        obtain ⟨R, hR, S, hS, hr, hs', he⟩ := incidence_minimizer_no_exterior_pair_trace_split G hc hbad hmin T hT ht hno y w hwy.symm (insert y A) hiyA hp
        refine ⟨R, hR, hr, ?_⟩
        intro u hu
        rw [← he]
        exact Finset.mem_union_left _ hu
      · refine ⟨insert y A, hiyA, ?_, fun _ h => h⟩
        ext w
        rw [Finset.mem_singleton]
        constructor
        · intro hw
          by_contra hwy
          exact ho ⟨w, hw, hwy⟩
        · intro hw
          subst w
          exact hyI
    obtain ⟨R, hR, hr, hsub⟩ := hrow
    apply hmy
    have heq : insert y D = D ∪ R := by
      ext w
      constructor
      · intro hw
        rcases Finset.mem_insert.mp hw with hw | hw
        · subst w
          have hyr : y ∈ R ∩ T := by
            rw [hr]
            exact Finset.mem_singleton_self _
          exact Finset.mem_union_right _ (Finset.mem_inter.mp hyr).1
        · exact Finset.mem_union_left _ hw
      · intro hw
        apply Finset.mem_insert.mpr
        rcases Finset.mem_union.mp hw with hwD | hwR
        · exact Or.inr hwD
        rcases Finset.mem_insert.mp (hsub hwR) with hwy | hwA
        · exact Or.inl hwy
        rcases Finset.mem_union.mp (hAs hwA) with hwD | hwT
        · exact Or.inr hwD
        have hwI : w ∈ R ∩ T := Finset.mem_inter.mpr ⟨hwR, hwT⟩
        rw [hr] at hwI
        exact Or.inl (Finset.mem_singleton.mp hwI)
    rw [heq]
    exact hc D hD R hR

theorem incidence_minimizer_local_full_collision_iff_second_exceptional (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ u : α, u ∉ T → 2 * freq G u + 1 ≠ G.card) (x : α) (hx : x ∈ T) (D : Finset α) (hD : D ∈ G) (hd : Disjoint D T) (hi : insert x D ∈ G) (hm : D ∪ (T.erase x) ∉ G) : ∃ y ∈ T.erase x, ∃ z ∈ (T.erase x).erase y, (∀ P ∈ G, P ⊆ D ∪ T → y ∈ P → T ⊆ P) ∧ ((∃ A ∈ G, A ⊆ D ∪ T ∧ y ∈ A ∧ A.erase y ∈ G) ↔ (insert z D ∈ G ∧ D ∪ (T.erase z) ∉ G)) := by
    obtain ⟨y, hy, hforce⟩ := incidence_minimizer_exceptional_context_forces_full_trace G hc hbad hmin T hT ht hno x hx D hD hd hi hm
    have hone : ((T.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, ht]
    obtain ⟨z, he⟩ := Finset.card_eq_one.mp hone
    have hz : z ∈ (T.erase x).erase y := by
      rw [he]
      exact Finset.mem_singleton_self _
    obtain ⟨hyx, hyT⟩ := Finset.mem_erase.mp hy
    obtain ⟨hzy, hzx'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hzx, hzT⟩ := Finset.mem_erase.mp hzx'
    have hrest : T.erase y = {x,z} := by
      apply Finset.ext
      intro w
      constructor
      · intro hw
        obtain ⟨hwy, hwT⟩ := Finset.mem_erase.mp hw
        by_cases hwx : w = x
        · exact Finset.mem_insert.mpr (Or.inl hwx)
        · have hw' : w ∈ (T.erase x).erase y :=
            Finset.mem_erase.mpr ⟨hwy, Finset.mem_erase.mpr ⟨hwx, hwT⟩⟩
          rw [he] at hw'
          exact Finset.mem_insert.mpr (Or.inr hw')
      · intro hw
        rcases Finset.mem_insert.mp hw with hwx | hwz
        · subst w
          exact Finset.mem_erase.mpr ⟨hyx.symm, hx⟩
        · have hwz' := Finset.mem_singleton.mp hwz
          subst w
          exact Finset.mem_erase.mpr ⟨hzy, hzT⟩
    refine ⟨y, hy, z, hz, hforce, ?_⟩
    constructor
    · rintro ⟨A, hA, hs, hya, hAe⟩
      have htA : T ⊆ A := hforce A hA hs hya
      have htrace : (A.erase y) ∩ T = {x,z} := by
        rw [← hrest]
        apply Finset.ext
        intro w
        constructor
        · intro hw
          obtain ⟨hwA, hwT⟩ := Finset.mem_inter.mp hw
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwA).1, hwT⟩
        · intro hw
          obtain ⟨hwy, hwT⟩ := Finset.mem_erase.mp hw
          exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hwy, htA hwT⟩, hwT⟩
      obtain ⟨P, hP, Q, hQ, hp, hq, hu⟩ := incidence_minimizer_no_exterior_pair_trace_split G hc hbad hmin T hT ht hno x z hzx.symm (A.erase y) hAe htrace
      have hzQ : z ∈ Q := by
        have hw : z ∈ Q ∩ T := by
          rw [hq]
          exact Finset.mem_singleton_self _
        exact (Finset.mem_inter.mp hw).1
      have hqu : D ∪ Q = insert z D := by
        apply Finset.ext
        intro w
        constructor
        · intro hw
          rcases Finset.mem_union.mp hw with hwD | hwQ
          · exact Finset.mem_insert.mpr (Or.inr hwD)
          · have hwA : w ∈ A.erase y := by
              rw [← hu]
              exact Finset.mem_union.mpr (Or.inr hwQ)
            rcases Finset.mem_union.mp (hs (Finset.mem_erase.mp hwA).2) with hwD | hwT
            · exact Finset.mem_insert.mpr (Or.inr hwD)
            · have hw' : w ∈ Q ∩ T := Finset.mem_inter.mpr ⟨hwQ, hwT⟩
              rw [hq] at hw'
              exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hw'))
        · intro hw
          rcases Finset.mem_insert.mp hw with hwz | hwD
          · subst w
            exact Finset.mem_union.mpr (Or.inr hzQ)
          · exact Finset.mem_union.mpr (Or.inl hwD)
      constructor
      · rw [← hqu]
        exact hc D hD Q hQ
      · intro hcomp
        have hsub : D ∪ (T.erase z) ⊆ D ∪ T := by
          intro w hw
          rcases Finset.mem_union.mp hw with hwD | hwT
          · exact Finset.mem_union.mpr (Or.inl hwD)
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mp hwT).2)
        have hyc : y ∈ D ∪ (T.erase z) :=
          Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hzy.symm, hyT⟩))
        have hzc := hforce _ hcomp hsub hyc hzT
        rcases Finset.mem_union.mp hzc with hzD | hze
        · exact Finset.disjoint_left.mp hd hzD hzT
        · exact (Finset.mem_erase.mp hze).1 rfl
    · rintro ⟨hiz, _⟩
      refine ⟨D ∪ T, hc D hD T hT, ?_, Finset.mem_union.mpr (Or.inr hyT), ?_⟩
      · intro w hw
        exact hw
      · have hyD : y ∉ D := by
          intro hy'
          exact Finset.disjoint_left.mp hd hy' hyT
        have herase : (D ∪ T).erase y = D ∪ (T.erase y) := by
          apply Finset.ext
          intro w
          by_cases hw : w = y
          · subst w
            simp [hyD]
          · simp [hw]
        have heq : D ∪ ({x,z} : Finset α) = insert x D ∪ insert z D := by
          apply Finset.ext
          intro w
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (hw | hw | hw)
            · exact Or.inl (Or.inr hw)
            · exact Or.inl (Or.inl hw)
            · exact Or.inr (Or.inl hw)
          · rintro ((hw | hw) | (hw | hw))
            · exact Or.inr (Or.inl hw)
            · exact Or.inl hw
            · exact Or.inr (Or.inr hw)
            · exact Or.inl hw
        rw [herase, hrest, heq]
        exact hc (insert x D) hi (insert z D) hiz

theorem triple_failure_minimal_exceptional_simultaneous_crossing (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (y : α) (hy : y ∈ T) : ∃ E ∈ G, Disjoint E T ∧ insert y E ∈ G ∧ E ∪ (T.erase y) ∉ G ∧ (∀ W ∈ G, W ⊂ E → insert y W ∉ G) ∧ ∃ P ∈ G, P ⊆ insert y E ∧ P ∩ T = {y} ∧ (∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P) ∧ ∀ W ∈ G, W ⊂ E → ((P \ T) \ W).Nonempty := by
    classical
    have hleastCard : ∀ C : Finset (Finset α), C.Nonempty → ∃ A ∈ C, ∀ B ∈ C, A.card ≤ B.card := by
      intro C hC
      by_contra hn
      have hbound : ∀ n : ℕ, ∀ A ∈ C, n ≤ A.card := by
        intro n
        induction n with
        | zero =>
          intro A hA
          exact Nat.zero_le _
        | succ n ih =>
          intro A hA
          by_contra hnot
          apply hn
          refine ⟨A, hA, ?_⟩
          intro B hB
          have hb := ih B hB
          omega
      obtain ⟨A, hA⟩ := hC
      have hb := hbound (A.card + 1) A hA
      omega
    have hex : ∃ D ∈ G, Disjoint D T ∧ insert y D ∈ G ∧ D ∪ (T.erase y) ∉ G := by
      have h := triple_failure_forces_simultaneous_twin_exclusion G hc hbad T hT ht y hy
      obtain ⟨D, hD, hd, hi, hm, _⟩ := h
      exact ⟨D, hD, hd, hi, hm⟩
    obtain ⟨D, hD, hd, hi, hm⟩ := hex
    let C := G.filter (fun W => W ⊆ D ∧ insert y W ∈ G)
    have hC : C.Nonempty := by
      refine ⟨D, ?_⟩
      unfold C
      exact Finset.mem_filter.mpr ⟨hD, Finset.Subset.refl D, hi⟩
    obtain ⟨E, hEC, hminE⟩ := hleastCard C hC
    have hdataE : E ∈ G ∧ E ⊆ D ∧ insert y E ∈ G := by
      unfold C at hEC
      exact Finset.mem_filter.mp hEC
    obtain ⟨hE, hED, hiy⟩ := hdataE
    have hdis : Disjoint E T := by
      apply Finset.disjoint_left.mpr
      intro a ha hat
      exact Finset.disjoint_left.mp hd (hED ha) hat
    have hmiss : E ∪ (T.erase y) ∉ G := by
      intro he
      have hu := hc D hD (E ∪ (T.erase y)) he
      have heq : D ∪ (E ∪ (T.erase y)) = D ∪ (T.erase y) := by
        apply Finset.ext
        intro a
        constructor
        · intro ha
          rcases Finset.mem_union.mp ha with haD | ha'
          · exact Finset.mem_union.mpr (Or.inl haD)
          · rcases Finset.mem_union.mp ha' with haE | hat
            · exact Finset.mem_union.mpr (Or.inl (hED haE))
            · exact Finset.mem_union.mpr (Or.inr hat)
        · intro ha
          rcases Finset.mem_union.mp ha with haD | hat
          · exact Finset.mem_union.mpr (Or.inl haD)
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hat)))
      rw [heq] at hu
      exact hm hu
    have hproper : ∀ W ∈ G, W ⊂ E → insert y W ∉ G := by
      intro W hW hWE hw
      have hWD : W ⊆ D := by
        intro a ha
        exact hED (hWE.1 ha)
      have hWC : W ∈ C := by
        unfold C
        exact Finset.mem_filter.mpr ⟨hW, hWD, hw⟩
      have hle : E.card ≤ W.card := hminE W hWC
      exact (Nat.not_le_of_lt (Finset.card_lt_card hWE)) hle
    let L := G.filter (fun A => A ⊆ insert y E ∧ y ∈ A)
    have hL : L.Nonempty := by
      refine ⟨insert y E, ?_⟩
      unfold L
      exact Finset.mem_filter.mpr ⟨hiy, Finset.Subset.refl _, Finset.mem_insert_self _ _⟩
    obtain ⟨P, hPL, hminP⟩ := hleastCard L hL
    have hdataP : P ∈ G ∧ P ⊆ insert y E ∧ y ∈ P := by
      unfold L at hPL
      exact Finset.mem_filter.mp hPL
    obtain ⟨hP, hPE, hyP⟩ := hdataP
    have htrace : P ∩ T = {y} := by
      apply Finset.ext
      intro a
      constructor
      · intro ha
        obtain ⟨haP, haT⟩ := Finset.mem_inter.mp ha
        rcases Finset.mem_insert.mp (hPE haP) with hay | haE
        · exact Finset.mem_singleton.mpr hay
        · exact False.elim (Finset.disjoint_left.mp hdis haE haT)
      · intro ha
        have hay := Finset.mem_singleton.mp ha
        subst a
        exact Finset.mem_inter.mpr ⟨hyP, hy⟩
    have hleast : ∀ A ∈ G, A ⊆ P → y ∈ A → A = P := by
      intro A hA hAP hya
      have hAE : A ⊆ insert y E := by
        intro a ha
        exact hPE (hAP ha)
      have hAL : A ∈ L := by
        unfold L
        exact Finset.mem_filter.mpr ⟨hA, hAE, hya⟩
      have hle : P.card ≤ A.card := hminP A hAL
      exact Finset.eq_of_subset_of_card_le hAP hle
    have hirr : ∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P := by
      intro A hA B hB hab
      have hyu : y ∈ A ∪ B := by
        rw [hab]
        exact hyP
      rcases Finset.mem_union.mp hyu with hya | hyb
      · have hAP : A ⊆ P := by
          intro a ha
          rw [← hab]
          exact Finset.mem_union.mpr (Or.inl ha)
        exact Or.inl (hleast A hA hAP hya)
      · have hBP : B ⊆ P := by
          intro a ha
          rw [← hab]
          exact Finset.mem_union.mpr (Or.inr ha)
        exact Or.inr (hleast B hB hBP hyb)
    refine ⟨E, hE, hdis, hiy, hmiss, hproper, P, hP, hPE, htrace, hirr, ?_⟩
    intro W hW hWE
    by_contra hn
    have hsub : P \ T ⊆ W := by
      intro a ha
      by_contra haw
      exact hn ⟨a, Finset.mem_sdiff.mpr ⟨ha, haw⟩⟩
    have heq : P ∪ W = insert y W := by
      apply Finset.ext
      intro a
      constructor
      · intro ha
        rcases Finset.mem_union.mp ha with haP | haW
        · by_cases hat : a ∈ T
          · have ha' : a ∈ P ∩ T := Finset.mem_inter.mpr ⟨haP, hat⟩
            rw [htrace] at ha'
            exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp ha'))
          · exact Finset.mem_insert.mpr (Or.inr (hsub (Finset.mem_sdiff.mpr ⟨haP, hat⟩)))
        · exact Finset.mem_insert.mpr (Or.inr haW)
      · intro ha
        rcases Finset.mem_insert.mp ha with hay | haW
        · subst a
          exact Finset.mem_union.mpr (Or.inl hyP)
        · exact Finset.mem_union.mpr (Or.inr haW)
    have hu := hc P hP W hW
    rw [heq] at hu
    exact hproper W hW hWE hu

theorem triple_failure_minimal_exceptional_simultaneous_escape (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (y : α) (hy : y ∈ T) : ∃ E ∈ G, Disjoint E T ∧ insert y E ∈ G ∧ E ∪ (T.erase y) ∉ G ∧ ∃ P ∈ G, P ⊆ insert y E ∧ P ∩ T = {y} ∧ (∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P) ∧ ∀ F ∈ G, F ⊂ E → ((P \ T) \ F).Nonempty ∧ ((P ∪ F).erase y ∈ G ↔ P ∪ F = insert y E) := by
    obtain ⟨E, hE, hd, hi, hm, hminimal, P, hP, hsub, htrace, hirr, hcross⟩ := triple_failure_minimal_exceptional_simultaneous_crossing G hc hbad T hT ht y hy
    refine ⟨E, hE, hd, hi, hm, P, hP, hsub, htrace, hirr, ?_⟩
    intro F hF hFE
    refine ⟨hcross F hF hFE, ?_⟩
    have hyE : y ∉ E := by
      intro h
      exact Finset.disjoint_left.mp hd h hy
    have hyP : y ∈ P := by
      have h : y ∈ P ∩ T := by
        rw [htrace]
        exact Finset.mem_singleton_self y
      exact (Finset.mem_inter.mp h).1
    have hyU : y ∈ P ∪ F := Finset.mem_union.mpr (Or.inl hyP)
    have hle : (P ∪ F).erase y ⊆ E := by
      intro a ha
      have hae := Finset.mem_erase.mp ha
      rcases Finset.mem_union.mp hae.2 with hap | haf
      · exact (Finset.mem_insert.mp (hsub hap)).resolve_left hae.1
      · exact hFE.1 haf
    constructor
    · intro hrow
      apply (Finset.erase_eq_iff_eq_insert hyU hyE).mp
      apply Finset.Subset.antisymm hle
      by_contra hn
      have hstrict : (P ∪ F).erase y ⊂ E := ⟨hle, hn⟩
      apply hminimal ((P ∪ F).erase y) hrow hstrict
      rw [Finset.insert_erase hyU]
      exact hc P hP F hF
    · intro heq
      rw [heq, Finset.erase_insert hyE]
      exact hE

theorem incidence_minimizer_global_exceptional_predecessor_trace_gap (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) : (∃ u : α, u ∉ T ∧ 2 * freq G u + 1 = G.card) ∨ ∃ y ∈ T, ∃ E ∈ G, Disjoint E T ∧ insert y E ∈ G ∧ E ∪ (T.erase y) ∉ G ∧ ∀ W ∈ G, W ⊂ E → ∀ P ∈ G, P ⊆ W ∪ T → Disjoint P T ∨ T ⊆ P := by
    classical
    by_cases hout : ∃ u : α, u ∉ T ∧ 2 * freq G u + 1 = G.card
    · exact Or.inl hout
    right
    have hno : ∀ u : α, u ∉ T → 2 * freq G u + 1 ≠ G.card := by
      intro u hu he
      exact hout ⟨u, hu, he⟩
    let C := G.filter (fun D => Disjoint D T ∧ ∃ x ∈ T, insert x D ∈ G ∧ D ∪ (T.erase x) ∉ G)
    have hC : C.Nonempty := by
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      obtain ⟨D, hD, hd, hi, hm, _⟩ := triple_failure_forces_simultaneous_twin_exclusion G hc hbad T hT ht x hx
      refine ⟨D, ?_⟩
      unfold C
      exact Finset.mem_filter.mpr ⟨hD, hd, x, hx, hi, hm⟩
    have hleast : ∃ E ∈ C, ∀ W ∈ C, E.card ≤ W.card := by
      by_contra hn
      have hbound : ∀ n : ℕ, ∀ A ∈ C, n ≤ A.card := by
        intro n
        induction n with
        | zero =>
          intro A hA
          exact Nat.zero_le _
        | succ n ih =>
          intro A hA
          by_contra hnot
          apply hn
          refine ⟨A, hA, ?_⟩
          intro B hB
          have hb := ih B hB
          omega
      obtain ⟨A, hA⟩ := hC
      have hb := hbound (A.card + 1) A hA
      omega
    obtain ⟨E, hEC, hminE⟩ := hleast
    have hdata : E ∈ G ∧ Disjoint E T ∧ ∃ y ∈ T, insert y E ∈ G ∧ E ∪ (T.erase y) ∉ G := by
      unfold C at hEC
      exact Finset.mem_filter.mp hEC
    obtain ⟨hE, hd, y, hy, hi, hm⟩ := hdata
    refine ⟨y, hy, E, hE, hd, hi, hm, ?_⟩
    obtain ⟨u, hue, hfull⟩ := incidence_minimizer_exceptional_context_forces_full_trace G hc hbad hmin T hT ht hno y hy E hE hd hi hm
    have hu : u ∈ T := (Finset.mem_erase.mp hue).2
    intro W hW hWE
    have hdW : Disjoint W T := by
      apply Finset.disjoint_left.mpr
      intro a ha hat
      exact Finset.disjoint_left.mp hd (hWE.1 ha) hat
    have hsub : W ∪ T ⊆ E ∪ T := by
      intro a ha
      rcases Finset.mem_union.mp ha with haw | hat
      · exact Finset.mem_union.mpr (Or.inl (hWE.1 haw))
      · exact Finset.mem_union.mpr (Or.inr hat)
    have hsing : ∀ A ∈ G, A ⊆ W ∪ T → ∀ z : α, A ∩ T = {z} → False := by
      intro A hA hAS z htr
      have hzAT : z ∈ A ∩ T := by
        rw [htr]
        exact Finset.mem_singleton_self _
      obtain ⟨hzA, hz⟩ := Finset.mem_inter.mp hzAT
      have hcover : A ∪ W = insert z W := by
        apply Finset.ext
        intro a
        constructor
        · intro ha
          rcases Finset.mem_union.mp ha with haA | haW
          · rcases Finset.mem_union.mp (hAS haA) with haw | hat
            · exact Finset.mem_insert.mpr (Or.inr haw)
            · have haz : a ∈ A ∩ T := Finset.mem_inter.mpr ⟨haA, hat⟩
              rw [htr] at haz
              exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp haz))
          · exact Finset.mem_insert.mpr (Or.inr haW)
        · intro ha
          rcases Finset.mem_insert.mp ha with haz | haw
          · subst a
            exact Finset.mem_union.mpr (Or.inl hzA)
          · exact Finset.mem_union.mpr (Or.inr haw)
      have hzw : insert z W ∈ G := by
        rw [← hcover]
        exact hc A hA W hW
      have hcomp : W ∪ (T.erase z) ∈ G := by
        by_contra hn
        have hwc : W ∈ C := by
          unfold C
          exact Finset.mem_filter.mpr ⟨hW, hdW, z, hz, hzw, hn⟩
        exact (Nat.not_le_of_lt (Finset.card_lt_card hWE)) (hminE W hwc)
      have hAE : A ⊆ E ∪ T := by
        intro a ha
        exact hsub (hAS ha)
      have huz : u ≠ z := by
        intro he
        have huA : u ∈ A := by
          rw [he]
          exact hzA
        have hTA := hfull A hA hAE huA
        have hsmall : T ⊆ ({z} : Finset α) := by
          rw [← htr]
          intro a ha
          exact Finset.mem_inter.mpr ⟨hTA ha, ha⟩
        have hle := Finset.card_le_card hsmall
        rw [Finset.card_singleton] at hle
        omega
      have hCE : W ∪ (T.erase z) ⊆ E ∪ T := by
        intro a ha
        rcases Finset.mem_union.mp ha with haw | hat
        · exact Finset.mem_union.mpr (Or.inl (hWE.1 haw))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mp hat).2)
      have huC : u ∈ W ∪ (T.erase z) := by
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨huz, hu⟩))
      have hzC := hfull (W ∪ (T.erase z)) hcomp hCE huC hz
      rcases Finset.mem_union.mp hzC with hzw' | hze
      · exact Finset.disjoint_left.mp hdW hzw' hz
      · exact (Finset.mem_erase.mp hze).1 rfl
    intro P hP hPS
    by_cases hf : T ⊆ P
    · exact Or.inr hf
    left
    apply Finset.disjoint_left.mpr
    intro a ha hat
    have hpos : 0 < (P ∩ T).card := by
      exact Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, hat⟩⟩
    have hlt : (P ∩ T).card < T.card := by
      apply Finset.card_lt_card
      constructor
      · intro b hb
        exact (Finset.mem_inter.mp hb).2
      · intro hs
        apply hf
        intro b hb
        exact (Finset.mem_inter.mp (hs hb)).1
    by_cases hone : (P ∩ T).card = 1
    · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hone
      exact hsing P hP hPS z hz
    have htwo : (P ∩ T).card = 2 := by omega
    obtain ⟨x, z, hxz, hpair⟩ := Finset.card_eq_two.mp htwo
    obtain ⟨A, hA, B, hB, hAx, hBz, hAB⟩ := incidence_minimizer_no_exterior_pair_trace_split G hc hbad hmin T hT ht hno x z hxz P hP hpair
    have hAS : A ⊆ W ∪ T := by
      intro b hb
      apply hPS
      rw [← hAB]
      exact Finset.mem_union.mpr (Or.inl hb)
    exact hsing A hA hAS x hAx

theorem incidence_minimizer_predecessor_forces_escaping_crossing (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ u : α, u ∉ T → 2 * freq G u + 1 ≠ G.card) (P : Finset α) (hP : P ∈ G) (hp : P.Nonempty) (hd : Disjoint P T) (hatom : ∀ W ∈ G, W ⊂ P → W = ∅) (hgap : ∀ Q ∈ G, Q ⊆ P ∪ T → Disjoint Q T ∨ T ⊆ Q) (r : α) (hr : r ∈ P) : ∃ Q ∈ G, r ∉ Q ∧ (Q \ (P ∪ T)).Nonempty ∧ P.erase r ∪ Q ∉ G := by
    classical
    have hrt : r ∉ T := Finset.disjoint_left.mp hd hr
    have hlocal : ∀ n : ℕ, ∀ A ∈ G, A.card ≤ n → A ⊆ P ∪ T → A ⊆ T ∨ P ⊆ A := by
      intro n
      induction n with
      | zero =>
        intro A hA ha hs
        left
        have he : A = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [he]
        exact Finset.empty_subset _
      | succ n ih =>
        intro A hA ha hs
        by_cases hat : A ⊆ T
        · exact Or.inl hat
        right
        rcases hgap A hA hs with hdA | htA
        · have hap : A ⊆ P := by
            intro a h
            exact (Finset.mem_union.mp (hs h)).resolve_right (Finset.disjoint_left.mp hdA h)
          by_contra hn
          have he := hatom A hA ⟨hap, hn⟩
          exact hat (he ▸ Finset.empty_subset _)
        by_contra hn
        have hirr : ∀ B ∈ G, ∀ C ∈ G, B ∪ C = A → B = A ∨ C = A := by
          intro B hB C hC he
          have aux : ∀ D ∈ G, D ⊆ A → D ≠ A → D ⊆ T := by
            intro D hD hda hne
            have hlt := Finset.card_lt_card (show D ⊂ A from ⟨hda, fun h => hne (Finset.Subset.antisymm hda h)⟩)
            exact (ih D hD (by omega) (Finset.Subset.trans hda hs)).resolve_right (fun h => hn (Finset.Subset.trans h hda))
          by_cases hb : B = A
          · exact Or.inl hb
          by_cases hc' : C = A
          · exact Or.inr hc'
          exfalso
          apply hat
          have hb' : B ⊆ A := he ▸ Finset.subset_union_left
          have hc'' : C ⊆ A := he ▸ Finset.subset_union_right
          rw [← he]
          exact Finset.union_subset (aux B hB hb' hb) (aux C hC hc'' hc')
        have hne : A.Nonempty := by
          obtain ⟨t, ht'⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
          exact ⟨t, htA ht'⟩
        have hneq : A ≠ T := fun h => hat (by rw [h])
        obtain ⟨_, u, hu, hf⟩ := incidence_minimizer_irreducible_deletion_exact_frequency G hc hbad hmin T hT ht A hA hne hneq hirr
        exact hno u (fun h => hu (htA h)) hf
    have hclass : ∀ A ∈ G, A ⊆ P ∪ T → A ⊆ T ∨ A = P ∨ A = P ∪ T := by
      intro A hA hs
      rcases hlocal A.card A hA (le_refl _) hs with h | h
      · exact Or.inl h
      right
      rcases hgap A hA hs with d | t
      · left
        apply Finset.Subset.antisymm _ h
        intro a ha
        exact (Finset.mem_union.mp (hs ha)).resolve_right (Finset.disjoint_left.mp d ha)
      · exact Or.inr (Finset.Subset.antisymm hs (Finset.union_subset h t))
    let E : Finset (Finset α) := {P, P ∪ T}
    have em : ∀ A, A ∈ E ↔ A = P ∨ A = P ∪ T := by
      intro A
      simp [E]
    have er : ∀ A ∈ E, r ∈ A := by
      intro A h
      rcases (em A).mp h with h | h
      · rw [h]; exact hr
      · rw [h]; exact Finset.mem_union.mpr (Or.inl hr)
    have eg : E ⊆ G.filter (fun A => r ∈ A) := by
      intro A h
      refine Finset.mem_filter.mpr ⟨?_, er A h⟩
      rcases (em A).mp h with h | h
      · rw [h]; exact hP
      · rw [h]; exact hc P hP T hT
    have es : ∀ A ∈ E, A ⊆ P ∪ T := by
      intro A h
      rcases (em A).mp h with h | h
      · rw [h]; exact Finset.subset_union_left
      · rw [h]
    have el : ∀ A ∈ G, A ⊆ P ∪ T → r ∈ A → A ∈ E := by
      intro A hA hs hra
      exact (em A).mpr ((hclass A hA hs).resolve_left (fun h => hrt (h hra)))
    by_contra hn
    let K := (G \ E) ∪ E.image (fun A => A.erase r)
    have keep : ∀ A ∈ G, A ∉ E → A ∈ K := by
      intro A hA he
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hA, he⟩))
    have add : ∀ A ∈ E, A.erase r ∈ K := by
      intro A hA
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨A, hA, rfl⟩))
    have mix : ∀ A ∈ E, ∀ B ∈ G, B ∉ E → A.erase r ∪ B ∈ K := by
      intro A hA B hB hb
      have hag := (Finset.mem_filter.mp (eg hA)).1
      have hu := hc A hag B hB
      by_cases hrb : r ∈ B
      · have he : A.erase r ∪ B = A ∪ B := by
          ext a
          simp only [Finset.mem_union, Finset.mem_erase]
          by_cases h : a = r
          · subst a; simp [hrb]
          · simp [h]
        rw [he]
        apply keep _ hu
        intro hm
        exact hb (el B hB (Finset.Subset.trans Finset.subset_union_right (es _ hm)) hrb)
      by_cases hbs : B ⊆ P ∪ T
      · have hm := el _ hu (Finset.union_subset (es A hA) hbs) (Finset.mem_union.mpr (Or.inl (er A hA)))
        have he := add _ hm
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hrb] at he
        exact he
      have hout : (B \ (P ∪ T)).Nonempty := by
        by_contra hem
        apply hbs
        intro b h
        by_contra hh
        exact hem ⟨b, Finset.mem_sdiff.mpr ⟨h, hh⟩⟩
      have hg : P.erase r ∪ B ∈ G := by
        by_contra hm
        exact hn ⟨B, hB, hrb, hout, hm⟩
      apply keep
      · rcases (em A).mp hA with h | h
        · rw [h]; exact hg
        · rw [h, Finset.erase_union_distrib, Finset.erase_eq_of_notMem hrt]
          have he : P.erase r ∪ T ∪ B = P.erase r ∪ B ∪ T := by ac_rfl
          rw [he]
          exact hc _ hg T hT
      · intro hm
        exact hbs (Finset.Subset.trans Finset.subset_union_right (es _ hm))
    have hu : UC K := by
      intro A hA B hB
      rcases Finset.mem_union.mp hA with ha | ha <;> rcases Finset.mem_union.mp hB with hb | hb
      · obtain ⟨ha, ha'⟩ := Finset.mem_sdiff.mp ha
        obtain ⟨hb, hb'⟩ := Finset.mem_sdiff.mp hb
        apply keep _ (hc A ha B hb)
        intro hm
        rcases Finset.mem_union.mp (er _ hm) with h | h
        · exact ha' (el A ha (Finset.Subset.trans Finset.subset_union_left (es _ hm)) h)
        · exact hb' (el B hb (Finset.Subset.trans Finset.subset_union_right (es _ hm)) h)
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨ha, ha'⟩ := Finset.mem_sdiff.mp ha
        rw [Finset.union_comm]
        exact mix C hC A ha ha'
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hb, hb'⟩ := Finset.mem_sdiff.mp hb
        exact mix C hC B hb hb'
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hb
        rw [← Finset.erase_union_distrib]
        apply add
        exact el _ (hc C (Finset.mem_filter.mp (eg hC)).1 D (Finset.mem_filter.mp (eg hD)).1) (Finset.union_subset (es C hC) (es D hD)) (Finset.mem_union.mpr (Or.inl (er C hC)))
    have htne := Finset.card_pos.mp (show 0 < T.card by omega)
    obtain ⟨A, hA, he⟩ := minimal_counterexample_selective_erasure_collision G hc hbad ⟨T, hT, htne, by omega⟩ hmin r E ⟨P, (em P).mpr (Or.inl rfl)⟩ eg hu
    have hs := Finset.Subset.trans (Finset.erase_subset r A) (es A hA)
    have hat := (hlocal _ _ he (le_refl _) hs).resolve_right (fun h => Finset.notMem_erase r A (h hr))
    have hpa : P ⊆ A := by
      rcases (em A).mp hA with h | h
      · rw [h]
      · rw [h]; exact Finset.subset_union_left
    have heq : P = {r} := by
      ext a
      constructor
      · intro ha
        apply Finset.mem_singleton.mpr
        by_contra h
        exact Finset.disjoint_left.mp hd ha (hat (Finset.mem_erase.mpr ⟨h, hpa ha⟩))
      · intro ha
        rw [Finset.mem_singleton.mp ha]
        exact hr
    rw [heq] at hP
    exact hbad ⟨r, singleton_abundant G hc r hP⟩

theorem incidence_minimizer_principal_ideal_nested_collision (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (P : Finset α) (hP : P ∈ G) (hatom : ∀ W ∈ G, W ⊂ P → W = ∅) (r : α) (hr : r ∈ P) (M : Finset α) (hM : M ∈ G) (hm : r ∉ M) (hmax : ∀ W ∈ G, r ∉ W → W ⊆ M) (hpM : P ⊆ insert r M) : ∃ A ∈ G, ∃ B ∈ G, r ∈ A ∧ A.erase r ∈ G ∧ A ⊂ B ∧ B ⊂ insert r M ∧ B.erase r ∉ G := by
    classical
    have hsmall : ∃ S ∈ G, S.Nonempty ∧ S.card ≤ 3 := by
      refine ⟨T, hT, Finset.card_pos.mp ?_, ?_⟩ <;> omega
    have hmissP : P.erase r ∉ G := by
      intro he
      have hlt : P.erase r ⊂ P := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.erase_subset r P, ?_⟩
        intro heq
        have hn : r ∉ P.erase r := Finset.notMem_erase r P
        rw [heq] at hn
        exact hn hr
      have hempty := hatom (P.erase r) he hlt
      have hi : insert r (P.erase r) ∈ G := by
        rw [Finset.insert_erase hr]
        exact hP
      have hs : ({r} : Finset α) ∈ G := by
        simpa [hempty] using hi
      exact hbad ⟨r, singleton_abundant G hc r hs⟩
    let E := G.filter fun A => r ∈ A ∧ ∃ B ∈ G, A ⊆ B ∧ B ⊆ insert r M ∧ B.erase r ∉ G
    let H : Finset (Finset α) → Prop := fun D =>
      D ⊆ G.filter (fun A => r ∈ A) ∧ P ∈ D ∧
      (∀ B ∈ D, ∀ A ∈ G, r ∈ A → A ⊆ B → A ∈ D) ∧
      (∀ A ∈ D, ∀ B ∈ G, (B ∈ D ∨ r ∉ B) → (A ∪ B).erase r ∉ G → A ∪ B ∈ D)
    have hbound : ∀ A ∈ E, A ⊆ insert r M := by
      intro A hA
      obtain ⟨_, _, B, _, hAB, hBM, _⟩ := Finset.mem_filter.mp hA
      intro a ha
      exact hBM (hAB ha)
    have hEH : H E := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A hA
        obtain ⟨ha, hra, _⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨ha, hra⟩
      · exact Finset.mem_filter.mpr ⟨hP, hr, P, hP, fun _ ha => ha, hpM, hmissP⟩
      · intro B hB A hA hra hAB
        obtain ⟨_, _, C, hC, hBC, hCM, hmC⟩ := Finset.mem_filter.mp hB
        refine Finset.mem_filter.mpr ⟨hA, hra, C, hC, ?_, hCM, hmC⟩
        intro a ha
        exact hBC (hAB ha)
      · intro A hA B hB hcond hmiss
        have hBM : B ⊆ insert r M := by
          rcases hcond with he | hn
          · exact hbound B he
          · intro a ha
            exact Finset.mem_insert.mpr (Or.inr (hmax B hB hn ha))
        have hAM := hbound A hA
        obtain ⟨ha, hra, _⟩ := Finset.mem_filter.mp hA
        have hu := hc A ha B hB
        have hru : r ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hra)
        refine Finset.mem_filter.mpr ⟨hu, hru, A ∪ B, hu, fun _ hx => hx, ?_, hmiss⟩
        intro a hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hAM hx
        · exact hBM hx
    obtain ⟨A, hA, hra, hea, hforce⟩ := minimal_counterexample_seed_horn_collision G hc hbad hsmall hmin r P hP hr H (fun _ => Iff.rfl)
    obtain ⟨_, _, B, hB, hAB, hBM, hmiss⟩ := Finset.mem_filter.mp (hforce E hEH)
    refine ⟨A, hA, B, hB, hra, hea, ?_, ?_, hmiss⟩
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨hAB, ?_⟩
      intro heq
      apply hmiss
      rw [← heq]
      exact hea
    · refine Finset.ssubset_iff_subset_ne.mpr ⟨hBM, ?_⟩
      intro heq
      apply hmiss
      rw [heq, Finset.erase_insert hm]
      exact hM

theorem incidence_minimizer_minimal_missing_successor_free_boundary (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ u : α, u ∉ T → 2 * freq G u + 1 ≠ G.card) (P : Finset α) (hP : P ∈ G) (hp : P.Nonempty) (hd : Disjoint P T) (hatom : ∀ W ∈ G, W ⊂ P → W = ∅) (hgap : ∀ Q ∈ G, Q ⊆ P ∪ T → Disjoint Q T ∨ T ⊆ Q) (r : α) (hr : r ∈ P) : ∃ C ∈ G, r ∉ C ∧ (C \ (P ∪ T)).Nonempty ∧ P.erase r ∪ C ∉ G ∧ ((P.erase r) \ C).Nonempty ∧ (∀ A ∈ G, r ∉ A → A ⊆ P ∪ C → A ⊆ C) ∧ ∀ A ∈ G, r ∉ A → A ⊆ P ∪ C → (A \ (P ∪ T)).Nonempty → P ∪ A = P ∪ C := by
    classical
    have pick : ∀ (D : Finset α → Prop) (f : Finset α → ℕ), ∀ X, D X → ∃ C, D C ∧ ∀ A, D A → f C ≤ f A := by
      intro D f
      have aux : ∀ n : ℕ, ∀ X, D X → f X ≤ n → ∃ C, D C ∧ ∀ A, D A → f C ≤ f A := by
        intro n
        induction n with
        | zero =>
          intro X hX hx
          refine ⟨X, hX, ?_⟩
          intro A hA
          omega
        | succ n ih =>
          intro X hX hx
          by_cases h : ∃ A, D A ∧ f A ≤ n
          · obtain ⟨A, hA, ha⟩ := h
            exact ih A hA ha
          refine ⟨X, hX, ?_⟩
          intro A hA
          have hn : ¬ f A ≤ n := fun ha => h ⟨A, hA, ha⟩
          omega
      intro X hX
      exact aux (f X) X hX (le_refl _)
    obtain ⟨B, hB, hrB, heB, hmB⟩ := incidence_minimizer_predecessor_forces_escaping_crossing G hc hbad hmin T hT ht hno P hP hp hd hatom hgap r hr
    let D : Finset α → Prop := fun A => A ∈ G ∧ r ∉ A ∧ (A \ (P ∪ T)).Nonempty ∧ P.erase r ∪ A ∉ G
    obtain ⟨Q, hDQ, hminQ⟩ := pick D (fun A => (P ∪ A).card) B ⟨hB, hrB, heB, hmB⟩
    obtain ⟨hQ, hrQ, heQ, hmQ⟩ := hDQ
    let I : Finset α → Prop := fun A => A ∈ G ∧ r ∉ A ∧ A ⊆ P ∪ Q
    obtain ⟨C, hIC, hmaxC⟩ := pick I (fun A => (P ∪ Q).card - A.card) Q ⟨hQ, hrQ, Finset.subset_union_right⟩
    obtain ⟨hC, hrC, hCs⟩ := hIC
    have htop : ∀ A ∈ G, r ∉ A → A ⊆ P ∪ Q → A ⊆ C := by
      intro A hA hrA hs
      have hu : A ∪ C ⊆ P ∪ Q := Finset.union_subset hs hCs
      have hru : r ∉ A ∪ C := by
        intro h
        exact (Finset.mem_union.mp h).elim hrA hrC
      have hle : (P ∪ Q).card - C.card ≤ (P ∪ Q).card - (A ∪ C).card := hmaxC (A ∪ C) ⟨hc A hA C hC, hru, hu⟩
      by_contra hn
      have hlt := Finset.card_lt_card (show C ⊂ A ∪ C from ⟨Finset.subset_union_right, fun h => hn (Finset.Subset.trans Finset.subset_union_left h)⟩)
      have hb := Finset.card_le_card hu
      omega
    have hQC : Q ⊆ C := htop Q hQ hrQ Finset.subset_union_right
    have hub : P ∪ C ⊆ P ∪ Q := Finset.union_subset Finset.subset_union_left hCs
    have hom : ¬ P.erase r ⊆ C := by
      intro hs
      have he : C = P.erase r ∪ Q := by
        apply Finset.Subset.antisymm _ (Finset.union_subset hs hQC)
        intro x hx
        rcases Finset.mem_union.mp (hCs hx) with h | h
        · have hxr : x ≠ r := by
            intro heq
            subst x
            exact hrC hx
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hxr, h⟩))
        · exact Finset.mem_union.mpr (Or.inr h)
      apply hmQ
      rw [← he]
      exact hC
    have hmiss : ∀ A ∈ G, r ∉ A → A ⊆ P ∪ Q → P.erase r ∪ A ∉ G := by
      intro A hA hrA hs hu
      have hus : P.erase r ∪ A ⊆ P ∪ Q := by
        apply Finset.union_subset _ hs
        intro x hx
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mp hx).2)
      have hru : r ∉ P.erase r ∪ A := by
        intro h
        rcases Finset.mem_union.mp h with h | h
        · exact (Finset.mem_erase.mp h).1 rfl
        · exact hrA h
      exact hom (Finset.Subset.trans Finset.subset_union_left (htop _ hu hru hus))
    refine ⟨C, hC, hrC, ?_, hmiss C hC hrC hCs, ?_, ?_, ?_⟩
    · obtain ⟨x, hx⟩ := heQ
      obtain ⟨hxQ, hxout⟩ := Finset.mem_sdiff.mp hx
      exact ⟨x, Finset.mem_sdiff.mpr ⟨hQC hxQ, hxout⟩⟩
    · by_contra hn
      apply hom
      intro x hx
      by_contra hxc
      exact hn ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxc⟩⟩
    · intro A hA hrA hs
      exact htop A hA hrA (Finset.Subset.trans hs hub)
    · intro A hA hrA hs heA
      have hs' := Finset.Subset.trans hs hub
      have hle : (P ∪ Q).card ≤ (P ∪ A).card := hminQ A ⟨hA, hrA, heA, hmiss A hA hrA hs'⟩
      have hsub : P ∪ A ⊆ P ∪ C := Finset.union_subset Finset.subset_union_left hs
      apply Finset.Subset.antisymm hsub
      by_contra hn
      have hlt := Finset.card_lt_card (show P ∪ A ⊂ P ∪ C from ⟨hsub, hn⟩)
      have hb := Finset.card_le_card hub
      omega

theorem incidence_minimizer_missing_boundary_collision_trace_rigidity (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ u : α, u ∉ T → 2 * freq G u + 1 ≠ G.card) (P : Finset α) (hP : P ∈ G) (hp : P.Nonempty) (hd : Disjoint P T) (hatom : ∀ W ∈ G, W ⊂ P → W = ∅) (hgap : ∀ Q ∈ G, Q ⊆ P ∪ T → Disjoint Q T ∨ T ⊆ Q) (r : α) (hr : r ∈ P) : ∃ C ∈ G, r ∉ C ∧ (C \ (P ∪ T)).Nonempty ∧ P.erase r ∪ C ∉ G ∧ ((P.erase r) \ C).Nonempty ∧ (∀ A ∈ G, r ∉ A → A ⊆ P ∪ C → A ⊆ C) ∧ (∀ A ∈ G, r ∉ A → A ⊆ P ∪ C → (A \ (P ∪ T)).Nonempty → P ∪ A = P ∪ C) ∧ ∀ D ∈ G, r ∈ D → D ⊆ P ∪ C → D.erase r ∈ G → D ∩ T = C ∩ T ∧ insert r C ∈ G ∧ insert r C ⊂ P ∪ C := by
    obtain ⟨C, hC, hrC, heC, hmC, hsC, htop, hfree⟩ := incidence_minimizer_minimal_missing_successor_free_boundary G hc hbad hmin T hT ht hno P hP hp hd hatom hgap r hr
    refine ⟨C, hC, hrC, heC, hmC, hsC, htop, hfree, ?_⟩
    intro D hD hrD hDC hder
    have her : r ∉ D.erase r := by
      intro h
      exact (Finset.mem_erase.mp h).1 rfl
    have hsub : D.erase r ⊆ P ∪ C := Finset.Subset.trans (Finset.erase_subset r D) hDC
    have hlow : D.erase r ⊆ C := htop (D.erase r) hder her hsub
    obtain ⟨s, hs⟩ := hsC
    obtain ⟨hsP, hsC'⟩ := Finset.mem_sdiff.mp hs
    obtain ⟨hsr, hsp⟩ := Finset.mem_erase.mp hsP
    have hsD : s ∉ D := by
      intro h
      exact hsC' (hlow (Finset.mem_erase.mpr ⟨hsr, h⟩))
    have heq : D ∪ C = insert r C := by
      apply Finset.ext
      intro a
      rw [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (ha | ha)
        · by_cases har : a = r
          · exact Or.inl har
          · exact Or.inr (hlow (Finset.mem_erase.mpr ⟨har, ha⟩))
        · exact Or.inr ha
      · rintro (ha | ha)
        · subst a
          exact Or.inl hrD
        · exact Or.inr ha
    have hins : insert r C ∈ G := by
      rw [← heq]
      exact hc D hD C hC
    have hstrict : insert r C ⊂ P ∪ C := by
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with har | haC
        · subst a
          exact Finset.mem_union.mpr (Or.inl hr)
        · exact Finset.mem_union.mpr (Or.inr haC)
      · intro h
        have hsi : s ∈ insert r C := h (Finset.mem_union.mpr (Or.inl hsp))
        exact (Finset.mem_insert.mp hsi).elim hsr hsC'
    refine ⟨?_, hins, hstrict⟩
    apply Finset.Subset.antisymm
    · intro a ha
      obtain ⟨haD, haT⟩ := Finset.mem_inter.mp ha
      have har : a ≠ r := by
        intro h
        subst a
        exact Finset.disjoint_left.mp hd hr haT
      exact Finset.mem_inter.mpr ⟨hlow (Finset.mem_erase.mpr ⟨har, haD⟩), haT⟩
    · intro a ha
      obtain ⟨haC, haT⟩ := Finset.mem_inter.mp ha
      refine Finset.mem_inter.mpr ⟨?_, haT⟩
      have hanP : a ∉ P := by
        intro h
        exact Finset.disjoint_left.mp hd h haT
      by_cases he : ((D.erase r) \ (P ∪ T)).Nonempty
      · have hu := hfree (D.erase r) hder her hsub he
        have hau : a ∈ P ∪ D.erase r := by
          rw [hu]
          exact Finset.mem_union.mpr (Or.inr haC)
        exact (Finset.mem_erase.mp ((Finset.mem_union.mp hau).resolve_left hanP)).2
      have hlocal : D ⊆ P ∪ T := by
        intro b hb
        by_contra hbn
        have hbr : b ≠ r := by
          intro h
          subst b
          exact hbn (Finset.mem_union.mpr (Or.inl hr))
        exact he ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbr, hb⟩, hbn⟩⟩
      rcases hgap D hD hlocal with hdis | hfull
      · have hDP : D ⊆ P := by
          intro b hb
          exact (Finset.mem_union.mp (hlocal hb)).resolve_right (Finset.disjoint_left.mp hdis hb)
        have hproper : D ⊂ P := ⟨hDP, fun h => hsD (h hsp)⟩
        have hzero := hatom D hD hproper
        rw [hzero] at hrD
        simp at hrD
      · exact hfull haT

theorem two_omission_saturated_successor_missing_erasure (G : Finset (Finset α)) (hc : UC G) (P T C : Finset α) (hC : C ∈ G) (r s : α) (hrs : r ≠ s) (homit : P \ C = {r,s}) (hboundary : ∀ B ∈ G, r ∉ B → B ⊆ P ∪ C → (B \ (P ∪ T)).Nonempty → P ∪ B = P ∪ C) (hsat : ∀ B ∈ G, s ∉ B → B ⊆ P ∪ C → (B \ (P ∪ T)).Nonempty → P ∪ B ⊂ P ∪ C → (P ∪ B).erase s ∈ G) (A : Finset α) (hA : A ∈ G) (har : r ∈ A) (has : s ∉ A) (haesc : (A \ (P ∪ T)).Nonempty) (hlt : P ∪ A ⊂ P ∪ C) : (P ∪ C).erase s ∈ G ∧ insert r C ∈ G ∧ (P ∪ A).erase s ∈ G ∧ ((P ∪ A).erase s).erase r ∉ G := by
    obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp hlt
    have hrPC : r ∈ P \ C := by
      rw [homit]
      simp
    have hsPC : s ∈ P \ C := by
      rw [homit]
      simp
    obtain ⟨hrP, _⟩ := Finset.mem_sdiff.mp hrPC
    obtain ⟨hsP, hsC⟩ := Finset.mem_sdiff.mp hsPC
    have haU : A ⊆ P ∪ C := by
      intro x hx
      exact hsub (Finset.mem_union.mpr (Or.inr hx))
    have hsmall := hsat A hA has haU haesc hlt
    have hjoin : (P ∪ A).erase s ∪ C = (P ∪ C).erase s := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨hxs, hxa⟩ := Finset.mem_erase.mp hx
          exact Finset.mem_erase.mpr ⟨hxs, hsub hxa⟩
        · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_union.mpr (Or.inr hx)⟩
          intro he
          subst x
          exact hsC hx
      · intro hx
        obtain ⟨hxs, hxu⟩ := Finset.mem_erase.mp hx
        rcases Finset.mem_union.mp hxu with hx | hx
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hxs, Finset.mem_union.mpr (Or.inl hx)⟩))
        · exact Finset.mem_union.mpr (Or.inr hx)
    have hupper : (P ∪ C).erase s ∈ G := by
      rw [← hjoin]
      exact hc _ hsmall C hC
    have heq : (P ∪ C).erase s = insert r C := by
      apply Finset.ext
      intro x
      constructor
      · intro hx
        obtain ⟨hxs, hxu⟩ := Finset.mem_erase.mp hx
        by_cases hxc : x ∈ C
        · exact Finset.mem_insert.mpr (Or.inr hxc)
        have hxp : x ∈ P := (Finset.mem_union.mp hxu).resolve_right hxc
        have hdiff := Finset.mem_sdiff.mpr ⟨hxp, hxc⟩
        rw [homit] at hdiff
        rcases Finset.mem_insert.mp hdiff with hxr | hxs'
        · exact Finset.mem_insert.mpr (Or.inl hxr)
        · exact False.elim (hxs (Finset.mem_singleton.mp hxs'))
      · intro hx
        rcases Finset.mem_insert.mp hx with hxr | hxc
        · subst x
          exact Finset.mem_erase.mpr ⟨hrs, Finset.mem_union.mpr (Or.inl hrP)⟩
        · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_union.mpr (Or.inr hxc)⟩
          intro he
          subst x
          exact hsC hxc
    refine ⟨hupper, ?_, hsmall, ?_⟩
    · rw [← heq]
      exact hupper
    · intro hmem
      let B := ((P ∪ A).erase s).erase r
      have hbsub : B ⊆ P ∪ A := by
        intro x hx
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      have hbU : B ⊆ P ∪ C := by
        intro x hx
        exact hsub (hbsub hx)
      have hbesc : (B \ (P ∪ T)).Nonempty := by
        obtain ⟨x, hx⟩ := haesc
        obtain ⟨hxa, hxout⟩ := Finset.mem_sdiff.mp hx
        have hxr : x ≠ r := by
          intro he
          subst x
          exact hxout (Finset.mem_union.mpr (Or.inl hrP))
        have hxs : x ≠ s := by
          intro he
          subst x
          exact has hxa
        refine ⟨x, Finset.mem_sdiff.mpr ⟨?_, hxout⟩⟩
        exact Finset.mem_erase.mpr ⟨hxr, Finset.mem_erase.mpr ⟨hxs, Finset.mem_union.mpr (Or.inr hxa)⟩⟩
      have hfull := hboundary B hmem (Finset.notMem_erase r _) hbU hbesc
      apply hne
      apply Finset.ext
      intro x
      constructor
      · exact fun hx => hsub hx
      · intro hx
        rw [← hfull] at hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union.mpr (Or.inl hx)
        · exact hbsub hx

theorem incidence_minimizer_crossing_lexicographic_saturation (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ u : α, u ∉ T → 2 * freq G u + 1 ≠ G.card) (P : Finset α) (hP : P ∈ G) (hp : P.Nonempty) (hd : Disjoint P T) (hatom : ∀ W ∈ G, W ⊂ P → W = ∅) (hgap : ∀ Q ∈ G, Q ⊆ P ∪ T → Disjoint Q T ∨ T ⊆ Q) : ∃ C ∈ G, ∃ r ∈ P, r ∉ C ∧ (C \ (P ∪ T)).Nonempty ∧ P.erase r ∪ C ∉ G ∧ (∀ Q ∈ G, (Q \ (P ∪ T)).Nonempty → P ∪ Q ⊂ P ∪ C → ∀ s ∈ P, s ∉ Q → P.erase s ∪ Q ∈ G) ∧ (∀ Q ∈ G, C ⊂ Q → Q ⊆ P ∪ C → ∀ s ∈ P, s ∉ Q → P.erase s ∪ Q ∈ G) := by
    classical
    let H := G.filter (fun Q => (Q \ (P ∪ T)).Nonempty ∧ ∃ s ∈ P, s ∉ Q ∧ P.erase s ∪ Q ∉ G)
    have hn : H.Nonempty := by
      obtain ⟨x, hx⟩ := hp
      obtain ⟨B, hB, hxB, heB, hmB⟩ := incidence_minimizer_predecessor_forces_escaping_crossing G hc hbad hmin T hT ht hno P hP ⟨x, hx⟩ hd hatom hgap x hx
      exact ⟨B, Finset.mem_filter.mpr ⟨hB, heB, x, hx, hxB, hmB⟩⟩
    have hselect : ∀ L : Finset (Finset α), L.Nonempty → ∃ C ∈ L, ∀ Q ∈ L, (P ∪ C).card ≤ (P ∪ Q).card ∧ ((P ∪ Q).card = (P ∪ C).card → Q.card ≤ C.card) := by
      intro L
      induction L using Finset.induction_on with
      | empty =>
        intro h
        obtain ⟨A, hA⟩ := h
        exact False.elim (Finset.notMem_empty A hA)
      | insert A L ha ih =>
        intro h
        by_cases hl : L.Nonempty
        · obtain ⟨D, hD, hopt⟩ := ih hl
          by_cases hb : (P ∪ A).card < (P ∪ D).card ∨ ((P ∪ A).card = (P ∪ D).card ∧ D.card ≤ A.card)
          · use A, Finset.mem_insert_self A L
            intro Q hQ
            rcases Finset.mem_insert.mp hQ with heq | hmem
            · subst Q
              exact ⟨le_rfl, fun _ => le_rfl⟩
            · obtain ⟨h1, h2⟩ := hopt Q hmem
              constructor
              · omega
              · intro he
                omega
          · use D, Finset.mem_insert_of_mem hD
            intro Q hQ
            rcases Finset.mem_insert.mp hQ with heq | hmem
            · subst Q
              constructor
              · omega
              · intro he
                omega
            · exact hopt Q hmem
        · use A, Finset.mem_insert_self A L
          intro Q hQ
          rcases Finset.mem_insert.mp hQ with heq | hmem
          · subst Q
            exact ⟨le_rfl, fun _ => le_rfl⟩
          · exact False.elim (hl ⟨Q, hmem⟩)
    obtain ⟨C, hCH, hopt⟩ := hselect H hn
    obtain ⟨hC, heC, r, hr, hrC, hmC⟩ := Finset.mem_filter.mp hCH
    use C, hC, r, hr, hrC, heC, hmC
    constructor
    · intro Q hQ heQ hstrict s hs hsQ
      by_contra hm
      have hQH : Q ∈ H := Finset.mem_filter.mpr ⟨hQ, heQ, s, hs, hsQ, hm⟩
      exact (Nat.not_lt_of_ge (hopt Q hQH).1) (Finset.card_lt_card hstrict)
    · intro Q hQ hstrict hsub s hs hsQ
      by_contra hm
      have heQ : (Q \ (P ∪ T)).Nonempty := by
        obtain ⟨a, ha⟩ := heC
        obtain ⟨haC, han⟩ := Finset.mem_sdiff.mp ha
        exact ⟨a, Finset.mem_sdiff.mpr ⟨hstrict.1 haC, han⟩⟩
      have hQH : Q ∈ H := Finset.mem_filter.mpr ⟨hQ, heQ, s, hs, hsQ, hm⟩
      have heq : P ∪ Q = P ∪ C := by
        apply Finset.Subset.antisymm
        · apply Finset.union_subset
          · intro a ha
            exact Finset.mem_union.mpr (Or.inl ha)
          · exact hsub
        · exact Finset.union_subset_union (Finset.Subset.refl P) hstrict.1
      have hle := (hopt Q hQH).2 (congrArg Finset.card heq)
      exact (Nat.not_lt_of_ge hle) (Finset.card_lt_card hstrict)

theorem incidence_minimizer_smaller_successor_horn_escape (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (P C : Finset α) (hP : P ∈ G) (hatom : ∀ W ∈ G, W ⊂ P → W = ∅) (hgap : ∀ Q ∈ G, Q ⊆ P ∪ T → Disjoint Q T ∨ T ⊆ Q) (r : α) (hr : r ∈ P) (hboundary : ∀ B ∈ G, r ∉ B → B ⊆ P ∪ C → (B \ (P ∪ T)).Nonempty → P ∪ B = P ∪ C) (D : Finset α) (hD : D ∈ G) (hrD : r ∈ D) (hlt : P ∪ D ⊂ P ∪ C) (htrace : ¬ T ⊆ D) : ∃ X ∈ G, ∃ B ∈ G, r ∈ X ∧ X ⊆ D ∧ r ∉ B ∧ (B \ D).Nonempty ∧ (X ∪ B).erase r ∉ G ∧ (¬ B ⊆ P ∪ C ∨ T ⊆ B ∨ P ∪ B = P ∪ C) := by
    classical
    have hsmall : ∃ S ∈ G, S.Nonempty ∧ S.card ≤ 3 := by
      refine ⟨T, hT, Finset.card_pos.mp ?_, le_of_eq ht⟩
      omega
    have hclass : ∀ B ∈ G, r ∉ B → B ≠ ∅ → (¬ B ⊆ P ∪ C ∨ T ⊆ B ∨ P ∪ B = P ∪ C) := by
      intro B hB hrB hn
      by_cases hbc : B ⊆ P ∪ C
      · right
        by_cases hbt : B ⊆ P ∪ T
        · rcases hgap B hB hbt with hd | hf
          · have hbp : B ⊆ P := by
              intro x hx
              exact (Finset.mem_union.mp (hbt hx)).resolve_right (Finset.disjoint_left.mp hd hx)
            have hne : B ≠ P := by
              intro he
              rw [he] at hrB
              exact hrB hr
            exact False.elim (hn (hatom B hB (Finset.ssubset_iff_subset_ne.mpr ⟨hbp, hne⟩)))
          · exact Or.inl hf
        · exact Or.inr (hboundary B hB hrB hbc (Finset.sdiff_nonempty.mpr hbt))
      · exact Or.inl hbc
    have hfree : ∀ B ∈ G, r ∉ B → B ⊆ D → B = ∅ := by
      intro B hB hrB hBD
      by_contra hn
      obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp hlt
      rcases hclass B hB hrB hn with hout | hfull | he
      · apply hout
        intro x hx
        exact hsub (Finset.mem_union.mpr (Or.inr (hBD hx)))
      · apply htrace
        intro x hx
        exact hBD (hfull hx)
      · apply hne
        apply Finset.Subset.antisymm hsub
        rw [← he]
        intro x hx
        rcases Finset.mem_union.mp hx with hxp | hxb
        · exact Finset.mem_union.mpr (Or.inl hxp)
        · exact Finset.mem_union.mpr (Or.inr (hBD hxb))
    let H : Finset (Finset α) → Prop := fun E =>
      E ⊆ G.filter (fun A => r ∈ A) ∧ D ∈ E ∧
      (∀ B ∈ E, ∀ A ∈ G, r ∈ A → A ⊆ B → A ∈ E) ∧
      (∀ A ∈ E, ∀ B ∈ G, (B ∈ E ∨ r ∉ B) → (A ∪ B).erase r ∉ G → A ∪ B ∈ E)
    obtain ⟨A, hA, hra, her, hall⟩ := minimal_counterexample_seed_horn_collision G hc hbad hsmall hmin r D hD hrD H (fun _ => Iff.rfl)
    let E := G.filter (fun X => r ∈ X ∧ X ⊆ D)
    have hnot : ¬ H E := by
      intro hE
      have hAD : A ⊆ D := (Finset.mem_filter.mp (hall E hE)).2.2
      have hrer : r ∉ A.erase r := by
        simp
      have hersub : A.erase r ⊆ D := by
        intro x hx
        exact hAD (Finset.erase_subset r A hx)
      have hempty := hfree (A.erase r) her hrer hersub
      have heq : ({r} : Finset α) = A := by
        have he := Finset.insert_erase hra
        rw [hempty] at he
        exact he
      apply hbad
      refine ⟨r, singleton_abundant G hc r ?_⟩
      rw [heq]
      exact hA
    by_contra hnone
    apply hnot
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X hX
      obtain ⟨hx, hrx, _⟩ := Finset.mem_filter.mp hX
      exact Finset.mem_filter.mpr ⟨hx, hrx⟩
    · refine Finset.mem_filter.mpr ⟨hD, hrD, ?_⟩
      intro x hx
      exact hx
    · intro B hB X hX hrX hXB
      have hBD : B ⊆ D := (Finset.mem_filter.mp hB).2.2
      refine Finset.mem_filter.mpr ⟨hX, hrX, ?_⟩
      intro x hx
      exact hBD (hXB hx)
    · intro X hX B hB hb hmiss
      obtain ⟨hx, hrx, hxd⟩ := Finset.mem_filter.mp hX
      have hbd : B ⊆ D := by
        rcases hb with hbe | hrb
        · exact (Finset.mem_filter.mp hbe).2.2
        · by_contra hout
          have hesc := Finset.sdiff_nonempty.mpr hout
          have hne : B ≠ ∅ := by
            intro he
            rw [he] at hout
            exact hout (Finset.empty_subset D)
          exact hnone ⟨X, hx, B, hB, hrx, hxd, hrb, hesc, hmiss, hclass B hB hrb hne⟩
      refine Finset.mem_filter.mpr ⟨hc X hx B hB, Finset.mem_union.mpr (Or.inl hrx), ?_⟩
      intro x hx
      rcases Finset.mem_union.mp hx with hxx | hxb
      · exact hxd hxx
      · exact hbd hxb

theorem incidence_minimizer_missing_boundary_excludes_pair_trace (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ u : α, u ∉ T → 2 * freq G u + 1 ≠ G.card) (P : Finset α) (hd : Disjoint P T) (hgap : ∀ Q ∈ G, Q ⊆ P ∪ T → Disjoint Q T ∨ T ⊆ Q) (r : α) (C : Finset α) (hC : C ∈ G) (hrC : r ∉ C) (hboundary : ∀ A ∈ G, r ∉ A → A ⊆ P ∪ C → (A \ (P ∪ T)).Nonempty → P ∪ A = P ∪ C) : ∀ x y : α, x ≠ y → C ∩ T ≠ {x,y} := by
    intro x y hne hpair
    obtain ⟨A, hA, B, hB, hAT, hBT, hab⟩ :=
      incidence_minimizer_no_exterior_pair_trace_split G hc hbad hmin T hT ht hno x y hne C hC hpair
    have hAC : A ⊆ C := by
      intro u hu
      rw [← hab]
      exact Finset.mem_union.mpr (Or.inl hu)
    have hrA : r ∉ A := by
      intro hra
      exact hrC (hAC hra)
    have hxAT : x ∈ A ∩ T := by
      rw [hAT]
      exact Finset.mem_singleton_self x
    have hyCT : y ∈ C ∩ T := by
      rw [hpair]
      simp
    obtain ⟨hxA, hxT⟩ := Finset.mem_inter.mp hxAT
    obtain ⟨hyC, hyT⟩ := Finset.mem_inter.mp hyCT
    have hyA : y ∉ A := by
      intro hya
      have hym : y ∈ A ∩ T := Finset.mem_inter.mpr ⟨hya, hyT⟩
      rw [hAT] at hym
      exact hne (Finset.mem_singleton.mp hym).symm
    have hesc : (A \ (P ∪ T)).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hsub
      rcases hgap A hA hsub with hdis | hfull
      · exact Finset.disjoint_left.mp hdis hxA hxT
      · exact hyA (hfull hyT)
    have hsub : A ⊆ P ∪ C := by
      intro u hu
      exact Finset.mem_union.mpr (Or.inr (hAC hu))
    have heq := hboundary A hA hrA hsub hesc
    have hym : y ∈ P ∪ A := by
      rw [heq]
      exact Finset.mem_union.mpr (Or.inr hyC)
    rcases Finset.mem_union.mp hym with hyp | hya
    · exact Finset.disjoint_left.mp hd hyp hyT
    · exact hyA hya

theorem incidence_minimizer_triple_exact_and_irreducible_trace_bound (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ u : α, u ∉ T → 2 * freq G u + 1 ≠ G.card) : (∀ x ∈ T, 2 * freq G x + 1 = G.card) ∧ ∀ P ∈ G, P.Nonempty → P ≠ T → (∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P) → (P ∩ T).card ≤ 1 := by
    classical
    have hsingle : ∀ x ∈ T, ∃ Q ∈ G, Q.Nonempty ∧ Q ≠ T ∧ Q ∩ T = {x} ∧ (∀ A ∈ G, ∀ B ∈ G, A ∪ B = Q → A = Q ∨ B = Q) := by
      intro x hx
      obtain ⟨E, hE, hd, hi, hm, hw, Q, hQ, hsub, htr, hir, hcross⟩ := triple_failure_minimal_exceptional_simultaneous_crossing G hc hbad T hT ht x hx
      have hxQ : x ∈ Q := by
        have h : x ∈ Q ∩ T := by
          rw [htr]
          exact Finset.mem_singleton.mpr rfl
        exact (Finset.mem_inter.mp h).1
      have hne : Q ≠ T := by
        intro he
        rw [he, Finset.inter_self] at htr
        have hcard := congrArg Finset.card htr
        rw [ht, Finset.card_singleton] at hcard
        omega
      exact ⟨Q, hQ, ⟨x, hxQ⟩, hne, htr, hir⟩
    have homit : ∀ P ∈ G, P.Nonempty → P ≠ T → (∀ A ∈ G, ∀ B ∈ G, A ∪ B = P → A = P ∨ B = P) → ∀ x ∈ T, ∃ u ∈ T, u ∉ P ∧ u ≠ x ∧ 2 * freq G u + 1 = G.card := by
      intro P hP hp hpT hirP x hx
      obtain ⟨Q, hQ, hq, hqT, htr, hirQ⟩ := hsingle x hx
      have hxQ : x ∈ Q := by
        have h : x ∈ Q ∩ T := by
          rw [htr]
          exact Finset.mem_singleton.mpr rfl
        exact (Finset.mem_inter.mp h).1
      obtain ⟨hodd, v, hvP, hvf⟩ := incidence_minimizer_irreducible_deletion_exact_frequency G hc hbad hmin T hT ht P hP hp hpT hirP
      by_cases he : P = Q
      · have hvT : v ∈ T := by
          by_contra hv
          exact hno v hv hvf
        refine ⟨v, hvT, hvP, ?_, hvf⟩
        intro hvx
        apply hvP
        rw [he, hvx]
        exact hxQ
      have hQ' : Q ∈ G.erase P := Finset.mem_erase.mpr ⟨Ne.symm he, hQ⟩
      let K := (G.erase P).erase Q
      have hKG : K ⊆ G := by
        intro A hA
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hA).2).2
      have huc : UC K := by
        intro A hA B hB
        obtain ⟨haq, ha'⟩ := Finset.mem_erase.mp hA
        obtain ⟨hbq, hb'⟩ := Finset.mem_erase.mp hB
        obtain ⟨hap, ha⟩ := Finset.mem_erase.mp ha'
        obtain ⟨hbp, hb⟩ := Finset.mem_erase.mp hb'
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hc A ha B hb⟩⟩
        · intro hab
          exact (hirQ A ha B hb hab).elim haq hbq
        · intro hab
          exact (hirP A ha B hb hab).elim hap hbp
      have hTK : T ∈ K := Finset.mem_erase.mpr ⟨Ne.symm hqT, Finset.mem_erase.mpr ⟨Ne.symm hpT, hT⟩⟩
      have hwin : Winner K := by
        by_contra hn
        have hle := hmin K huc ⟨T, hTK, Finset.card_pos.mp (by omega), by omega⟩ hn
        have hs1 := Finset.sum_erase_add (s := G) (fun A : Finset α => A.card) hP
        have hs2 := Finset.sum_erase_add (s := G.erase P) (fun A : Finset α => A.card) hQ'
        have hpos := Finset.card_pos.mpr hp
        change (∑ A ∈ G, A.card) ≤ ∑ A ∈ (G.erase P).erase Q, A.card at hle
        omega
      obtain ⟨u, hu⟩ := hwin
      have hsmall : 2 * freq G u < G.card := by
        by_contra hn
        exact hbad ⟨u, Nat.le_of_not_gt hn⟩
      have hcard : K.card = G.card - 1 - 1 := by
        dsimp [K]
        rw [Finset.card_erase_of_mem hQ', Finset.card_erase_of_mem hP]
      have hfreq : freq K u ≤ freq G u := by
        apply Finset.card_le_card
        intro A hA
        obtain ⟨ha, hua⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨hKG ha, hua⟩
      unfold Abundant at hu
      obtain ⟨k, hk⟩ := hodd
      have hex : 2 * freq G u + 1 = G.card := by omega
      have heq : freq K u = freq G u := by omega
      have havoid : ∀ R ∈ G, R ∉ K → u ∉ R := by
        intro R hR hr huR
        have hRf : R ∈ G.filter (fun A => u ∈ A) := Finset.mem_filter.mpr ⟨hR, huR⟩
        have hsub : K.filter (fun A => u ∈ A) ⊆ (G.filter (fun A => u ∈ A)).erase R := by
          intro A hA
          obtain ⟨ha, hua⟩ := Finset.mem_filter.mp hA
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hKG ha, hua⟩⟩
          intro heA
          subst A
          exact hr ha
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hRf] at hle
        have hpos := Finset.card_pos.mpr (show (G.filter (fun A => u ∈ A)).Nonempty from ⟨R, hRf⟩)
        unfold freq at heq
        omega
      have huP : u ∉ P := by
        apply havoid P hP
        intro h
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
      have huQ : u ∉ Q := by
        apply havoid Q hQ
        intro h
        exact (Finset.mem_erase.mp h).1 rfl
      have huT : u ∈ T := by
        by_contra hn
        exact hno u hn hex
      refine ⟨u, huT, huP, ?_, hex⟩
      intro heux
      exact huQ (heux.symm ▸ hxQ)
    constructor
    · intro x hx
      have htwo : (T.erase x).card = 2 := by
        rw [Finset.card_erase_of_mem hx, ht]
      obtain ⟨y, z, hyz, hyzT⟩ := Finset.card_eq_two.mp htwo
      have hy : y ∈ T := by
        have h : y ∈ T.erase x := by
          rw [hyzT]
          exact Finset.mem_insert_self y _
        exact (Finset.mem_erase.mp h).2
      have hz : z ∈ T := by
        have h : z ∈ T.erase x := by
          rw [hyzT]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr rfl)
        exact (Finset.mem_erase.mp h).2
      obtain ⟨P, hP, hp, hpT, htr, hir⟩ := hsingle y hy
      obtain ⟨u, hu, hup, huz, hex⟩ := homit P hP hp hpT hir z hz
      have hux : u = x := by
        by_contra hne
        have hm : u ∈ T.erase x := Finset.mem_erase.mpr ⟨hne, hu⟩
        rw [hyzT] at hm
        rcases Finset.mem_insert.mp hm with hey | hez
        · apply hup
          have hi : u ∈ P ∩ T := by
            rw [htr]
            exact Finset.mem_singleton.mpr hey
          exact (Finset.mem_inter.mp hi).1
        · exact huz (Finset.mem_singleton.mp hez)
      rw [← hux]
      exact hex
    · intro P hP hp hpT hir
      obtain ⟨_, x, hxp, hxf⟩ := incidence_minimizer_irreducible_deletion_exact_frequency G hc hbad hmin T hT ht P hP hp hpT hir
      have hx : x ∈ T := by
        by_contra hn
        exact hno x hn hxf
      obtain ⟨u, hu, hup, hux, _⟩ := homit P hP hp hpT hir x hx
      have hu' : u ∈ T.erase x := Finset.mem_erase.mpr ⟨hux, hu⟩
      have hsub : P ∩ T ⊆ (T.erase x).erase u := by
        intro a ha
        obtain ⟨hap, hat⟩ := Finset.mem_inter.mp ha
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hat⟩⟩
        · intro he
          subst a
          exact hup hap
        · intro he
          subst a
          exact hxp hap
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hu', Finset.card_erase_of_mem hx, ht] at hle
      omega

theorem incidence_minimizer_free_boundary_trace_at_most_one (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ u : α, u ∉ T → 2 * freq G u + 1 ≠ G.card) (P C : Finset α) (hd : Disjoint P T) (r : α) (hC : C ∈ G) (hrC : r ∉ C) (hesc : (C \ (P ∪ T)).Nonempty) (hboundary : ∀ A ∈ G, r ∉ A → A ⊆ P ∪ C → (A \ (P ∪ T)).Nonempty → P ∪ A = P ∪ C) : (C ∩ T).card ≤ 1 := by
    classical
    obtain ⟨w, hw⟩ := hesc
    have hwC : w ∈ C := (Finset.mem_sdiff.mp hw).1
    have hwout : w ∉ P ∪ T := (Finset.mem_sdiff.mp hw).2
    have hex : ∃ n : ℕ, ∃ D ∈ G, D ⊆ C ∧ w ∈ D ∧ D.card = n := by
      exact ⟨C.card, C, hC, fun _ h => h, hwC, rfl⟩
    obtain ⟨D, hD, hDC, hwD, hcardD⟩ := Nat.find_spec hex
    have hleast : ∀ A ∈ G, A ⊆ D → w ∈ A → A = D := by
      intro A hA hAD hwA
      have hAC : A ⊆ C := by
        intro a ha
        exact hDC (hAD ha)
      have hle : Nat.find hex ≤ A.card := by
        exact Nat.find_min' hex ⟨A, hA, hAC, hwA, rfl⟩
      apply Finset.eq_of_subset_of_card_le hAD
      rw [hcardD]
      exact hle
    have hirr : ∀ A ∈ G, ∀ B ∈ G, A ∪ B = D → A = D ∨ B = D := by
      intro A hA B hB hab
      have hwAB : w ∈ A ∪ B := by
        rw [hab]
        exact hwD
      rcases Finset.mem_union.mp hwAB with hwA | hwB
      · left
        refine hleast A hA ?_ hwA
        intro a ha
        rw [← hab]
        exact Finset.mem_union.mpr (Or.inl ha)
      · right
        refine hleast B hB ?_ hwB
        intro b hb
        rw [← hab]
        exact Finset.mem_union.mpr (Or.inr hb)
    have hne : D ≠ T := by
      intro he
      have hwT : w ∈ T := he ▸ hwD
      exact hwout (Finset.mem_union.mpr (Or.inr hwT))
    have hbound : (D ∩ T).card ≤ 1 := by
      exact (incidence_minimizer_triple_exact_and_irreducible_trace_bound G hc hbad hmin T hT ht hno).2 D hD ⟨w, hwD⟩ hne hirr
    have hrD : r ∉ D := fun hr => hrC (hDC hr)
    have hsub : D ⊆ P ∪ C := by
      intro a ha
      exact Finset.mem_union.mpr (Or.inr (hDC ha))
    have hescD : (D \ (P ∪ T)).Nonempty := by
      exact ⟨w, Finset.mem_sdiff.mpr ⟨hwD, hwout⟩⟩
    have heq : P ∪ D = P ∪ C := hboundary D hD hrD hsub hescD
    have htrace : C ∩ T ⊆ D ∩ T := by
      intro a ha
      have haC : a ∈ C := (Finset.mem_inter.mp ha).1
      have haT : a ∈ T := (Finset.mem_inter.mp ha).2
      have haPD : a ∈ P ∪ D := by
        rw [heq]
        exact Finset.mem_union.mpr (Or.inr haC)
      refine Finset.mem_inter.mpr ⟨?_, haT⟩
      rcases Finset.mem_union.mp haPD with haP | haD
      · exact False.elim (Finset.disjoint_left.mp hd haP haT)
      · exact haD
    exact le_trans (Finset.card_le_card htrace) hbound

theorem two_omission_internal_escape_private_block (G : Finset (Finset α)) (hc : UC G) (P C D B : Finset α) (hC : C ∈ G) (hB : B ∈ G) (hBC : B ⊆ C) (hsat : P ∪ B = P ∪ C) (r s : α) (hrs : r ≠ s) (homit : P \ C = {r,s}) (hD : D ⊆ P ∪ C) (hsD : s ∉ D) (hesc : ∃ X ∈ G, r ∈ X ∧ X ⊆ D ∧ (X ∪ B).erase r ∉ G) : ∃ X ∈ G, ∃ E ∈ G, r ∈ X ∧ X ⊆ D ∧ B ⊆ E ∧ E ⊆ C ∧ (X ∪ E).erase r ∉ G ∧ ((X \ insert r E) ∩ P).Nonempty ∧ (∀ W ∈ G, W ⊂ X → W ⊆ insert r E) ∧ ∀ W ∈ G, E ⊂ W → W ⊆ C → (W \ (X ∪ E)).Nonempty := by
    classical
    have least : ∀ (f : Finset α → ℕ) (R : Finset α → Prop), (∃ A, R A) → ∃ A, R A ∧ ∀ Z, R Z → f A ≤ f Z := by
      intro f R hex
      obtain ⟨A, hA⟩ := hex
      suffices hh : ∀ n : ℕ, (∃ U, R U ∧ f U ≤ n) → ∃ U, R U ∧ ∀ V, R V → f U ≤ f V by
        exact hh (f A) ⟨A, hA, le_rfl⟩
      intro n
      induction n with
      | zero =>
        rintro ⟨U, hU, hf⟩
        refine ⟨U, hU, ?_⟩
        intro V hV
        omega
      | succ n ih =>
        rintro ⟨U, hU, hf⟩
        by_cases hex' : ∃ V, R V ∧ f V ≤ n
        · exact ih hex'
        · refine ⟨U, hU, ?_⟩
          intro V hV
          have hn : ¬ f V ≤ n := fun h => hex' ⟨V, hV, h⟩
          omega
    have hrC : r ∉ C := by
      have hm : r ∈ P \ C := by
        rw [homit]
        exact Finset.mem_insert.mpr (Or.inl rfl)
      exact (Finset.mem_sdiff.mp hm).2
    let good : Finset α → Finset α → Prop := fun E X =>
      X ∈ G ∧ r ∈ X ∧ X ⊆ D ∧ (X ∪ E).erase r ∉ G
    let ok : Finset α → Prop := fun E =>
      E ∈ G ∧ B ⊆ E ∧ E ⊆ C ∧ ∃ X, good E X
    have hok : ∃ E, ok E := by
      refine ⟨B, hB, ?_, hBC, hesc⟩
      intro u hu
      exact hu
    obtain ⟨E, hgoodE, hmax⟩ := least (fun W => C.card - W.card) ok hok
    obtain ⟨hE, hBE, hEC, hpick⟩ := hgoodE
    obtain ⟨X, hgoodX, hmin⟩ := least (fun W => W.card) (good E) hpick
    obtain ⟨hX, hrX, hXD, hmiss⟩ := hgoodX
    have hrE : r ∉ E := fun h => hrC (hEC h)
    have hbase : ∀ W : Finset α, E ⊆ (W ∪ E).erase r := by
      intro W u hu
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_union.mpr (Or.inr hu)⟩
      intro heq
      subst u
      exact hrE hu
    have hXC : ∀ u ∈ X, u ≠ r → u ∈ C := by
      intro u hu hne
      rcases Finset.mem_union.mp (hD (hXD hu)) with hup | huc
      · by_contra hnot
        have hm : u ∈ P \ C := Finset.mem_sdiff.mpr ⟨hup, hnot⟩
        rw [homit] at hm
        rcases Finset.mem_insert.mp hm with heq | hs
        · exact hne heq
        · have heq := Finset.mem_singleton.mp hs
          subst u
          exact hsD (hXD hu)
      · exact huc
    have hstay : ∀ W ∈ G, E ⊂ W → W ⊆ C → (W \ (X ∪ E)).Nonempty := by
      intro W hW hEW hWC
      apply Finset.sdiff_nonempty.mpr
      intro hsub
      have heq : X ∪ W = X ∪ E := by
        ext u
        constructor
        · intro hu
          rcases Finset.mem_union.mp hu with hx | hw
          · exact Finset.mem_union.mpr (Or.inl hx)
          · exact hsub hw
        · intro hu
          rcases Finset.mem_union.mp hu with hx | he
          · exact Finset.mem_union.mpr (Or.inl hx)
          · exact Finset.mem_union.mpr (Or.inr (hEW.1 he))
      have hmissW : (X ∪ W).erase r ∉ G := by
        rw [heq]
        exact hmiss
      have hBW : B ⊆ W := by
        intro u hu
        exact hEW.1 (hBE hu)
      have hokW : ok W := ⟨hW, hBW, hWC, X, hX, hrX, hXD, hmissW⟩
      have hle : C.card - E.card ≤ C.card - W.card := hmax W hokW
      have hlt := Finset.card_lt_card hEW
      have hbound := Finset.card_le_card hWC
      omega
    have hout : ((X ∪ E).erase r \ E).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hsub
      have heq : (X ∪ E).erase r = E := by
        ext u
        exact ⟨fun hu => hsub hu, fun hu => hbase X hu⟩
      apply hmiss
      rw [heq]
      exact hE
    obtain ⟨p, hp⟩ := hout
    obtain ⟨hper, hpE⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr, hpXE⟩ := Finset.mem_erase.mp hper
    have hpX : p ∈ X := by
      rcases Finset.mem_union.mp hpXE with hx | he
      · exact hx
      · exact (hpE he).elim
    have hpP : p ∈ P := by
      have hm : p ∈ P ∪ B := by
        rw [hsat]
        exact Finset.mem_union.mpr (Or.inr (hXC p hpX hpr))
      rcases Finset.mem_union.mp hm with hp' | hb
      · exact hp'
      · exact (hpE (hBE hb)).elim
    have hpriv : ((X \ insert r E) ∩ P).Nonempty := by
      refine ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpX, ?_⟩, hpP⟩⟩
      intro hm
      rcases Finset.mem_insert.mp hm with heq | he
      · exact hpr heq
      · exact hpE he
    refine ⟨X, hX, E, hE, hrX, hXD, hBE, hEC, hmiss, hpriv, ?_, hstay⟩
    intro W hW hWX
    have hWD : W ⊆ D := by
      intro u hu
      exact hXD (hWX.1 hu)
    have hsurv : (W ∪ E).erase r ∈ G := by
      by_cases hrW : r ∈ W
      · by_contra hfail
        have hgoodW : good E W := ⟨hW, hrW, hWD, hfail⟩
        have hle : X.card ≤ W.card := hmin W hgoodW
        have hlt := Finset.card_lt_card hWX
        omega
      · have hrWE : r ∉ W ∪ E := by
          intro hm
          rcases Finset.mem_union.mp hm with hw | he
          · exact hrW hw
          · exact hrE he
        rw [Finset.erase_eq_of_notMem hrWE]
        exact hc W hW E hE
    have hsubC : (W ∪ E).erase r ⊆ C := by
      intro u hu
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hu
      rcases Finset.mem_union.mp hm with hw | he
      · exact hXC u (hWX.1 hw) hne
      · exact hEC he
    have hsubXE : (W ∪ E).erase r ⊆ X ∪ E := by
      intro u hu
      rcases Finset.mem_union.mp (Finset.mem_erase.mp hu).2 with hw | he
      · exact Finset.mem_union.mpr (Or.inl (hWX.1 hw))
      · exact Finset.mem_union.mpr (Or.inr he)
    intro u hu
    apply Finset.mem_insert.mpr
    by_cases hur : u = r
    · exact Or.inl hur
    · right
      by_contra hne
      have hum : u ∈ (W ∪ E).erase r :=
        Finset.mem_erase.mpr ⟨hur, Finset.mem_union.mpr (Or.inl hu)⟩
      have hstrict : E ⊂ (W ∪ E).erase r := by
        refine ⟨hbase W, ?_⟩
        intro hsub
        exact hne (hsub hum)
      obtain ⟨v, hv⟩ := hstay ((W ∪ E).erase r) hsurv hstrict hsubC
      obtain ⟨hvm, hvn⟩ := Finset.mem_sdiff.mp hv
      exact hvn (hsubXE hvm)

theorem incidence_minimizer_free_boundary_all_nonempty_subrows_preserve_exterior (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (hno : ∀ u : α, u ∉ T → 2 * freq G u + 1 ≠ G.card) (P C : Finset α) (hP : P ∈ G) (hd : Disjoint P T) (hatom : ∀ W ∈ G, W ⊂ P → W = ∅) (hgap : ∀ Q ∈ G, Q ⊆ P ∪ T → Disjoint Q T ∨ T ⊆ Q) (r : α) (hr : r ∈ P) (hC : C ∈ G) (hrC : r ∉ C) (hesc : (C \ (P ∪ T)).Nonempty) (hboundary : ∀ A ∈ G, r ∉ A → A ⊆ P ∪ C → (A \ (P ∪ T)).Nonempty → P ∪ A = P ∪ C) : ∀ A ∈ G, A.Nonempty → A ⊆ C → A \ P = C \ P ∧ A ∩ T = C ∩ T ∧ (P.erase r ∪ A = P.erase r ∪ C) := by
    have hbound := incidence_minimizer_free_boundary_trace_at_most_one G hc hbad hmin T hT ht hno P C hd r hC hrC hesc hboundary
    intro A hA hne hAC
    have hrA : r ∉ A := fun h => hrC (hAC h)
    have hescA : (A \ (P ∪ T)).Nonempty := by
      by_contra hn
      have hsub : A ⊆ P ∪ T := by
        intro a ha
        by_contra hout
        exact hn ⟨a, Finset.mem_sdiff.mpr ⟨ha, hout⟩⟩
      rcases hgap A hA hsub with hdis | hall
      · have hAP : A ⊆ P := by
          intro a ha
          rcases Finset.mem_union.mp (hsub ha) with hp | htA
          · exact hp
          · exact False.elim (Finset.disjoint_left.mp hdis ha htA)
        have hlt : A ⊂ P := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hAP, ?_⟩
          intro heq
          apply hrA
          rw [heq]
          exact hr
        exact hne.ne_empty (hatom A hA hlt)
      · have hsubT : T ⊆ C ∩ T := by
          intro a ha
          exact Finset.mem_inter.mpr ⟨hAC (hall ha), ha⟩
        have hle := Finset.card_le_card hsubT
        omega
    have hsubC : A ⊆ P ∪ C := by
      intro a ha
      exact Finset.mem_union.mpr (Or.inr (hAC ha))
    have hjoin : P ∪ A = P ∪ C := hboundary A hA hrA hsubC hescA
    have hcover : ∀ a ∈ C, a ∉ P → a ∈ A := by
      intro a ha hout
      have hmem : a ∈ P ∪ A := by
        rw [hjoin]
        exact Finset.mem_union.mpr (Or.inr ha)
      exact (Finset.mem_union.mp hmem).resolve_left hout
    refine ⟨?_, ?_, ?_⟩
    · apply Finset.ext
      intro a
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · intro h
        exact ⟨hAC h.1, h.2⟩
      · intro h
        exact ⟨hcover a h.1 h.2, h.2⟩
    · apply Finset.ext
      intro a
      rw [Finset.mem_inter, Finset.mem_inter]
      constructor
      · intro h
        exact ⟨hAC h.1, h.2⟩
      · intro h
        have hout : a ∉ P := fun hp => Finset.disjoint_left.mp hd hp h.2
        exact ⟨hcover a h.1 hout, h.2⟩
    · apply Finset.ext
      intro a
      rw [Finset.mem_union, Finset.mem_union]
      constructor
      · intro h
        rcases h with hp | ha
        · exact Or.inl hp
        · exact Or.inr (hAC ha)
      · intro h
        rcases h with hp | ha
        · exact Or.inl hp
        · by_cases hp : a ∈ P
          · left
            refine Finset.mem_erase.mpr ⟨?_, hp⟩
            intro heq
            subst a
            exact hrC ha
          · exact Or.inr (hcover a ha hp)

theorem incidence_minimizer_private_point_local_collision_or_escape (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (X E C : Finset α) (hX : X ∈ G) (hE : E ∈ G) (hEC : E ⊆ C) (r p : α) (hrC : r ∉ C) (hrX : r ∈ X) (hXC : X.erase r ⊆ C) (hpX : p ∈ X) (hpE : p ∉ insert r E) (hmax : ∀ W ∈ G, E ⊂ W → W ⊆ C → (W \ (X ∪ E)).Nonempty) : (∃ A ∈ G, A ⊆ X ∪ E ∧ p ∈ A ∧ r ∈ A.erase p ∧ A.erase p ∈ G) ∨ ∃ A ∈ G, ∃ B ∈ G, A ⊆ X ∪ E ∧ p ∈ A ∧ r ∈ A ∧ p ∉ B ∧ (B \ (X ∪ E)).Nonempty ∧ (A ∪ B).erase p ∉ G := by
    classical
    have hpne : p ≠ r := by
      intro heq
      exact hpE (Finset.mem_insert.mpr (Or.inl heq))
    have hpnot : p ∉ E := by
      intro hp
      exact hpE (Finset.mem_insert.mpr (Or.inr hp))
    have hlocal : ∀ A ∈ G, A ⊆ X ∪ E → p ∈ A → r ∈ A := by
      intro A hA hsub hpA
      by_contra hrA
      have hAC : A ⊆ C := by
        intro u hu
        rcases Finset.mem_union.mp (hsub hu) with hx | he
        · apply hXC
          apply Finset.mem_erase.mpr
          refine ⟨?_, hx⟩
          intro heq
          subst u
          exact hrA hu
        · exact hEC he
      have hlt : E ⊂ E ∪ A := by
        apply (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
        exact ⟨p, Finset.mem_union.mpr (Or.inr hpA), hpnot⟩
      have huc : E ∪ A ⊆ C := by
        intro u hu
        rcases Finset.mem_union.mp hu with he | ha
        · exact hEC he
        · exact hAC ha
      obtain ⟨u, hu⟩ := hmax (E ∪ A) (hc E hE A hA) hlt huc
      obtain ⟨hu, hout⟩ := Finset.mem_sdiff.mp hu
      apply hout
      rcases Finset.mem_union.mp hu with he | ha
      · exact Finset.mem_union.mpr (Or.inr he)
      · exact hsub ha
    by_cases hex : ∃ A ∈ G, ∃ B ∈ G, A ⊆ X ∪ E ∧ p ∈ A ∧ r ∈ A ∧ p ∉ B ∧ (B \ (X ∪ E)).Nonempty ∧ (A ∪ B).erase p ∉ G
    · exact Or.inr hex
    left
    have hsmall : ∃ S ∈ G, S.Nonempty ∧ S.card ≤ 3 := by
      refine ⟨T, hT, Finset.card_pos.mp ?_, le_of_eq ht⟩
      omega
    let H : Finset (Finset α) → Prop := fun L =>
      L ⊆ G.filter (fun A => p ∈ A) ∧ X ∈ L ∧
      (∀ B ∈ L, ∀ A ∈ G, p ∈ A → A ⊆ B → A ∈ L) ∧
      (∀ A ∈ L, ∀ B ∈ G, (B ∈ L ∨ p ∉ B) → (A ∪ B).erase p ∉ G → A ∪ B ∈ L)
    let L := G.filter (fun A => p ∈ A ∧ A ⊆ X ∪ E)
    have hL : H L := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro A hA
        obtain ⟨ha, hp, _⟩ := Finset.mem_filter.mp hA
        exact Finset.mem_filter.mpr ⟨ha, hp⟩
      · exact Finset.mem_filter.mpr ⟨hX, hpX, Finset.subset_union_left⟩
      · intro B hB A hA hpA hAB
        obtain ⟨_, _, hsub⟩ := Finset.mem_filter.mp hB
        refine Finset.mem_filter.mpr ⟨hA, hpA, ?_⟩
        intro u hu
        exact hsub (hAB hu)
      · intro A hA B hB hchoice hmiss
        obtain ⟨ha, hpA, hsub⟩ := Finset.mem_filter.mp hA
        have hBsub : B ⊆ X ∪ E := by
          rcases hchoice with hBL | hpB
          · exact (Finset.mem_filter.mp hBL).2.2
          · by_contra hn
            exact hex ⟨A, ha, B, hB, hsub, hpA, hlocal A ha hsub hpA, hpB, Finset.sdiff_nonempty.mpr hn, hmiss⟩
        refine Finset.mem_filter.mpr ⟨hc A ha B hB, Finset.mem_union.mpr (Or.inl hpA), ?_⟩
        intro u hu
        rcases Finset.mem_union.mp hu with hua | hub
        · exact hsub hua
        · exact hBsub hub
    obtain ⟨A, hA, hpA, herase, hall⟩ := minimal_counterexample_seed_horn_collision G hc hbad hsmall hmin p X hX hpX H (fun _ => Iff.rfl)
    have hsub : A ⊆ X ∪ E := (Finset.mem_filter.mp (hall L hL)).2.2
    exact ⟨A, hA, hsub, hpA, Finset.mem_erase.mpr ⟨Ne.symm hpne, hlocal A hA hsub hpA⟩, herase⟩

theorem incidence_minimizer_minimal_internal_escape_forces_external_lower_partner (G : Finset (Finset α)) (hc : UC G) (hbad : ¬ Winner G) (hmin : ∀ K : Finset (Finset α), UC K → (∃ S ∈ K, S.Nonempty ∧ S.card ≤ 3) → ¬ Winner K → (∑ A ∈ G, A.card) ≤ ∑ A ∈ K, A.card) (T : Finset α) (hT : T ∈ G) (ht : T.card = 3) (P C X : Finset α) (hP : P ∈ G) (hatom : ∀ W ∈ G, W ⊂ P → W = ∅) (hgap : ∀ Q ∈ G, Q ⊆ P ∪ T → Disjoint Q T ∨ T ⊆ Q) (r s : α) (hr : r ∈ P) (homit : P \ C = {r,s}) (hboundary : ∀ B ∈ G, r ∉ B → B ⊆ P ∪ C → (B \ (P ∪ T)).Nonempty → P ∪ B = P ∪ C) (hX : X ∈ G) (hrX : r ∈ X) (hlt : P ∪ X ⊂ P ∪ C) (htrace : ¬ T ⊆ X) (hminimal : ∀ W ∈ G, W ⊂ X → r ∈ W → ∀ B ∈ G, B ⊆ C → (W ∪ B).erase r ∈ G) (p : α) (hp : p ∈ X) (hpr : p ≠ r) (hcollision : X.erase p ∈ G) : ∃ W ∈ G, ∃ B ∈ G, r ∈ W ∧ W ⊆ X.erase p ∧ r ∉ B ∧ (W ∪ B).erase r ∉ G ∧ (s ∈ B ∨ ¬ B ⊆ P ∪ C) := by
    have hrD : r ∈ X.erase p := by
      exact Finset.mem_erase.mpr ⟨hpr.symm, hrX⟩
    have hle : P ∪ X.erase p ⊆ P ∪ X := by
      exact Finset.union_subset_union (fun _ hu => hu) (Finset.erase_subset p X)
    have hltD : P ∪ X.erase p ⊂ P ∪ C := by
      refine ⟨?_, ?_⟩
      · intro u hu
        exact hlt.1 (hle hu)
      · intro hback
        apply hlt.2
        intro u hu
        exact hle (hback hu)
    have htraceD : ¬ T ⊆ X.erase p := by
      intro hsub
      apply htrace
      intro u hu
      exact Finset.erase_subset p X (hsub hu)
    obtain ⟨W, hW, B, hB, hrW, hWD, hrB, _, hmiss, _⟩ :=
      incidence_minimizer_smaller_successor_horn_escape G hc hbad hmin T hT ht P C hP hatom hgap r hr hboundary (X.erase p) hcollision hrD hltD htraceD
    have hWX : W ⊂ X := by
      refine ⟨?_, ?_⟩
      · intro u hu
        exact Finset.erase_subset p X (hWD hu)
      · intro hback
        exact (Finset.erase_ssubset hp).2 (fun _ hu => hWD (hback hu))
    refine ⟨W, hW, B, hB, hrW, hWD, hrB, hmiss, ?_⟩
    by_cases hs : s ∈ B
    · exact Or.inl hs
    right
    intro hBC
    apply hmiss
    apply hminimal W hW hWX hrW B hB
    intro u hu
    rcases Finset.mem_union.mp (hBC hu) with huP | huC
    · by_contra hn
      have hdiff : u ∈ P \ C := Finset.mem_sdiff.mpr ⟨huP, hn⟩
      rw [homit] at hdiff
      rcases Finset.mem_insert.mp hdiff with heq | heq
      · subst u
        exact hrB hu
      · have hus : u = s := Finset.mem_singleton.mp heq
        subst u
        exact hs hu
    · exact huC

end Frankl
#print axioms Frankl.singleton_abundant
#print axioms Frankl.pair_abundant
#print axioms Frankl.triple_missing_pair_bound
#print axioms Frankl.triple_no_z_twins_abundant
#print axioms Frankl.triple_completed_twins_winner
#print axioms Frankl.triple_twin_repair_bound
#print axioms Frankl.triple_repaired_twins_winner
#print axioms Frankl.triple_variable_twin_repair_bound
#print axioms Frankl.triple_variable_repaired_twins_winner
#print axioms Frankl.triple_trace_twin_repair_bound
#print axioms Frankl.triple_trace_repaired_twins_winner
#print axioms Frankl.twin_outside_abundant
#print axioms Frankl.triple_minimal_twin_outside_winner
#print axioms Frankl.outside_abundant_of_erasable_double_fibers
#print axioms Frankl.twin_outside_abundant_of_joint_erasures
#print axioms Frankl.triple_minimal_twin_joint_erasures_winner
#print axioms Frankl.union_fiber_erasure_capacity
#print axioms Frankl.outside_abundant_of_erasure_capacity
#print axioms Frankl.twin_outside_abundant_of_erasure_capacity
#print axioms Frankl.triple_minimal_twin_erasure_capacity_winner
#print axioms Frankl.union_fiber_multiple_erasure_capacity
#print axioms Frankl.outside_abundant_of_multiple_erasure_capacity
#print axioms Frankl.twin_outside_abundant_of_multiple_erasure_capacity
#print axioms Frankl.triple_minimal_twin_multiple_erasure_capacity_winner
#print axioms Frankl.fiber_capacity_injective_compensation
#print axioms Frankl.selective_erasure_downward
#print axioms Frankl.selective_erasure_union_forced
#print axioms Frankl.selective_erasure_uc_of_horn
#print axioms Frankl.selective_erasure_card_iff_no_collision
#print axioms Frankl.seed_horn_closure_closed
#print axioms Frankl.seed_horn_closure_collision_free_iff
#print axioms Frankl.greatest_triple_label_of_path_separation
#print axioms Frankl.strict_label_descent_after_greatest_deletion
#print axioms Frankl.exclusive_path_with_neutral_interior
#print axioms Frankl.neutral_path_shortcut_of_outside_intersection
#print axioms Frankl.chordless_neutral_path_of_reachability
#print axioms Frankl.outside_witness_incidence_on_chordless_path
#print axioms Frankl.injective_outside_witnesses_on_chordless_path
#print axioms Frankl.injective_generators_on_chordless_neutral_path
#print axioms Frankl.induced_incidence_cycle_of_chordless_neutral_path
#print axioms Frankl.path_separation_of_induced_incidence_cycle_exclusion
#print axioms Frankl.hereditary_greatest_triple_label_of_cycle_exclusion
#print axioms Frankl.triple_label_descent_depth_bound
#print axioms Frankl.lost_union_iff_deleted_coverage_witness
#print axioms Frankl.abundant_after_deletion_iff_frequency_loss
#print axioms Frankl.winner_after_generator_deletion_avoids_common_label
#print axioms Frankl.minimal_triple_counterexample_deletion_deficit
#print axioms Frankl.lost_union_product_of_disjoint_generator_block
#print axioms Frankl.lost_union_frequency_scaling_of_disjoint_block
#print axioms Frankl.lost_union_product_of_constant_trace_block
#print axioms Frankl.outside_abundance_iff_of_private_union_product
#print axioms Frankl.retained_winner_fails_constant_trace_saturation
#print axioms Frankl.strict_collision_of_abundance_loss_under_saturation
#print axioms Frankl.retained_winner_forces_trace_extension_generator
#print axioms Frankl.minimal_triple_counterexample_forces_trace_extension_generator
#print axioms Frankl.lost_union_bijection_with_compatible_boundary_traces
#print axioms Frankl.boundary_saturation_fibers_closed_under_union
#print axioms Frankl.singleton_boundary_fiber_loss_forces_collision_or_overlap
#print axioms Frankl.singleton_boundary_loss_forces_collision_or_frequency_split
#print axioms Frankl.boundary_abundance_lifts_through_compatible_fiber
#print axioms Frankl.boundary_abundance_on_private_projection_slice
#print axioms Frankl.boundary_abundance_on_lost_family
#print axioms Frankl.retained_winner_avoids_boundary_and_loses_projection_slice
#print axioms Frankl.outside_abundance_iff_on_compatible_projection_slice
#print axioms Frankl.retained_winner_forces_boundary_collision_or_frequency_split
#print axioms Frankl.boundary_collision_forces_saturating_generator
#print axioms Frankl.boundary_collision_generator_dichotomy
#print axioms Frankl.collision_free_losing_projection_requires_both_boundary_traces
#print axioms Frankl.mixed_boundary_projection_exact_winner_frequency
#print axioms Frankl.collision_free_projection_loss_requires_excess_boundary_deficit
#print axioms Frankl.collision_free_loss_bounds_boundary_saturable_off_sets
#print axioms Frankl.collision_free_loss_bounds_boundary_generator_cone
#print axioms Frankl.collision_free_loss_bounds_union_of_boundary_generator_cones
#print axioms Frankl.nonempty_boundary_cone_forces_winner_support_containment
#print axioms Frankl.collision_free_retained_winner_excludes_boundary_cones
#print axioms Frankl.empty_boundary_cones_force_private_residual_support
#print axioms Frankl.collision_free_retained_winner_forces_private_boundary_cover
#print axioms Frankl.private_boundary_cover_has_irredundant_generator_subcover
#print axioms Frankl.irredundant_boundary_cover_embeds_boolean_cube
#print axioms Frankl.translated_boundary_cube_trace_product_inclusion
#print axioms Frankl.selective_erasure_freq_exact
#print axioms Frankl.selective_erasure_incidence_exact
#print axioms Frankl.selective_erasure_preserves_small_nonempty_row
#print axioms Frankl.minimal_counterexample_selective_erasure_collision
#print axioms Frankl.residual_fibre_translated_cube_section
#print axioms Frankl.minimal_counterexample_seed_horn_collision
#print axioms Frankl.deficient_residual_fibre_has_simultaneous_strict_extensions
#print axioms Frankl.triple_seed_downward_collision_normal_form
#print axioms Frankl.off_cover_realizers_below_boundary_generator_label
#print axioms Frankl.deficient_residual_fibre_bounds_simultaneous_anchor_count
#print axioms Frankl.missing_saturation_cover_collision_or_escape
#print axioms Frankl.incomparable_triple_anchors_force_full_blocker_label
#print axioms Frankl.escaping_join_supported_singleton_or_unsupported_point
#print axioms Frankl.nested_triple_anchors_force_opposite_blocked_corner
#print axioms Frankl.supported_escape_reduces_to_free_parent
#print axioms Frankl.proper_boundary_class_greatest_and_triple_predecessor
#print axioms Frankl.supported_escape_normalizes_comparable_context
#print axioms Frankl.off_triple_boundary_predecessor_has_lower_label_extension
#print axioms Frankl.normalized_pair_excludes_complementary_missing_context
#print axioms Frankl.empty_label_saturated_row_dominates_t_free_class
#print axioms Frankl.saturated_free_rows_reflect_boundary_join_order
#print axioms Frankl.normalized_pair_two_generators_uniform_residual
#print axioms Frankl.saturated_free_rows_card_le_boundary_frequency
#print axioms Frankl.missing_singleton_extension_forces_pair_label
#print axioms Frankl.free_boundary_class_unique_saturated_maximum
#print axioms Frankl.normalized_pair_forced_generator_uniform_residual
#print axioms Frankl.third_point_generator_transports_free_class_saturation
#print axioms Frankl.paired_boundary_classes_force_upper_erasure
#print axioms Frankl.upper_generator_uniform_lower_extension
#print axioms Frankl.paired_free_boundary_upper_erase_generator_cover
#print axioms Frankl.unsupported_upper_point_excludes_all_z_free_subrows
#print axioms Frankl.missing_upper_erasure_uniform_boundary_obstruction
#print axioms Frankl.failed_upper_erasure_uniform_boundary_obstruction
#print axioms Frankl.missing_erasure_selects_boundary_independent_unsupported_point
#print axioms Frankl.unsupported_point_excludes_z_free_boundary_unions
#print axioms Frankl.singleton_trace_overlap_forces_boundary_union_disjoint
#print axioms Frankl.pointwise_boundary_cover_recovers_upper_erasure
#print axioms Frankl.failed_erasure_simultaneous_generator_and_row_obstruction
#print axioms Frankl.paired_boundary_union_erasure_recovers_lower_class
#print axioms Frankl.singleton_trace_generator_disjoint_boundary_union
#print axioms Frankl.singleton_trace_generator_uniform_boundary_insertion
#print axioms Frankl.restricted_generators_admit_singleton_trace_support_cut
#print axioms Frankl.empty_trace_saturation_invariant_under_trace_union
#print axioms Frankl.generator_support_cut_closed_under_row_splicing
#print axioms Frankl.paired_saturated_boundary_classes_insertion_image
#print axioms Frankl.restricted_support_cut_erasure_repair_localizes
#print axioms Frankl.exterior_invalid_rows_closed_under_interior_adjoining
#print axioms Frankl.unrestricted_erasure_repair_requires_mixed_cut_escape
#print axioms Frankl.inaccessible_escape_point_forces_empty_trace_repair_bridge
#print axioms Frankl.singleton_trace_neutral_reach_excludes_z_free_boundary
#print axioms Frankl.invalid_exterior_forces_uniform_mixed_trace_label
#print axioms Frankl.neutral_reachable_support_restricted_generator_cut
#print axioms Frankl.restricted_product_exact_abundance_criterion
#print axioms Frankl.neutral_reachable_support_is_restricted_top
#print axioms Frankl.invalid_exterior_deficit_requires_simultaneous_interior_blockers
#print axioms Frankl.minimal_exterior_lift_forces_private_generator_dependencies
#print axioms Frankl.minimal_lift_private_exterior_point_forces_uniform_mixed_exchange
#print axioms Frankl.minimal_lift_minimal_cover_trace_encoding
#print axioms Frankl.minimal_lift_private_dependencies_avoid_restricted_exterior_support
#print axioms Frankl.minimal_lift_recovered_from_dominating_exterior_demands
#print axioms Frankl.exclusive_minimal_lift_residual_projection_packing
#print axioms Frankl.retained_demand_forces_uniform_minimal_lift_exchange
#print axioms Frankl.ranked_lift_residual_projection_exact_packing
#print axioms Frankl.inaccessible_pair_single_demand_conflict_excludes_minimal_extensions
#print axioms Frankl.inaccessible_trace_capacity_deficit_excludes_minimal_extensions
#print axioms Frankl.exclusive_extension_iff_persistent_private_exterior_dependencies
#print axioms Frankl.inaccessible_avoiding_traces_exclude_ranked_lift_extensions
#print axioms Frankl.competing_minimal_lift_residuals_bounded_by_private_exchange_events
#print axioms Frankl.ranked_lift_packing_with_inaccessible_avoiding_rows
#print axioms Frankl.competing_lift_iff_all_private_witnesses_activated
#print axioms Frankl.forced_trace_core_excludes_minimal_extensions_below_ceiling
#print axioms Frankl.opposite_private_exchange_labels_force_separated_residual_thresholds
#print axioms Frankl.separated_ceiling_points_supply_excluded_interval_rows
#print axioms Frankl.collapsed_ceiling_profiles_force_incomparable_avoiding_rows
#print axioms Frankl.opposite_exchange_components_split_retained_residuals
#print axioms Frankl.escaping_minimal_extension_forces_new_core_avoiding_traces
#print axioms Frankl.opposite_projection_lower_bound_for_ranked_residual_ownership
#print axioms Frankl.connected_escape_opposite_core_demands_exclude_minimal_extensions
#print axioms Frankl.ranked_residual_losses_bounded_by_opposite_activation_product
#print axioms Frankl.opposite_escape_generators_supply_two_excluded_partial_rows
#print axioms Frankl.opposite_exchange_reachability_localizes_all_thresholds
#print axioms Frankl.common_realized_base_iff_forced_core_and_interior_support
#print axioms Frankl.realized_residual_cut_exact_rectangle_complement
#print axioms Frankl.unsupported_exterior_point_forces_comparable_labels_and_off_triple_escape
#print axioms Frankl.split_generated_residuals_ranked_ownership_rectangle_bound
#print axioms Frankl.connected_two_ceiling_generators_uniform_off_triple_escape
#print axioms Frankl.connected_unsupported_points_admit_uniform_escape_cover
#print axioms Frankl.ranked_residual_losses_bounded_by_third_witness_activation_fibers
#print axioms Frankl.third_witness_transversal_excludes_activated_lower_rectangle
#print axioms Frankl.minimum_escape_cover_blocks_all_smaller_residuals
#print axioms Frankl.minimal_activated_right_projection_forces_common_retained_bridge
#print axioms Frankl.separated_opposite_demands_admit_strictly_smaller_realized_activation
#print axioms Frankl.opposite_third_escape_forces_joint_label_retained_bridges
#print axioms Frankl.minimal_prescribed_projection_forces_joint_support_per_opposite_point
#print axioms Frankl.neutral_realized_minimal_activations_jointly_block_opposite_escapes
#print axioms Frankl.colliding_nonjoint_rows_force_incompatible_joint_supports
#print axioms Frankl.colliding_minimal_projections_force_joint_support_without_common_refinement
#print axioms Frankl.common_nonjoint_fiber_embeds_in_minimal_joint_escape_covers
#print axioms Frankl.neutral_minima_union_deducts_third_activation_lower_rectangle
#print axioms Frankl.minimal_joint_residual_avoiding_lift_iff_demand_support
#print axioms Frankl.distinct_minimal_nonjoint_fiber_rows_have_disjoint_joint_color_spectra
#print axioms Frankl.neutral_minima_union_forces_empty_opposite_residual
#print axioms Frankl.neutral_minima_activation_iff_realized_empty_residual_threshold
#print axioms Frankl.disjoint_joint_support_spectra_bound_fiber_volume
#print axioms Frankl.minimal_left_activation_collision_forces_unshared_threshold_coordinate
#print axioms Frankl.neutral_lower_rectangle_inactive_pairs_eq_threshold_complement_product
#print axioms Frankl.minimal_left_activations_separate_variable_demand_spectra
#print axioms Frankl.minimal_projection_collision_splits_nonjoint_escape_or_joint_color_separation
#print axioms Frankl.minimal_retained_support_selector_exact_palette
#print axioms Frankl.nonabundance_forces_exterior_cover_of_minimal_masked_generator
#print axioms Frankl.minimal_nongenerator_activation_splits_into_two_inactive_generated_rows
#print axioms Frankl.masked_collision_iff_canonical_avoiding_row_extension
#print axioms Frankl.minimal_nongenerator_activations_double_charge_incomparable_inactive_pairs
#print axioms Frankl.triple_counterexample_incidence_minimizer
#print axioms Frankl.triple_failure_forces_simultaneous_twin_exclusion
#print axioms Frankl.incidence_minimizer_irreducible_deletion_exact_frequency
#print axioms Frankl.triple_single_collision_forces_unique_exceptional_context
#print axioms Frankl.incidence_minimizer_disjoint_irreducible_exact_frequency
#print axioms Frankl.simultaneous_unique_exceptional_upper_irreducible
#print axioms Frankl.triple_unique_exceptions_force_empty_trace
#print axioms Frankl.incidence_minimizer_two_irreducibles_common_omitted_point
#print axioms Frankl.incidence_minimizer_no_exterior_unique_small_member
#print axioms Frankl.incidence_minimizer_no_exterior_double_deletion_nonwinner
#print axioms Frankl.incidence_minimizer_singleton_trace_common_omission
#print axioms Frankl.incidence_minimizer_simultaneous_twin_frequency_deficit
#print axioms Frankl.incidence_minimizer_no_exterior_pair_trace_split
#print axioms Frankl.incidence_minimizer_directed_twin_nested_collision
#print axioms Frankl.incidence_minimizer_exceptional_context_forces_full_trace
#print axioms Frankl.incidence_minimizer_exceptional_forces_exterior_nested_twins
#print axioms Frankl.incidence_minimizer_local_full_collision_iff_second_exceptional
#print axioms Frankl.triple_failure_minimal_exceptional_simultaneous_crossing
#print axioms Frankl.triple_failure_minimal_exceptional_simultaneous_escape
#print axioms Frankl.incidence_minimizer_global_exceptional_predecessor_trace_gap
#print axioms Frankl.incidence_minimizer_predecessor_forces_escaping_crossing
#print axioms Frankl.incidence_minimizer_principal_ideal_nested_collision
#print axioms Frankl.incidence_minimizer_minimal_missing_successor_free_boundary
#print axioms Frankl.incidence_minimizer_missing_boundary_collision_trace_rigidity
#print axioms Frankl.two_omission_saturated_successor_missing_erasure
#print axioms Frankl.incidence_minimizer_crossing_lexicographic_saturation
#print axioms Frankl.incidence_minimizer_smaller_successor_horn_escape
#print axioms Frankl.incidence_minimizer_missing_boundary_excludes_pair_trace
#print axioms Frankl.incidence_minimizer_triple_exact_and_irreducible_trace_bound
#print axioms Frankl.incidence_minimizer_free_boundary_trace_at_most_one
#print axioms Frankl.two_omission_internal_escape_private_block
#print axioms Frankl.incidence_minimizer_free_boundary_all_nonempty_subrows_preserve_exterior
#print axioms Frankl.incidence_minimizer_private_point_local_collision_or_escape
#print axioms Frankl.incidence_minimizer_minimal_internal_escape_forces_external_lower_partner
