import SwarmLive
open Finset
namespace Frankl
variable {α : Type} [DecidableEq α]
namespace D03
theorem trace_fiber_union_cauchy_surrogate (F : Finset (Finset α)) (T I J : Finset α) (hc : UC F) : (F.filter (fun C : Finset α => (C ∩ T) = (I ∪ J))).card * (∑ C ∈ (F.filter (fun C : Finset α => (C ∩ T) = (I ∪ J))), (((((F.filter (fun A : Finset α => (A ∩ T) = I)).product (F.filter (fun B : Finset α => (B ∩ T) = J))).filter (fun p : Finset α × Finset α => (p.1 ∪ p.2) = C)).card) ^ 2)) ≥ ((F.filter (fun A : Finset α => (A ∩ T) = I)).card * (F.filter (fun B : Finset α => (B ∩ T) = J)).card) ^ 2 := by
    classical
    let X : Finset (Finset α) := F.filter (fun A => A ∩ T = I)
    let Y : Finset (Finset α) := F.filter (fun A => A ∩ T = J)
    let Z : Finset (Finset α) := F.filter (fun C => C ∩ T = I ∪ J)
    let P : Finset (Finset α × Finset α) := X.product Y
    let m : Finset α → ℕ := fun C => (P.filter (fun p => p.1 ∪ p.2 = C)).card
    have hmap : ∀ p ∈ P, p.1 ∪ p.2 ∈ Z := by
      intro p hp
      have hpXY : p ∈ X.product Y := by
        simpa [P] using hp
      rcases Finset.mem_product.mp hpXY with ⟨hpX, hpY⟩
      have hpX' : p.1 ∈ F.filter (fun A => A ∩ T = I) := by
        simpa [X] using hpX
      have hpY' : p.2 ∈ F.filter (fun A => A ∩ T = J) := by
        simpa [Y] using hpY
      have h1F : p.1 ∈ F := (Finset.mem_filter.mp hpX').1
      have h1tr : p.1 ∩ T = I := (Finset.mem_filter.mp hpX').2
      have h2F : p.2 ∈ F := (Finset.mem_filter.mp hpY').1
      have h2tr : p.2 ∩ T = J := (Finset.mem_filter.mp hpY').2
      have hun : p.1 ∪ p.2 ∈ F := hc p.1 h1F p.2 h2F
      have hdist : (p.1 ∪ p.2) ∩ T = (p.1 ∩ T) ∪ (p.2 ∩ T) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · intro h
          rcases h with ⟨h12, hxT⟩
          rcases h12 with hx1 | hx2
          · exact Or.inl ⟨hx1, hxT⟩
          · exact Or.inr ⟨hx2, hxT⟩
        · intro h
          rcases h with h1 | h2
          · exact ⟨Or.inl h1.1, h1.2⟩
          · exact ⟨Or.inr h2.1, h2.2⟩
      have htr : (p.1 ∪ p.2) ∩ T = I ∪ J := by
        rw [hdist, h1tr, h2tr]
      have hmem : p.1 ∪ p.2 ∈ F.filter (fun C => C ∩ T = I ∪ J) :=
        Finset.mem_filter.mpr ⟨hun, htr⟩
      simpa [Z] using hmem
    have hmapSet : Set.MapsTo (fun p : Finset α × Finset α => p.1 ∪ p.2) (↑P) (↑Z) := by
      intro p hp
      exact hmap p hp
    have hsum0 := Finset.card_eq_sum_card_fiberwise
      (f := fun p : Finset α × Finset α => p.1 ∪ p.2) (s := P) (t := Z) hmapSet
    have hsum : ∑ C ∈ Z, m C = P.card := by
      simpa [m] using hsum0.symm
    have hcardP : P.card = X.card * Y.card := by
      simpa [P] using Finset.card_product X Y
    have hpoint : ∀ a b : ℕ, 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
      intro a b
      by_cases hab : a ≤ b
      · obtain ⟨d, hd⟩ : ∃ d : ℕ, b = a + d := ⟨b - a, by omega⟩
        rw [hd]
        have hEq : a ^ 2 + (a + d) ^ 2 = 2 * (a * (a + d)) + d ^ 2 := by
          simp only [sq, Nat.add_mul, Nat.mul_add, Nat.mul_comm d a]
          omega
        rw [hEq]
        omega
      · have hba : b ≤ a := by omega
        obtain ⟨d, hd⟩ : ∃ d : ℕ, a = b + d := ⟨a - b, by omega⟩
        rw [hd]
        have hEq : (b + d) ^ 2 + b ^ 2 = 2 * ((b + d) * b) + d ^ 2 := by
          simp only [sq, Nat.add_mul, Nat.mul_add, Nat.mul_comm d b]
          omega
        rw [hEq]
        omega
    have hcross_general : ∀ (s : Finset (Finset α)) (f : Finset α → ℕ) (c : ℕ),
        2 * c * (∑ y ∈ s, f y) ≤ s.card * c ^ 2 + ∑ y ∈ s, (f y) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro f c
          simp
      | insert a s ha ih =>
          intro f c
          let x : ℕ := f a
          let S : ℕ := ∑ y ∈ s, f y
          let Q : ℕ := ∑ y ∈ s, (f y) ^ 2
          have hsum_ins : ∑ y ∈ insert a s, f y = x + S := by
            have h0 := Finset.sum_insert (s := s) (f := f) (a := a) ha
            simpa [x, S] using h0
          have hsumsq_ins : ∑ y ∈ insert a s, (f y) ^ 2 = x ^ 2 + Q := by
            have h0 := Finset.sum_insert (s := s) (f := fun y => (f y) ^ 2) (a := a) ha
            simpa [x, Q] using h0
          have hcard_ins : (insert a s).card = s.card + 1 := by
            simp [ha]
          rw [hsum_ins, hsumsq_ins, hcard_ins]
          have hih : 2 * c * S ≤ s.card * c ^ 2 + Q := by
            have h0 := ih f c
            simpa [S, Q] using h0
          have hpt : 2 * c * x ≤ c ^ 2 + x ^ 2 := by
            have h0 := hpoint c x
            simpa [Nat.mul_assoc] using h0
          have hlhs : 2 * c * (x + S) = 2 * c * x + 2 * c * S := by
            rw [Nat.mul_add]
          have hrhs : (s.card + 1) * c ^ 2 + (x ^ 2 + Q) =
              s.card * c ^ 2 + c ^ 2 + x ^ 2 + Q := by
            simp only [Nat.add_mul, Nat.one_mul]
            omega
          rw [hlhs, hrhs]
          omega
    have hcauchy_general : ∀ (s : Finset (Finset α)) (f : Finset α → ℕ),
        (∑ y ∈ s, f y) ^ 2 ≤ s.card * ∑ y ∈ s, (f y) ^ 2 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro f
          simp
      | insert a s ha ih =>
          intro f
          let x : ℕ := f a
          let S : ℕ := ∑ y ∈ s, f y
          let Q : ℕ := ∑ y ∈ s, (f y) ^ 2
          have hsum_ins : ∑ y ∈ insert a s, f y = x + S := by
            have h0 := Finset.sum_insert (s := s) (f := f) (a := a) ha
            simpa [x, S] using h0
          have hsumsq_ins : ∑ y ∈ insert a s, (f y) ^ 2 = x ^ 2 + Q := by
            have h0 := Finset.sum_insert (s := s) (f := fun y => (f y) ^ 2) (a := a) ha
            simpa [x, Q] using h0
          have hcard_ins : (insert a s).card = s.card + 1 := by
            simp [ha]
          rw [hsum_ins, hsumsq_ins, hcard_ins]
          have hS2 : S ^ 2 ≤ s.card * Q := by
            have h0 := ih f
            simpa [S, Q] using h0
          have hcross : 2 * x * S ≤ s.card * x ^ 2 + Q := by
            have h0 := hcross_general s f x
            simpa [S, Q] using h0
          have hsqadd : (x + S) ^ 2 = x ^ 2 + 2 * x * S + S ^ 2 := by
            simp only [sq, Nat.add_mul, Nat.mul_add, Nat.mul_comm S x]
            rw [Nat.mul_assoc (2) x S, two_mul (x * S)]
            omega
          have hbound1 : (x + S) ^ 2 ≤ x ^ 2 + (s.card * x ^ 2 + Q) + s.card * Q := by
            rw [hsqadd]
            omega
          have hrhs : (s.card + 1) * (x ^ 2 + Q) =
              x ^ 2 + (s.card * x ^ 2 + Q) + s.card * Q := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
            omega
          rw [hrhs]
          exact hbound1
    have hcauchy0 := hcauchy_general Z m
    have hcauchy : P.card ^ 2 ≤ Z.card * (∑ C ∈ Z, (m C) ^ 2) := by
      simpa [hsum] using hcauchy0
    have hfinal : Z.card * (∑ C ∈ Z, (m C) ^ 2) ≥ (X.card * Y.card) ^ 2 := by
      rw [← hcardP]
      exact hcauchy
    simpa [X, Y, Z, P, m] using hfinal
end D03
end Frankl


#print axioms Frankl.D03.trace_fiber_union_cauchy_surrogate
#check Frankl.D03.trace_fiber_union_cauchy_surrogate
