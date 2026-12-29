import DPEdges

namespace LongReplay.Six

/-- All tails of limited length, remaining total n, and minimum part b. -/
def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | fuel+1, n, b => [] :: (List.range' b (n+1-b)).flatMap fun j =>
      (parts fuel (n-j) j).map (j :: ·)

theorem mem_parts (xs : List ℕ) (fuel n b : ℕ) (hb : 1 ≤ b) (hf : n ≤ fuel) :
    xs ∈ parts fuel n b ↔ (b :: xs).Pairwise (· ≤ ·) ∧ xs.sum ≤ n := by
  induction fuel generalizing n b xs with
  | zero =>
    cases xs with
    | nil => simp [parts]
    | cons j xs =>
      simp only [parts, List.mem_singleton, List.cons_ne_nil, List.pairwise_cons, List.sum_cons]
      rw [false_iff]
      rintro ⟨⟨hl, _⟩, hs⟩
      have := hl j (by simp)
      omega
  | succ fuel ih =>
    cases xs with
    | nil => simp [parts]
    | cons j xs =>
      rw [parts, List.mem_cons]
      simp only [List.cons_ne_nil, false_or, List.mem_flatMap, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨j, hj, xs, ht, rfl, rfl⟩
        obtain ⟨a, ha, he⟩ := List.mem_range'.mp hj
        have hbj : b ≤ j := by omega
        obtain ⟨hp, hs⟩ := (ih xs (n-j) j (by omega) (by omega)).mp ht
        refine ⟨List.pairwise_cons.mpr ⟨?_, hp⟩, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hbj
          · exact hbj.trans ((List.pairwise_cons.mp hp).1 _ hy)
        · rw [List.sum_cons]; omega
      · rintro ⟨hp, hs⟩
        rw [List.sum_cons] at hs
        obtain ⟨hj, ht⟩ := List.pairwise_cons.mp hp
        have hbj := hj j (by simp)
        exact ⟨j, List.mem_range'.mpr ⟨j-b, by omega, by omega⟩,
          xs, (ih xs (n-j) j (by omega) (by omega)).mpr ⟨ht, by omega⟩, rfl, rfl⟩

def tails := parts 20 20 1

set_option maxRecDepth 8192 in
theorem count : tails.length = 2714 := by decide +kernel

theorem mem_tails (xs : List ℕ) :
    xs ∈ tails ↔ (1 :: xs).Pairwise (· ≤ ·) ∧ (1 :: xs).sum ≤ 21 := by
  rw [tails, mem_parts _ _ _ _ le_rfl le_rfl, List.sum_cons]
  exact and_congr_right' (by omega)

end LongReplay.Six
