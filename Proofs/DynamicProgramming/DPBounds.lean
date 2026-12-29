import JoinRange
open Frankl.Literature.LongAudit

namespace LongReplay
namespace Tree
/-- Check only the bounds, ignoring the integer entries already used by the DP. -/
def matchesRows (lo hi : Bound) (i : ℕ) (rows : Rows) : Bool :=
  match rows with
  | [] => true
  | (a,b,_)::rs => a == lo i && b == hi i && matchesRows lo hi (i+1) rs

theorem matchesRows_spec {lo hi : Bound} {rows : Rows} {i : ℕ}
    (hm : matchesRows lo hi i rows = true) (j : ℕ) (hj : j < rows.length) :
    low rows j = lo (i+j) ∧ high rows j = hi (i+j) := by
  induction rows generalizing j i with
  | nil => simp at hj
  | cons r rs ih =>
    obtain ⟨a,b,c⟩ := r
    simp only [matchesRows, Bool.and_eq_true, beq_iff_eq] at hm
    cases j with
    | zero => exact hm.1
    | succ j =>
      rw [show i + (j+1) = i+1+j by omega]
      exact ih hm.2 j (Nat.lt_of_succ_lt_succ hj)

variable {a c h cap : ℝ} {H q N : ℕ} {g : ℕ → ℝ} {lo hi : Bound}

def Region (a c h cap : ℝ) (H q N : ℕ) (g : ℕ → ℝ) (lo hi : Bound) : Prop :=
  ∃ t, All H N (JoinLeafAt a c h cap H q N g) lo hi t

theorem atLeaf (id : ℕ) {m : Rows} (hLeaf : Leaf a c h cap H q N g m)
    (hlen : m.length = H) (hmatch : matchesRows lo hi 0 m = true) :
    Region a c h cap H q N g lo hi := by
  refine ⟨.leaf id, all_leaf ⟨m, hLeaf, ?_⟩⟩
  intro i hi
  simpa only [Nat.zero_add] using matchesRows_spec hmatch i (hlen.symm ▸ hi)

theorem atNode (j s : ℕ) (hj : j < H) (hs : s ≤ N)
    (hl : Region a c h cap H q N g lo (leftHi hi j s))
    (hr : Region a c h cap H q N g (rightLo lo j s) hi) :
    Region a c h cap H q N g lo hi := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.node j s l r, all_node hj hs hl hr⟩

end Tree
end LongReplay
