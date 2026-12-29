import DPSixLists
open Frankl.Literature.LongAudit

namespace LongReplay.Six

def boundary (f : ℕ → ℕ) (z : ℕ) : ℚ := 6 * (z : ℚ) - 2 * f z

def ratio (f : ℕ → ℕ) (k : ℕ) : ℚ :=
  (List.range' 1 (64-k)).foldr (fun z c => min (boundary f z / z) c) 1

def score (f : ℕ → ℕ) (c : ℚ) (l z : ℕ) : List ℕ → ℚ
  | [] => 0
  | j :: js =>
    let tau := min 1 (max 0 (2 - (j : ℚ) / l))
    (1 - c * tau) * (2 * f j / (j : ℚ)) -
      (boundary f (z+j) - boundary f z) / max j l + score f c l (z+j) js

def rounded (f : ℕ → ℕ) (js : List ℕ) (l : ℕ) : ℚ :=
  2 * ((score f (ratio f js.sum) l 0 js / 2).floor : ℚ) + 4/3 * js.length

def fastEdges (j : ℕ) : ℕ := if j ≤ 512 then edgeTable.getD j 0 else F j j

theorem fastEdges_eq : fastEdges = fun j => F j j := by
  funext j
  unfold fastEdges
  split
  · exact (edgeTable_spec _ ‹_›).symm
  · rfl

def check (xs : List ℕ) : Bool :=
  [1,2,3,4,5].any fun l => decide (rounded fastEdges (1::xs) l ≤ 2/3)

theorem score_of_check (xs : List ℕ) (h : check xs = true) :
    ∃ l : ℕ, 1 ≤ l ∧ l ≤ 5 ∧ rounded (fun j => F j j) (1::xs) l ≤ 2/3 := by
  obtain ⟨l, hl, hr⟩ := List.any_eq_true.mp h
  simp only [decide_eq_true_eq, fastEdges_eq] at hr
  simp at hl
  exact ⟨l, by omega, by omega, hr⟩
end LongReplay.Six
