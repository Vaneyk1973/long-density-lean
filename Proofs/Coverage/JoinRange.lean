import JoinGrid
import DPTree
import ScaleProof

open Finset LongReplay

namespace Frankl.Literature.LongAudit

def JoinLeafAt (a c h cap : ℝ) (H q N : ℕ) (g : ℕ → ℝ)
    (_id : ℕ) (lo hi : ℕ → ℕ) : Prop :=
  ∃ rows : Rows, Leaf a c h cap H q N g rows ∧
    ∀ i < H, low rows i = lo i ∧ high rows i = hi i

theorem joinLeafAt_of_check {a c h cap : ℝ} {H q N : ℕ} {g : ℕ → ℝ}
    {id : ℕ} {lo hi : ℕ → ℕ} {rows : Rows} (hLeaf : Leaf a c h cap H q N g rows)
    (hBounds : ∀ i : Fin H, low rows i = lo i ∧ high rows i = hi i) :
    JoinLeafAt a c h cap H q N g id lo hi :=
  ⟨rows, hLeaf, fun i h => hBounds ⟨i, h⟩⟩

theorem joinCap_of_tree {a c h cap : ℝ} {H q N : ℕ} {g : ℕ → ℝ} {tree : Tree}
    (hH0 : 0 < H) (hH : H < 512) (ha : 0 ≤ a) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hh0 : 0 < h) (hh : h ≤ 1 / 3) (grid : JoinGridOK q N g h)
    (hTree : Tree.All H N (JoinLeafAt a c h cap H q N g) (fun _ => 0) (fun _ => N) tree) :
    Cap a h c cap := by
  obtain ⟨hg0, hgN, hStrict, hKnots⟩ := grid
  intro d T S x m hT hx hMass hm hCut
  let z (i : ℕ) : ℝ := (m i : ℝ) / (2 : ℝ) ^ d
  have hHT : H ≤ T := hH.le.trans hT
  have hz (i : ℕ) (hi : i < T) : z i = ∑ r ∈ range (i + 1), x r := (hm i hi).2
  have hOrder (i j : ℕ) (hij : i ≤ j) (hj : j < H) : z i ≤ z j := by
    have hjT := hj.trans_le hHT
    rw [hz i (lt_of_le_of_lt hij hjT), hz j hjT]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hij))
      (fun r hr _ => hx r ((mem_range.mp hr).trans_le (Nat.succ_le_of_lt hjT)))
  have hBox (i : ℕ) (hi : i < H) : g 0 ≤ z i ∧ z i ≤ g N := by
    rw [hg0, hgN]
    have hiT := hi.trans_le hHT
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
    rw [hz i hiT]
    exact (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_of_lt hiT))
      (fun r hr _ => hx r (mem_range.mp hr))).trans hMass
  obtain ⟨id, lo, hi, ⟨rows, hLeaf, hBounds⟩, hInside⟩ :=
    Tree.cover hTree g z hStrict hOrder hBox
  refine hLeaf d T S x m hT hH0 hH ha hc0 hc1 hh0 hh hx hMass hz hg0 hgN hStrict hKnots hCut ?_ ?_
  · intro i h
    rw [(hBounds i h).1, (hBounds i h).2]
    exact ⟨(hInside i h).1, (hInside i h).2.1⟩
  · intro i h
    rw [(hBounds i h).1, (hBounds i h).2]
    exact (hInside i h).2.2

end Frankl.Literature.LongAudit
