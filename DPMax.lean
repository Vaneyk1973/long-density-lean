import DPOptimum

open Finset Frankl.Literature.LongAudit
namespace LongReplay
open Scale
namespace GridMax
def values (p : Params) (q N Z : ℕ) (zs : List ℕ) (m : Rows) : Set ℝ :=
  {x | ∃ k, Allowed m p.H N k ∧
    x = p.M * joinGrid zs Z N +
      ∑ i ∈ range p.H, entry p.a p.c p.M p.H q (joinGrid zs Z) support (wt p.x) i (k i)}

def Result (S : Set ℝ) (n d : ℤ) : Prop := 0 < d ∧ IsGreatest S ((n : ℝ) / d)

theorem atLeaf {p : Params} {q N Z : ℕ} {zs : List ℕ} {pts : Points} {m : Rows}
    {v o s a b : ℤ} (hv : Verified m (N+1) v o s a b)
    (ok : p.Ok) (hg : PointsOK q N Z zs pts) (hlen : m.length = p.H)
    (hH : p.H < 512) (hmat : p.Matrix pts m)
    (hs : s = (p.t * Z : ℕ)) (ho : o = (p.m * zs.getD N 0 : ℕ)) :
    Result (values p q N Z zs m) (o+v) s := by
  refine ⟨hv.2.1, ?_⟩
  rw [Int.cast_add]
  exact analytic_optimum hv ok hg hlen hH hmat hs ho

variable {S T : Set ℝ} {a b c d : ℤ}

private theorem cmp (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (a : ℝ) / b ≤ (c : ℝ) / d := by
  rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hd)]
  exact_mod_cast h

theorem left (hs : Result S a b) (ht : Result T c d) (h : c*b ≤ a*d) :
    Result (S ∪ T) a b := by
  refine ⟨hs.1, Or.inl hs.2.1, ?_⟩
  rintro x (hx | hx)
  · exact hs.2.2 hx
  · exact (ht.2.2 hx).trans (cmp ht.1 hs.1 h)

theorem right (hs : Result S a b) (ht : Result T c d) (h : a*d ≤ c*b) :
    Result (S ∪ T) c d := by
  rw [Set.union_comm]
  exact left ht hs h

theorem reduce (hs : Result S a b) (hd : 0 < d) (h : a*d = c*b) :
    Result S c d := by
  refine ⟨hd, ?_⟩
  rw [← le_antisymm (cmp hs.1 hd h.le) (cmp hd hs.1 h.ge)]
  exact hs.2

end GridMax
end LongReplay
