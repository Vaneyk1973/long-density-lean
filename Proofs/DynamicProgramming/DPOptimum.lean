import DPAttain
import ScaleLink

open Finset Frankl.Literature Frankl.Literature.LongAudit

namespace LongReplay

/-- Attained optimum of the ordered knot problem, including the offset.
This result concerns the grid objective, not attainability by a set family. -/
theorem real_optimum (m : Rows) (H N : ℕ) (v o s a b : ℤ)
    (hv : Verified m (N+1) v o s a b) (hlen : m.length = H)
    (offset : ℝ) (r : ℕ → ℕ → ℝ) (ho : (s : ℝ) * offset = o)
    (he : ∀ i < H, ∀ j ≤ N, (s : ℝ) * r i j = val m i j) :
    IsGreatest {x : ℝ | ∃ k, Allowed m H N k ∧
      x = offset + ∑ i ∈ range H, r i (k i)} (((o : ℝ) + v) / s) := by
  have hs : (0 : ℝ) < s := by exact_mod_cast hv.2.1
  have heq := dp_exact _ _ _ _ _ _ _ hv
  rw [hlen, Nat.add_sub_cancel] at heq
  constructor
  · obtain ⟨k,hk,h⟩ := prefix_attained _ _ _ _ heq
    refine ⟨k,hk,?_⟩
    rw [div_eq_iff hs.ne', mul_comm _ (s : ℝ), mul_add, ho, mul_sum, ← h, Int.cast_sum]
    exact congrArg ((o : ℝ) + ·) (sum_congr rfl fun i hi =>
      (he i (mem_range.mp hi) (k i) (hk.1 i (mem_range.mp hi)).2.2).symm)
  · rintro x ⟨k,hk,rfl⟩
    have hc : (v : ℝ) ≤ s * (((o : ℝ) + v) / s - offset) := by
      rw [mul_sub, ho, mul_div_cancel₀ _ hs.ne', add_sub_cancel_left]
    exact (long_scaled_integer_prefix_certificate_bounds_real_leaf H N (low m) (high m)
      r (val m) s offset (((o : ℝ)+v)/s) v hs
      (fun i hi j hj _ _ => (he i hi j hj).le) hc heq.le).1 k hk

open Scale
theorem analytic_optimum {p : Params} {q N Z : ℕ} {zs : List ℕ} {pts : Points} {m : Rows}
    {v o s a b : ℤ} (hv : Verified m (N+1) v o s a b)
    (ok : p.Ok) (hg : PointsOK q N Z zs pts) (hlen : m.length = p.H)
    (hH : p.H < 512) (hmat : p.Matrix pts m)
    (hs : s = (p.t * Z : ℕ)) (ho : o = (p.m * zs.getD N 0 : ℕ)) :
    IsGreatest {x : ℝ | ∃ k, Allowed m p.H N k ∧
      x = p.M * joinGrid zs Z N +
        ∑ i ∈ range p.H, entry p.a p.c p.M p.H q (joinGrid zs Z) support (wt p.x) i (k i)}
      (((o : ℝ) + v) / s) := by
  have ht := ok.tpos
  have hZ := hg.positive
  have hscale : (s : ℝ) = (p.t : ℝ) * Z := by rw [hs]; push_cast; rfl
  refine real_optimum m p.H N v o s a b hv hlen (p.M * joinGrid zs Z N)
    (entry p.a p.c p.M p.H q (joinGrid zs Z) support (wt p.x)) ?_ ?_
  · rw [hscale, ho]
    unfold Params.M joinGrid
    push_cast
    rw [mul_mul_mul_comm, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
  · rw [hscale]
    exact ok.entry_eq hg hmat hlen hH

#print axioms analytic_optimum
end LongReplay
