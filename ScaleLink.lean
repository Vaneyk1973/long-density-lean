import ScaleGrid
open Frankl.Literature.LongAudit
namespace LongReplay.Scale.Params

theorem leaf {p : Params} {q N Z : ℕ} {zs : List ℕ} {pts : Points} {rows : Rows}
    {v o s n b : ℤ} {h : ℝ} (hv : Verified rows (N+1) v o s n b)
    (hp : PrefixOK rows (N+1) v) (ok : p.Ok) (hg : PointsOK q N Z zs pts)
    (hlen : rows.length = p.H) (hmat : p.Matrix pts rows)
    (hs : s = (p.t * Z : ℕ)) (ho : o = (p.m * zs.getD N 0 : ℕ)) :
    Leaf p.a p.c h ((n : ℝ)/(b : ℝ)) p.H q N (joinGrid zs Z) rows := by
  intro d T S x m hT hH0 hH ha hc0 hc1 hh0 hh hx hm hz h0 hN grid knots cuts idx box
  have ht := ok.tpos
  have hZ := hg.positive
  have hscale : (s : ℝ) = (p.t : ℝ) * Z := by rw [hs]; push_cast; rfl
  have hoff : (s : ℝ) * (p.M * h) = (o : ℝ) := by
    rw [hscale, ← hN, ho]
    unfold M joinGrid
    push_cast
    rw [mul_mul_mul_comm, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
  have he := ok.entry_eq hg hmat hlen hH
  rw [← hscale] at he
  obtain ⟨hw,hn⟩ := normalized ok.validX ok.totalX
  have hM : 0 ≤ p.M := by unfold M; positivity
  exact scaleProof p.a p.c h p.M p.H q N (joinGrid zs Z) rows v o s n b hv hp hlen
    support (wt p.x) (fun _ hl => Finset.mem_Icc.mp hl) hw hn hM ok.floorBound ok.tail hoff he
    d T S x m hT hH0 hH ha hc0 hc1 hh0 hh hx hm hz h0 hN grid knots cuts idx box
