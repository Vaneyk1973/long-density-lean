import ScaleLink
namespace LongReplay.Scale.Params
open Frankl.Literature.LongAudit

def ExactMax (p : Params) : Prop :=
  0 ≤ p.M ∧ (p.a+7)/512 ≤ p.M ∧
  (∀ j, p.H < j → j ≤ 512 → p.ma j ≤ p.M) ∧
  ∃ j, p.H < j ∧ j ≤ 512 ∧ p.ma j = p.M

def Hits (p : Params) (j : ℕ) : Prop :=
  p.H < j ∧ j ≤ 512 ∧
  numA p.x p.L p.A p.C p.D j (edgeTable.getD j 0) * p.t =
    (p.m : ℤ) * denA p.x p.L p.D j

instance (p : Params) (j : ℕ) : Decidable (p.Hits j) := by unfold Hits; infer_instance

theorem Ok.exactMax {p : Params} (o : p.Ok) (j : ℕ) (h : p.Hits j) : p.ExactMax := by
  obtain ⟨hj,h512,he⟩ := h
  have ht := o.tpos
  refine ⟨by unfold M; positivity, o.floorBound, o.tail, j,hj,h512,?_⟩
  have ht' := o.totalX
  have hl := o.lpos
  have hd := o.dpos
  have hj0 : 0 < j := by omega
  have hp : (denA p.x p.L p.D j : ℝ) ≠ 0 := by unfold denA; positivity
  apply (eq_div_iff (show (p.t:ℝ) ≠ 0 by positivity)).mpr
  apply mul_right_cancel₀ hp
  rw [mul_right_comm, show p.ma j * denA p.x p.L p.D j = _ from
      scaledA _ _ p.A p.C _ _ o.validX ht' hj0 hd, edgeTable_spec j h512]
  exact_mod_cast he
