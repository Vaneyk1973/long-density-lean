import ScaleCoeff
import DPEdges
open Frankl.Literature.LongAudit
namespace LongReplay.Scale

def walk {α : Type} (f : ℕ → α → Bool) (j : ℕ) (xs : List α) : Bool :=
  match xs with
  | [] => true
  | a::as => f j a && walk f (j+1) as

theorem walk_spec {α : Type} (f : ℕ → α → Bool) (j : ℕ) (xs : List α)
    (h : walk f j xs = true) (i : ℕ) (hi : i < xs.length) (d : α) :
    f (j+i) (xs.getD i d) = true := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a xs ih =>
    rw [walk, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [show j+i.succ = j+1+i by omega]
      exact ih (j+1) h.2 i (Nat.lt_of_succ_lt_succ hi)

abbrev Coeffs := List (ℤ × ℤ)
def ca (y : Coeffs) (i : ℕ) := (y.getD i (0,0)).1
def ce (y : Coeffs) (i : ℕ) := (y.getD i (0,0)).2

structure Params where
  x : Weights
  L : ℕ
  A : ℕ
  C : ℕ
  D : ℕ
  H : ℕ
  t : ℕ
  m : ℕ
  y : Coeffs

namespace Params
def test (p : Params) (j f : ℕ) : Bool :=
  if j = 0 then true else
  if j ≤ p.H then
    (numA p.x p.L p.A p.C p.D j f * p.t == ca p.y (j-1) * denA p.x p.L p.D j) &&
    ((cum p.x j : ℤ) * p.t == ce p.y (j-1) * denE p.x j)
  else
    decide (numA p.x p.L p.A p.C p.D j f * p.t ≤ (p.m : ℤ) * denA p.x p.L p.D j)

structure Ok (p : Params) : Prop where
  validX : valid p.L p.x = true
  totalX : 0 < total p.x
  lpos : 0 < p.L
  dpos : 0 < p.D
  tpos : 0 < p.t
  floor : (p.A + 21) * p.t ≤ 1536 * p.m
  tests : walk p.test 0 edgeTable = true

noncomputable section
def a (p : Params) : ℝ := p.A / 3
def c (p : Params) : ℝ := (p.C : ℝ) / p.D
def M (p : Params) : ℝ := (p.m : ℝ) / p.t
def ma (p : Params) := mix support (wt p.x) (cutA p.a p.c)
def me (p : Params) := mix support (wt p.x) cutE

variable {p : Params}
theorem Ok.floorBound (o : p.Ok) : (p.a+7)/512 ≤ p.M := by
  have ht : (0:ℝ) < p.t := by exact_mod_cast o.tpos
  have h : ((p.A : ℝ) + 21) * p.t ≤ 1536 * (p.m : ℝ) := by exact_mod_cast o.floor
  apply (le_div_iff₀ ht).mpr
  unfold a
  linarith

set_option maxRecDepth 8192 in
theorem Ok.tested (o : p.Ok) (j : ℕ) (hj : j ≤ 512) : p.test j (F j j) = true := by
  have hl : edgeTable.length = 513 := by rfl
  rw [edgeTable_spec j hj]
  simpa only [Nat.zero_add] using walk_spec _ _ _ o.tests j (by omega) 0

theorem Ok.head (o : p.Ok) (i : ℕ) (hi : i < p.H) (hH : p.H < 512) :
    p.ma (i+1) * p.t = (ca p.y i : ℝ) ∧ p.me (i+1) * p.t = (ce p.y i : ℝ) := by
  have h := o.tested (i+1) (by omega)
  simp only [test, Nat.succ_ne_zero, ite_false, if_pos (show i+1 ≤ p.H from hi),
    Nat.add_sub_cancel, Bool.and_eq_true, beq_iff_eq] at h
  have ht := o.totalX
  have hl := o.lpos
  have hd := o.dpos
  constructor
  · have hp : (denA p.x p.L p.D (i+1) : ℝ) ≠ 0 := by unfold denA; positivity
    apply mul_right_cancel₀ hp
    rw [mul_right_comm, show p.ma (i+1) * denA p.x p.L p.D (i+1) = _ from
      scaledA _ _ p.A p.C _ _ o.validX ht (Nat.succ_pos i) hd]
    exact_mod_cast h.1
  · have hp : (denE p.x (i+1) : ℝ) ≠ 0 := by unfold denE; positivity
    apply mul_right_cancel₀ hp
    rw [mul_right_comm, show p.me (i+1) * denE p.x (i+1) = _ from
      scaledE _ _ _ o.validX ht (Nat.succ_pos i)]
    exact_mod_cast h.2

theorem Ok.tail (o : p.Ok) (j : ℕ) (hj : p.H < j) (hj' : j ≤ 512) :
    p.ma j ≤ p.M := by
  have hj0 : 0 < j := by omega
  have h := o.tested j hj'
  simp only [test, if_neg hj0.ne', if_neg (not_le_of_gt hj), decide_eq_true_eq] at h
  have ht := o.totalX
  have hl := o.lpos
  have hd := o.dpos
  have hp : (0:ℝ) < denA p.x p.L p.D j := by unfold denA; positivity
  apply (le_div_iff₀ (show (0:ℝ) < p.t by exact_mod_cast o.tpos)).mpr
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [mul_right_comm, show p.ma j * denA p.x p.L p.D j = _ from
      scaledA _ _ p.A p.C _ _ o.validX ht hj0 hd]
  exact_mod_cast h
