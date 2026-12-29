import ScaleLink
namespace LongReplay.Scale
open Frankl.Literature.LongAudit

theorem walk_intro {α : Type} (f : ℕ → α → Bool) (j : ℕ) (xs : List α) (d : α)
    (h : ∀ i < xs.length, f (j+i) (xs.getD i d) = true) : walk f j xs = true := by
  induction xs generalizing j with
  | nil => rfl
  | cons a xs ih =>
    rw [walk, Bool.and_eq_true]
    refine ⟨h 0 (Nat.zero_lt_succ _), ih (j+1) ?_⟩
    intro i hi
    rw [show j+1+i = j+i.succ by omega]
    exact h i.succ (Nat.succ_lt_succ hi)

def short (x : Weights) (K : ℕ) : Bool := x.all fun lp => decide (2*lp.1 ≤ K)

theorem short_spec {x : Weights} {L K j : ℕ} (h : short x K = true) (hj : K ≤ j) :
    tau x L j = 0 ∧ cost x L j = total x * L := by
  induction x with
  | nil => simp [total,tau,cost,acc]
  | cons a x ih =>
    obtain ⟨l,p⟩ := a
    have hh : 2*l ≤ K ∧ short x K = true := by simpa [short] using h
    obtain ⟨ht,hc⟩ := ih hh.2
    unfold tau at *
    unfold cost at *
    unfold total at *
    rw [acc,acc,acc,ht,hc,Nat.sub_eq_zero_of_le (hh.1.trans hj), if_pos (by omega : l ≤ j)]
    simp [Nat.add_mul]

def generic (K : ℕ) (j f : ℕ) : Bool :=
  if j < K then true else decide (200 * (j + 6 * f) ≤ 1200 * j + 21 * (j * j))

theorem generic_spec {K j f : ℕ} (h : generic K j f = true) (hj : K ≤ j) :
    200 * (j + 6 * (f:ℤ) - 6*j) ≤ 21 * ((j * j : ℕ) : ℤ) := by
  simp only [generic, if_neg (not_lt.mpr hj), decide_eq_true_eq] at h
  omega

theorem Params.far {p : Params} {K j f : ℕ} (h : generic K j f = true) (hj : K ≤ j)
    (hx : short p.x K = true) (ha : p.A = 1) (hm : 7 * p.t ≤ 200 * p.m) (hh : p.H < K) :
    p.test j f = true := by
  obtain ⟨ht,hc⟩ := short_spec (L:=p.L) hx hj
  have hh' := hh.trans_le hj
  have h0 := Nat.zero_lt_of_lt hh'
  simp only [test, if_neg h0.ne', if_neg (not_le_of_gt hh'), decide_eq_true_eq]
  have h1 := mul_le_mul_of_nonneg_right (generic_spec h hj)
    (show (0:ℤ) ≤ (total p.x : ℤ) * p.L * p.D * p.t by positivity)
  have h2 := mul_le_mul_of_nonneg_right (show (7:ℤ) * p.t ≤ 200 * p.m by exact_mod_cast hm)
    (show (0:ℤ) ≤ (total p.x : ℤ) * p.L * p.D * j * j * 3 by positivity)
  unfold numA denA
  rw [ha,ht,hc]
  push_cast at *
  linarith only [h1,h2]

set_option maxRecDepth 8192 in
theorem generic149 : walk (generic 149) 0 edgeTable = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem Params.fast {p : Params} (hx : short p.x 149 = true)
    (ha : p.A = 1) (hm : 7 * p.t ≤ 200 * p.m) (hh : p.H < 149)
    (h : walk p.test 0 (edgeTable.take 149) = true) : walk p.test 0 edgeTable = true := by
  apply walk_intro _ _ _ 0
  intro i hi
  by_cases hk : i < 149
  · have hh' := walk_spec _ _ _ h i (by rw [List.length_take]; exact lt_min hk hi) 0
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,if_pos hk] using hh'
  · have hg := walk_spec _ _ _ generic149 i hi 0
    exact Params.far hg (by omega) hx ha hm hh
