import ScaleCheck
import JoinGrid

open Frankl.Literature.LongAudit
namespace LongReplay.Scale

abbrev Points := List (ℕ × ℕ)
def atPt (pts : Points) (k : ℕ) := pts.getD k (0,0)
def checkPt (q Z : ℕ) (u : ℕ × ℕ) : Bool :=
  let z := (u.1 : ℚ) / Z
  decide ((joinProfileQ q z - 2*z) * Z = (u.2 : ℚ))

structure PointsOK (q N Z : ℕ) (zs : List ℕ) (pts : Points) : Prop where
  positive : 0 < Z
  len : pts.length = N+1
  proj : pts.map Prod.fst = zs
  checked : pts.all (checkPt q Z) = true

theorem get_map {α β : Type} (f : α → β) (xs : List α) (k : ℕ) (hk : k < xs.length)
    (d : α) (e : β) : (xs.map f).getD k e = f (xs.getD k d) := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]

theorem PointsOK.spec {q N Z : ℕ} {zs : List ℕ} {pts : Points}
    (h : PointsOK q N Z zs pts) (k : ℕ) (hk : k ≤ N) :
    joinGrid zs Z k * Z = (atPt pts k).1 ∧
    (psi q (joinGrid zs Z k) - 2 * joinGrid zs Z k) * Z = (atPt pts k).2 := by
  have hk' : k < pts.length := by rw [h.len]; omega
  have he : zs.getD k 0 = (atPt pts k).1 := by
    rw [← h.proj, get_map _ _ _ hk' (0,0)]
    rfl
  have hm : atPt pts k ∈ pts := by
    simp only [atPt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk',Option.getD_some]
    exact List.getElem_mem hk'
  have hc := List.all_eq_true.mp h.checked _ hm
  simp only [checkPt,decide_eq_true_eq] at hc
  have hr := congrArg (fun x : ℚ => (x : ℝ)) hc
  simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,joinProfile_cast] at hr
  unfold joinGrid
  rw [he]
  exact ⟨div_mul_cancel₀ _ (by exact_mod_cast h.positive.ne'), hr⟩

namespace Params

def next (p : Params) (i : ℕ) : ℤ :=
  if i+1 < p.H then ca p.y (i+1) else p.m
def row (p : Params) (pts : Points) (i : ℕ) : List ℤ :=
  let b := ca p.y i - p.next i
  let e := ce p.y i
  pts.map fun u => b * u.1 - e * u.2

def Matrix (p : Params) (pts : Points) (rows : Rows) : Prop :=
  rows.map (fun r => r.2.2) = (List.range p.H).map (p.row pts)

variable {p : Params} {pts : Points} {rows : Rows}

theorem Matrix.val_eq (h : p.Matrix pts rows) (hlen : rows.length = p.H)
    (i k : ℕ) (hi : i < p.H) (hk : k < pts.length) :
    val rows i k = (ca p.y i - p.next i) * (atPt pts k).1 - ce p.y i * (atPt pts k).2 := by
  have hrow := congrArg (fun l : List (List ℤ) => l.getD i []) h
  change (rows.map (fun r => r.2.2)).getD i [] = ((List.range p.H).map (p.row pts)).getD i [] at hrow
  rw [get_map _ _ _ (by omega) (0,0,[]),List.getD_eq_getElem?_getD (l := (List.range p.H).map _),
    List.getElem?_map,List.getElem?_range hi] at hrow
  change (rows.getD i (0,0,[])).2.2 = p.row pts i at hrow
  unfold val
  rw [hrow]
  unfold row
  rw [get_map _ _ _ hk (0,0)]
  rfl

theorem Ok.entry_eq (o : p.Ok) {q N Z : ℕ} {zs : List ℕ} (h : PointsOK q N Z zs pts)
    (hmat : p.Matrix pts rows) (hlen : rows.length = p.H) (hH : p.H < 512)
    (i : ℕ) (hi : i < p.H) (k : ℕ) (hk : k ≤ N) :
    ((p.t : ℝ) * Z) * entry p.a p.c p.M p.H q (joinGrid zs Z) support (wt p.x) i k =
      (val rows i k : ℝ) := by
  obtain ⟨ha,he⟩ := o.head i hi hH
  obtain ⟨hz,hd⟩ := h.spec k hk
  have hn : (if i+1 < p.H then p.ma (i+1+1) else p.M) * p.t = (p.next i : ℝ) := by
    unfold Params.next
    split
    next hi' => exact (o.head _ hi' hH).1
    next =>
      unfold M
      rw [div_mul_cancel₀ _ (show (p.t:ℝ) ≠ 0 by exact_mod_cast o.tpos.ne')]
      simp
  rw [hmat.val_eq hlen i k hi (by rw [h.len]; omega)]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [← ha, ← he, ← hn, ← hz, ← hd]
  unfold entry ma me
  ring
