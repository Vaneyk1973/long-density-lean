import ScaleCheck
open Finset
namespace LongReplay.Scale

/-- The extra syntactic checks from the paper's list of original pairs. -/
def Proper (x : Weights) : Prop :=
  (x.map Prod.fst).Nodup ∧ ∀ lp ∈ x, 0 < lp.2

instance (x : Weights) : Decidable (Proper x) := by unfold Proper; infer_instance

theorem raw_absent {x : Weights} {l : ℕ} (h : l ∉ x.map Prod.fst) :
    raw x (fun k => if k = l then 1 else 0) = 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    obtain ⟨j,p⟩ := a
    simp only [List.map_cons,List.mem_cons,not_or] at h
    rw [raw,ih h.2,if_neg (Ne.symm h.1)]
    ring

theorem raw_present {x : Weights} {l p : ℕ} (hl : (l,p) ∈ x)
    (hu : (x.map Prod.fst).Nodup) :
    raw x (fun k => if k = l then 1 else 0) = p := by
  induction x with
  | nil => simp at hl
  | cons a x ih =>
    obtain ⟨j,v⟩ := a
    simp only [List.map_cons,List.nodup_cons] at hu
    rw [raw]
    rcases List.mem_cons.mp hl with e|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [raw_absent hu.1,if_pos rfl]
      ring
    · have hne : j ≠ l := by
        intro he
        subst j
        exact hu.1 (List.mem_map.mpr ⟨(l,p),h,rfl⟩)
      rw [ih h hu.2,if_neg hne]
      ring

def Params.Original (p : Params) : Prop :=
  Proper p.x ∧
  (∀ l v, (l,v) ∈ p.x → 1 ≤ l ∧ l ≤ 512 ∧ 0 < v ∧
    wt p.x l = (v : ℝ) / total p.x) ∧
  (∀ l, l ∉ p.x.map Prod.fst → wt p.x l = 0) ∧
  ∑ l ∈ support, wt p.x l = 1

theorem Params.Ok.original {p : Params} (o : p.Ok) (hx : Proper p.x) : p.Original := by
  refine ⟨hx, ?_, ?_, (normalized o.validX o.totalX).2⟩
  · intro l v hm
    have hl := List.all_eq_true.mp o.validX (l,v) hm
    rw [Bool.and_eq_true] at hl
    have hi : 1 ≤ l ∧ l ≤ 512 := of_decide_eq_true hl.1
    exact ⟨hi.1,hi.2,hx.2 _ hm,by unfold wt; rw [raw_present hm hx.1]⟩
  · intro l hl
    unfold wt
    rw [raw_absent hl,zero_div]
