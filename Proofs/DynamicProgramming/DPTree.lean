import Goals
namespace LongReplay

/-- Certificate tree with zero-based row indices and external leaf payloads. -/
inductive Tree where
  | leaf (id : ℕ)
  | node (j s : ℕ) (l r : Tree)

namespace Tree
abbrev Bound := ℕ → ℕ
abbrev Test := ℕ → Bound → Bound → Prop
def leftHi (hi : Bound) (j s i : ℕ) : ℕ := if i ≤ j then min (hi i) s else hi i
def rightLo (lo : Bound) (j s i : ℕ) : ℕ := if j ≤ i then max (lo i) s else lo i

def All (H N : ℕ) (P : Test) (lo hi : Bound) : Tree → Prop
  | .leaf id => P id lo hi
  | .node j s l r => j < H ∧ s ≤ N ∧
      All H N P lo (leftHi hi j s) l ∧ All H N P (rightLo lo j s) hi r

variable {H N : ℕ} {P : Test} {lo hi : Bound}

theorem all_leaf {id : ℕ} (h : P id lo hi) : All H N P lo hi (.leaf id) := h
theorem all_node {j s : ℕ} {l r : Tree} (hj : j < H) (hs : s ≤ N)
    (hl : All H N P lo (leftHi hi j s) l) (hr : All H N P (rightLo lo j s) hi r) :
    All H N P lo hi (.node j s l r) := ⟨hj, hs, hl, hr⟩

abbrev Branch := Option (ℕ × ℕ × ℕ × ℕ)
private structure Entry where
  lo : Bound
  hi : Bound
  branch : Branch

private def Valid (H N start : ℕ) (P : Test) (f : ℕ → Entry) (v : ℕ) : Prop :=
  ((f v).branch = none → ∃ id, P id (f v).lo (f v).hi) ∧
  ∀ j s l r, (f v).branch = some (j,s,l,r) →
    j < H ∧ s ≤ N ∧ start ≤ l ∧ l < v ∧ start ≤ r ∧ r < v ∧
      (f l).lo = (f v).lo ∧ (f l).hi = leftHi (f v).hi j s ∧
      (f r).lo = rightLo (f v).lo j s ∧ (f r).hi = (f v).hi

private theorem Valid.mono {f g : ℕ → Entry} {start start' v : ℕ}
    (h : Valid H N start P f v) (hs : start' ≤ start)
    (hv : start ≤ v) (he : ∀ i, start ≤ i → i ≤ v → g i = f i) :
    Valid H N start' P g v := by
  unfold Valid
  rw [he v hv le_rfl]
  refine ⟨h.1, ?_⟩
  intro j s l r hb
  obtain ⟨hj, hsn, hl, hlv, hr, hrv, hd⟩ := h.2 j s l r hb
  rw [he l hl hlv.le, he r hr hrv.le]
  exact ⟨hj, hsn, hs.trans hl, hlv, hs.trans hr, hrv, hd⟩

private theorem layout {t : Tree} (h : All H N P lo hi t) (start : ℕ) :
    ∃ root ≥ start, ∃ f : ℕ → Entry, (f root).lo = lo ∧ (f root).hi = hi ∧
      ∀ v, start ≤ v → v ≤ root → Valid H N start P f v := by
  induction t generalizing lo hi start with
  | leaf id =>
    exact ⟨start, le_rfl, fun _ => ⟨lo, hi, none⟩, rfl, rfl,
      fun _ _ _ => ⟨fun _ => ⟨id, h⟩, fun _ _ _ _ he => nomatch he⟩⟩
  | node j s l r ihl ihr =>
    rw [All] at h
    obtain ⟨hj, hs, hl, hr⟩ := h
    obtain ⟨a, ha, f, fa, ga, hf⟩ := ihl hl start
    obtain ⟨b, hb, g, fb, gb, hg⟩ := ihr hr (a+1)
    let k (v : ℕ) := if v ≤ a then f v else if v ≤ b then g v
      else (⟨lo, hi, some (j,s,a,b)⟩ : Entry)
    have kl (i : ℕ) (hi : i ≤ a) : k i = f i := by simp [k, hi]
    have kr (i : ℕ) (hi : a < i) (hi' : i ≤ b) : k i = g i := by simp [k, hi.not_ge, hi']
    have kt : k (b+1) = ⟨lo, hi, some (j,s,a,b)⟩ := by
      simp [k, show ¬ b+1 ≤ a by omega]
    refine ⟨b+1, by omega, k, by rw [kt], by rw [kt], ?_⟩
    intro v hv hv'
    by_cases h₁ : v ≤ a
    · exact (hf v hv h₁).mono le_rfl hv (fun i _ h => kl i (h.trans h₁))
    by_cases h₂ : v ≤ b
    · exact (hg v (by omega) h₂).mono (by omega) (by omega)
        (fun i h h' => kr i h (h'.trans h₂))
    have ev : v = b+1 := by omega
    subst v
    unfold Valid
    rw [kt]
    refine ⟨(fun h => nomatch h), ?_⟩
    intro j' s' l' r' h
    cases h
    rw [kl a le_rfl, kr b hb le_rfl]
    exact ⟨hj, hs, ha, by omega, by omega, by omega, fa, ga, fb, gb⟩

/-- Construct the postorder obligations used by the range theorem. -/
theorem flatten {t : Tree} (h : All H N P (fun _ => 0) (fun _ => N) t) :
    ∃ (root : ℕ) (branch : ℕ → Branch) (lower upper : ℕ → Bound),
      (∀ i < H, lower root i = 0 ∧ upper root i = N) ∧
      (∀ v ≤ root, ∀ j s l r, branch v = some (j,s,l,r) →
        j < H ∧ s ≤ N ∧ l < v ∧ r < v ∧
        ∀ i < H, lower l i = lower v i ∧
          upper l i = (if i ≤ j then min (upper v i) s else upper v i) ∧
          lower r i = (if j ≤ i then max (lower v i) s else lower v i) ∧
          upper r i = upper v i) ∧
      (∀ v ≤ root, branch v = none → ∃ id, P id (lower v) (upper v)) := by
  obtain ⟨root, _, f, h0, hN, hf⟩ := layout h 0
  refine ⟨root, fun v => (f v).branch, fun v => (f v).lo, fun v => (f v).hi,
    fun i _ => ⟨congrFun h0 i, congrFun hN i⟩, ?_, fun v hv => (hf v (Nat.zero_le v) hv).1⟩
  intro v hv j s l r he
  obtain ⟨hj, hs, _, hl, _, hr, h1, h2, h3, h4⟩ := (hf v (Nat.zero_le v) hv).2 j s l r he
  exact ⟨hj, hs, hl, hr, fun i _ =>
    ⟨congrFun h1 i, congrFun h2 i, congrFun h3 i, congrFun h4 i⟩⟩

theorem cover {t : Tree} (h : All H N P (fun _ => 0) (fun _ => N) t)
    (g z : ℕ → ℝ) (hGrid : ∀ i j, i < j → j ≤ N → g i < g j)
    (hOrder : ∀ i j, i ≤ j → j < H → z i ≤ z j)
    (hBox : ∀ i < H, g 0 ≤ z i ∧ z i ≤ g N) :
    ∃ id lo hi, P id lo hi ∧ ∀ i < H, lo i ≤ N ∧ hi i ≤ N ∧
      g (lo i) ≤ z i ∧ z i ≤ g (hi i) := by
  obtain ⟨root, branch, lower, upper, hRoot, hTree, hLeaf⟩ := flatten h
  obtain ⟨v, hv, _, hb, hin⟩ :=
    Frankl.Literature.long_ordered_real_chain_reaches_compatible_certificate_leaf
      H N root g z branch lower upper hGrid hOrder hBox hRoot hTree
  obtain ⟨id, hp⟩ := hLeaf v hv hb
  exact ⟨id, lower v, upper v, hp, hin⟩

end Tree
end LongReplay
