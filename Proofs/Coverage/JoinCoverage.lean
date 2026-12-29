import Goals

namespace Frankl.Literature.LongAudit

/-- The six table assertions in the order used by `AuditCoverage`. -/
def SixCovered : Prop :=
  Covered (4 / 3) (1 / 3) 0 (67 / 2000) ∧
  Covered (1 / 3) (1 / 3) 0 (1 / 100) ∧
  Covered (7 / 3) (1 / 3) 0 (139 / 1000) ∧
  Covered (1 / 3) (1 / 3) (7 / 24) (7 / 1000) ∧
  Covered (7 / 3) (3 / 10) 0 (63 / 500) ∧
  Covered (4 / 3) (7 / 24) (3 / 10) (11 / 400)

/-- The recursively folded boundary profile from Section 8. -/
noncomputable def joinProfile (depth : ℕ) : ℝ → ℝ :=
  Nat.rec (fun z : ℝ => min (2 * min z (1 - z)) (1 - min z (1 - z)))
    (fun _ prev z => min z (1 - z) + prev (2 * min z (1 - z)) / 2) depth

/-- A range's boundary ratio, checked at the endpoints of its affine pieces. -/
def JoinRatioTests (q : ℕ) (b c : ℝ) : Prop :=
  (∀ j < (2 : ℕ) ^ q, ∀ t : ℝ,
    (t = 0 ∨ t = 1 / 3 ∨ t = 1 / 2 ∨ t = 2 / 3 ∨ t = 1) →
    0 < ((j : ℝ) + t) / (2 : ℝ) ^ q → ((j : ℝ) + t) / (2 : ℝ) ^ q < 1 - b →
    c * (((j : ℝ) + t) / (2 : ℝ) ^ q) ≤ joinProfile q (((j : ℝ) + t) / (2 : ℝ) ^ q)) ∧
  c * (1 - b) ≤ joinProfile q (1 - b)

/-- Indexed range data. The first lower bound is independent of its own upper endpoint. -/
def JoinTable (a top b0 bound : ℝ) : Prop :=
  ∃ (n : ℕ) (h c : ℕ → ℝ) (q : ℕ → ℕ),
    h n = top ∧ (∀ i j, i < j → j ≤ n → h i < h j) ∧
    ∀ i ≤ n, (0 < h i ∧ h i ≤ 1 / 3) ∧ (0 ≤ c i ∧ c i ≤ 1) ∧
      JoinRatioTests (q i) (if i = 0 then b0 else h (i - 1)) (c i) ∧
      Cap a (h i) (c i) bound

theorem joinCovered_of_table (a top b0 bound : ℝ) (hb0 : 0 ≤ b0) (hb : b0 ≤ 1 / 3)
    (table : JoinTable a top b0 bound) : Covered a top b0 bound := by
  obtain ⟨n, h, c, q, hLast, hIncreasing, rows⟩ := table
  intro u β hu0 huTop huβ hβ hbβ
  obtain ⟨i, hi, hui, _, _, hBoundary⟩ :=
    long_first_fitting_range_and_inherited_boundary_ratio n h c q
      (fun i hi => (rows i hi).1) hIncreasing (fun i hi => (rows i hi).2.1)
      b0 u β hb0 hb hu0 (hLast ▸ huTop) huβ hβ hbβ F B (fun _ _ => rfl) (fun _ _ => rfl)
      (fun i hi => (rows i hi).2.2.1)
  exact ⟨h i, c i, (rows i hi).1.1, (rows i hi).1.2, hui,
    (rows i hi).2.1.1, (rows i hi).2.1.2, hBoundary, (rows i hi).2.2.2⟩

theorem joinSixCovered_of_tables
    (a : JoinTable (4 / 3) (1 / 3) 0 (67 / 2000))
    (b : JoinTable (1 / 3) (1 / 3) 0 (1 / 100))
    (c : JoinTable (7 / 3) (1 / 3) 0 (139 / 1000))
    (d : JoinTable (1 / 3) (1 / 3) (7 / 24) (7 / 1000))
    (e : JoinTable (7 / 3) (3 / 10) 0 (63 / 500))
    (g : JoinTable (4 / 3) (7 / 24) (3 / 10) (11 / 400)) : SixCovered :=
  ⟨joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) a,
   joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) b,
   joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) c,
   joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) d,
   joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) e,
   joinCovered_of_table _ _ _ _ (by norm_num) (by norm_num) g⟩

end Frankl.Literature.LongAudit
