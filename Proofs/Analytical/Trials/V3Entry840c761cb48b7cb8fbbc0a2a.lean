import V3BatchLeaf0
import V3BatchLeaf1
import V3BatchLeaf2
import V3BatchLeaf3
import LongCert
import LongMath
import LiteratureBase
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open Finset
namespace Frankl.Literature
variable {α : Type} [DecidableEq α]
theorem longcert_runrows_bridge_last_index (n : Nat) (rows : List (Nat × Nat × List Int)) (s : Nat → Nat) (hpos : 0 < n) (hwidth : ∀ r ∈ rows, r.2.2.length = n) (hpath : ∀ i < rows.length, (rows.getD i (0, 0, [])).1 ≤ s i ∧ s i ≤ (rows.getD i (0, 0, [])).2.1 ∧ s i < n) (hmono : ∀ i j, i < j → j < rows.length → s i ≤ s j) : ∃ v : Int, (LongCert.runRows (LongCert.firstRow n) rows).getD (n - 1) none = some v ∧ (∑ i ∈ Finset.range rows.length, (rows.getD i (0, 0, [])).2.2.getD (s i) 0) ≤ v := by
    have replicate_getD : ∀ (m u : Nat), u < m →
        (List.replicate m (some (0 : Int))).getD u none = some 0 := by
      intro m
      induction m with
      | zero =>
          intro u hu
          omega
      | succ k ih =>
          intro u hu
          cases u with
          | zero =>
              simp
          | succ u =>
              have hu' : u < k := by omega
              change (List.replicate k (some (0 : Int))).getD u none = some 0
              exact ih u hu'
    have fold_ge : ∀ (L : List Nat) (g : Nat → Option Int) (a : Int),
        ∃ b : Int,
          List.foldl (fun (acc : Option Int) (j : Nat) =>
            LongCert.stepMax acc (g j)) (some a) L = some b ∧ a ≤ b := by
      intro L
      induction L with
      | nil =>
          intro g a
          exact ⟨a, rfl, le_rfl⟩
      | cons x xs ih =>
          intro g a
          cases hgx : g x with
          | none =>
              have hstep : LongCert.stepMax (some a) (g x) = some a := by
                simp [LongCert.stepMax, hgx]
              rcases ih g a with ⟨b, hb, hab⟩
              exact ⟨b, by simpa [List.foldl_cons, hstep] using hb, hab⟩
          | some z =>
              have hstep : LongCert.stepMax (some a) (g x) = some (max a z) := by
                simp [LongCert.stepMax, hgx]
              rcases ih g (max a z) with ⟨b, hb, hab⟩
              exact ⟨b, by simpa [List.foldl_cons, hstep] using hb,
                le_trans (le_max_left a z) hab⟩
    have stepMax_some_right : ∀ (acc : Option Int) (w : Int),
        ∃ c : Int, LongCert.stepMax acc (some w) = some c ∧ w ≤ c := by
      intro acc w
      cases acc with
      | none =>
          exact ⟨w, rfl, le_rfl⟩
      | some a =>
          exact ⟨max a w, by simp [LongCert.stepMax], le_max_right a w⟩
    have fold_contains : ∀ (L : List Nat) (g : Nat → Option Int)
        (acc : Option Int) (j : Nat) (w : Int),
        j ∈ L → g j = some w →
        ∃ v : Int,
          List.foldl (fun (acc : Option Int) (t : Nat) =>
            LongCert.stepMax acc (g t)) acc L = some v ∧ w ≤ v := by
      intro L
      induction L with
      | nil =>
          intro g acc j w hmem hgj
          cases hmem
      | cons x xs ih =>
          intro g acc j w hmem hgj
          rcases List.mem_cons.mp hmem with hEq | htail
          · subst j
            rcases stepMax_some_right acc w with ⟨c, hc, hwc⟩
            rcases fold_ge xs g c with ⟨b, hb, hcb⟩
            refine ⟨b, ?_, le_trans hwc hcb⟩
            simpa [List.foldl_cons, hgj, hc] using hb
          · rcases ih g (LongCert.stepMax acc (g x)) j w htail hgj with
              ⟨v, hv, hwv⟩
            refine ⟨v, ?_, hwv⟩
            simpa [List.foldl_cons] using hv
    have main : ∀ (rows : List (Nat × Nat × List Int))
        (states : List (Option Int)) (p : Nat → Nat) (q : Nat) (c : Int),
        states.length = n →
        q < n →
        (∀ u, q ≤ u → u < n →
          ∃ w, states.getD u none = some w ∧ c ≤ w) →
        (∀ r ∈ rows, r.2.2.length = n) →
        (∀ i < rows.length,
          (rows.getD i (0, 0, [])).1 ≤ p i ∧
          p i ≤ (rows.getD i (0, 0, [])).2.1 ∧ p i < n) →
        (∀ i j, i < j → j < rows.length → p i ≤ p j) →
        (∀ i < rows.length, q ≤ p i) →
        ∃ v : Int,
          (LongCert.runRows states rows).getD (n - 1) none = some v ∧
          c + ∑ i ∈ Finset.range rows.length,
            (rows.getD i (0, 0, [])).2.2.getD (p i) 0 ≤ v := by
      intro rows
      induction rows with
      | nil =>
          intro states p q c hlen hq hdom hwidth hpath hmono hqle
          rcases hdom (n - 1) (by omega) (by omega) with ⟨w, hw, hcw⟩
          refine ⟨w, ?_, ?_⟩
          · simpa [LongCert.runRows] using hw
          · simpa using hcw
      | cons r rest ih =>
          intro states p q c hlen hq hdom hwidth hpath hmono hqle
          have h0 := hpath 0 (by simp)
          have hp0lo : r.1 ≤ p 0 := by simpa using h0.1
          have hp0hi : p 0 ≤ r.2.1 := by simpa using h0.2.1
          have hp0n : p 0 < n := by simpa using h0.2.2
          have hqp0 : q ≤ p 0 := by
            have h := hqle 0 (by simp)
            simpa using h
          have hvalslen : r.2.2.length = n := by
            exact hwidth r (by simp)
          have hscan := Frankl.Literature.long_cert_scan_prefix_invariant
            states r.2.2 r.1 r.2.1 0 n none hlen hvalslen
          let states' : List (Option Int) :=
            LongCert.scan states r.2.2 r.1 r.2.1 0 none
          have hscan_len : states'.length = n := by
            simpa [states'] using hscan.1
          have hscan_get : ∀ i < n, states'.getD i none =
              List.foldl (fun (acc : Option Int) (j : Nat) =>
                LongCert.stepMax acc (LongCert.cell (states.getD j none)
                  (r.2.2.getD j 0) r.1 r.2.1 (0 + j))) none
                (List.range (i + 1)) := by
            intro i hi
            simpa [states'] using hscan.2 i hi
          let val : Int := r.2.2.getD (p 0) 0
          have hval : r.2.2.getD (p 0) 0 = val := rfl
          have hdom' : ∀ u, p 0 ≤ u → u < n →
              ∃ w, states'.getD u none = some w ∧ c + val ≤ w := by
            intro u hpu hun
            rcases hdom (p 0) hqp0 hp0n with ⟨v0, hv0, hcv0⟩
            let g : Nat → Option Int := fun j =>
              LongCert.cell (states.getD j none) (r.2.2.getD j 0)
                r.1 r.2.1 (0 + j)
            have hcond : r.1 ≤ 0 + p 0 ∧ 0 + p 0 ≤ r.2.1 := by
              constructor
              · simpa using hp0lo
              · simpa using hp0hi
            have hg0 : g (p 0) = some (v0 + val) := by
              simp only [g, LongCert.cell, hv0, if_pos hcond, val, Option.map_some]
            have hmem : p 0 ∈ List.range (u + 1) := by
              simp [Nat.lt_succ_iff, hpu]
            rcases fold_contains (List.range (u + 1)) g none (p 0)
                (v0 + val) hmem hg0 with ⟨w, hwfold, hwge⟩
            refine ⟨w, ?_, ?_⟩
            · exact Eq.trans (hscan_get u hun) hwfold
            · have hcval : c + val ≤ v0 + val := by omega
              exact le_trans hcval hwge
          have hwidth_tail : ∀ r' ∈ rest, r'.2.2.length = n := by
            intro r' hr'
            exact hwidth r' (by simp [hr'])
          have hpath_tail : ∀ i < rest.length,
              (rest.getD i (0, 0, [])).1 ≤ p (i + 1) ∧
              p (i + 1) ≤ (rest.getD i (0, 0, [])).2.1 ∧
              p (i + 1) < n := by
            intro i hi
            have hi' : i + 1 < (r :: rest).length := by
              simp only [List.length_cons]
              omega
            have h := hpath (i + 1) hi'
            simpa using h
          have hmono_tail : ∀ i j, i < j → j < rest.length →
              p (i + 1) ≤ p (j + 1) := by
            intro i j hij hj
            exact hmono (i + 1) (j + 1) (by omega) (by
              simp only [List.length_cons]
              omega)
          have hqle_tail : ∀ i < rest.length, p 0 ≤ p (i + 1) := by
            intro i hi
            have hlt : i + 1 < (r :: rest).length := by
              simp only [List.length_cons]
              omega
            exact hmono 0 (i + 1) (by omega) hlt
          rcases ih states' (fun i => p (i + 1)) (p 0) (c + val)
              hscan_len hp0n hdom' hwidth_tail hpath_tail hmono_tail
              hqle_tail with ⟨v, hvrun, hvbound⟩
          refine ⟨v, ?_, ?_⟩
          · simpa [LongCert.runRows, List.foldl_cons, states'] using hvrun
          · have hsum : ∑ i ∈ Finset.range (r :: rest).length,
                ((r :: rest).getD i (0, 0, [])).2.2.getD (p i) 0
              = val + ∑ i ∈ Finset.range rest.length,
                  (rest.getD i (0, 0, [])).2.2.getD (p (i + 1)) 0 := by
              simp only [List.length_cons]
              rw [Finset.sum_range_succ', add_comm]
              simp [val]
            rw [hsum]
            simpa [add_assoc] using hvbound
    have hdom0 : ∀ u, 0 ≤ u → u < n →
        ∃ w, (LongCert.firstRow n).getD u none = some w ∧ (0 : Int) ≤ w := by
      intro u _ hu_n
      refine ⟨0, ?_, le_rfl⟩
      simpa [LongCert.firstRow] using replicate_getD n u hu_n
    have hmain := main rows (LongCert.firstRow n) s 0 0
      (by simp [LongCert.firstRow])
      hpos
      hdom0
      hwidth
      hpath
      hmono
      (by intro i hi; exact Nat.zero_le (s i))
    simpa using hmain
end Frankl.Literature


#print axioms Frankl.Literature.longcert_runrows_bridge_last_index
#check Frankl.Literature.longcert_runrows_bridge_last_index
