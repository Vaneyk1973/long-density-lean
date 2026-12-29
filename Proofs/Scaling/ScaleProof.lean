import Goals
import ReplayTypes

open Frankl.Literature Frankl.Literature.LongAudit Finset
namespace LongReplay
noncomputable section

def cutA (a c : ℝ) (l j : ℕ) :=
  (a + (1 - c * min 1 (max 0 (2 - (j : ℝ) / (l : ℝ)))) *
    (2 * (F j j : ℝ) / (j : ℝ))) / (j : ℝ) - 2 / ((max j l : ℕ) : ℝ)
def cutE (l j : ℕ) : ℝ := if l ≤ j then 1 / ((j : ℝ) * ((j : ℝ) + 1)) else 0
def psi (q : ℕ) : ℝ → ℝ :=
  Nat.rec (fun z : ℝ => min (2 * min z (1 - z)) (1 - min z (1 - z)))
    (fun _ (prev : ℝ → ℝ) z => min z (1 - z) + prev (2 * min z (1 - z)) / 2) q

def Leaf (a c h cap : ℝ) (H q N : ℕ) (g : ℕ → ℝ) (rows : Rows) : Prop :=
  ∀ (d T : ℕ) (S : ℝ) (x : ℕ → ℝ) (m : ℕ → ℕ), 512 ≤ T →
    0 < H → H < 512 → 0 ≤ a → 0 ≤ c → c ≤ 1 → 0 < h → h ≤ 1 / 3 →
    (∀ i < T, 0 ≤ x i) → (∑ i ∈ range T, x i) ≤ h →
    (∀ i < T, (m i : ℝ) / (2 : ℝ) ^ d = ∑ r ∈ range (i+1), x r) →
    g 0 = 0 → g N = h →
    (∀ i k, i < k → k ≤ N → g i < g k) →
    (∀ i < (2 : ℕ) ^ q, ∀ t : ℝ,
      (t = 0 ∨ t = 1 / 3 ∨ t = 1 / 2 ∨ t = 2 / 3 ∨ t = 1) →
      ((i : ℝ) + t) / (2 : ℝ) ^ q < h →
      ∃ k ≤ N, g k = ((i : ℝ) + t) / (2 : ℝ) ^ q) →
    (∀ l : ℕ, 1 ≤ l → l ≤ 512 → S ≤ ∑ i ∈ range T,
      (cutA a c l (i+1) * x i - cutE l (i+1) *
        ((B d (m i) : ℝ) / (2 : ℝ) ^ d - 2 * ((m i : ℝ) / (2 : ℝ) ^ d)))) →
    (∀ i < H, low rows i ≤ N ∧ high rows i ≤ N) →
    (∀ i < H, g (low rows i) ≤ (m i : ℝ) / (2 : ℝ) ^ d ∧
        (m i : ℝ) / (2 : ℝ) ^ d ≤ g (high rows i)) → S ≤ cap

def mix (cuts : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) (j : ℕ) :=
  ∑ l ∈ cuts, w l * f l j

def entry (a c M : ℝ) (H q : ℕ) (g : ℕ → ℝ) (cuts : Finset ℕ) (w : ℕ → ℝ)
    (i k : ℕ) : ℝ :=
  (mix cuts w (cutA a c) (i+1) -
    (if i+1 < H then mix cuts w (cutA a c) (i+1+1) else M)) * g k -
    mix cuts w cutE (i+1) * (psi q (g k) - 2 * g k)

theorem scaleProof (a c h M : ℝ) (H q N : ℕ) (g : ℕ → ℝ) (rows : Rows)
    (v o s n b : ℤ) (hv : Verified rows (N+1) v o s n b)
    (hp : PrefixOK rows (N+1) v) (hlen : rows.length = H)
    (cuts : Finset ℕ) (w : ℕ → ℝ)
    (hIndices : ∀ l ∈ cuts, 1 ≤ l ∧ l ≤ 512)
    (hWeight : ∀ l ∈ cuts, 0 ≤ w l) (hNorm : ∑ l ∈ cuts, w l = 1)
    (hM : 0 ≤ M) (hFloor : (a + 7) / 512 ≤ M)
    (hFinite : ∀ j, H < j → j ≤ 512 → mix cuts w (cutA a c) j ≤ M)
    (hOffset : (s : ℝ) * (M * h) = (o : ℝ))
    (hEntry : ∀ i < H, ∀ k ≤ N,
      (s : ℝ) * entry a c M H q g cuts w i k = (val rows i k : ℝ)) :
    Leaf a c h ((n : ℝ) / (b : ℝ)) H q N g rows := by
  intro d T S x m hT hH0 hH ha hc0 hc1 hh0 hh hx hm hz h0 hN hg hk hcut hidx hbox
  have hs : (0 : ℝ) < s := by exact_mod_cast hv.2.1
  have hb : (0 : ℝ) < b := by exact_mod_cast hv.2.2.1
  have hcap : (v : ℝ) ≤ s * ((n : ℝ) / b - M * h) := by
    rw [mul_sub, hOffset, ← mul_div_assoc, le_sub_iff_add_le, le_div_iff₀ hb, add_comm, mul_comm (s : ℝ)]
    exact_mod_cast hv.2.2.2
  unfold PrefixOK at hp
  rw [hlen, Nat.add_sub_cancel] at hp
  have hreal := (long_scaled_integer_prefix_certificate_bounds_real_leaf H N
    (low rows) (high rows) (entry a c M H q g cuts w) (val rows)
    s (M*h) ((n : ℝ)/b) v hs (fun i hi k hk _ _ => (hEntry i hi k hk).le) hcap hp).2.1
  have hscore := long_actual_profile_and_bit_sum_certificate_leaf_soundness T H d q N hT hH0 hH
    F B (fun _ _ => rfl) (fun _ _ => rfl) a c M h S ha hc0 hc1 hM hh0 hh hFloor
    cuts w hIndices hWeight hNorm x m hx hm hz g h0 hN hg hk (low rows) (high rows) hidx
    hFinite (fun l hl => hcut l (hIndices l hl).1 (hIndices l hl).2) hbox
  have hfin : (S : WithBot ℝ) ≤ ↑(M*h) + (↑((n : ℝ)/b - M*h) : WithBot ℝ) :=
    hscore.trans (add_le_add_right hreal _)
  rw [← WithBot.coe_add, add_sub_cancel, WithBot.coe_le_coe] at hfin
  exact hfin
end
end LongReplay
