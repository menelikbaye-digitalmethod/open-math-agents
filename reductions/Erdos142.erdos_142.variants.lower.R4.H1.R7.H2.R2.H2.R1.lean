import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2
import Mathlib

/-!
H1 bounds a cyclic progression-free set by the integer extremal cardinality,
using the translated lift z.val+1 into the interval [1,m]. H2 retains the open
integer density bound at large primes for arbitrarily large progression lengths with exactly the parent's logarithmic
saving. Applying H1 gives the desired cyclic density estimate.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1

open Erdos142 Filter

def H1 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 0 < m → ∀ E : Finset (ZMod m),
    (¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E) →
    E.card ≤ r k m

def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 2 ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ p : ℕ in atTop, p.Prime →
    (r k p : ℝ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2.H2 := by
  intro card_bound density K
  obtain ⟨k, hk, hk2, ε, hε, hb⟩ := density K
  refine ⟨k, hk, ε, hε, ?_⟩
  filter_upwards [hb] with p hp hprime E hfree
  have hc : (E.card : ℝ) ≤ (r k p : ℝ) := by
    exact_mod_cast card_bound k p hk2 hprime.pos E hfree
  exact hc.trans (hp hprime)

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1
