import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3
import Mathlib

/-!
H1 transfers a cyclic progression-free set to the integer interval [1,m]
by sending a residue z to z.val+1. Its cardinality is at most r k m.
H2 is the remaining super-polylogarithmic bound for integer extremal
numbers at the odd sizes 2*N+1. Applying the transfer lemma to each cyclic
set proves the density bound of the parent. H1 is proved in a companion.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k m : ℕ, 2 ≤ k → 0 < m → ∀ E : Finset (ZMod m),
    (¬ ∃ a d : ZMod m, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod m) * d ∈ E) →
    E.card ≤ r k m

def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r k (2 * N + 1) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) *
      Real.exp (-c * Real.log (Real.log ((2 * N + 1 : ℕ) : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3.H2 := by
  intro hcard hbound k hk
  obtain ⟨A, c, hA, hc, hb⟩ := hbound k hk
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hb] with N hN E hE
  have hle : (E.card : ℝ) ≤ (r k (2 * N + 1) : ℝ) := by
    exact_mod_cast hcard k (2 * N + 1) (by omega) (by omega) E hE
  exact hle.trans hN

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1
