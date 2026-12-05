import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2
import Mathlib

/-!
# Cyclic-to-interval transfer reduction (`k ≥ 5`, all primes)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2.H2`
(a stretched-exponential bound for `k`-AP-free subsets of `ZMod p`, every prime `p`) into:

1. `H1` (the interval bound): for each `k ≥ 5`, `r k N ≤ C * N / exp (c * (log N) ^ ε)` for all `N ≥ 2`.
2. `H2` (cyclic-to-interval transfer): a subset of `ZMod p` with no nontrivial `k`-term progression has at
   most `r k p` elements, by lifting `E` to `{1, …, p}` through `x ↦ x.val + 1`: a `k`-term progression with
   difference `0 < d` inside `{1, …, p}` has `d < p`, so it maps to a nontrivial progression of `E`.
-/

-- Credit: @SSmurf

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R2

open Erdos142 Real

/-- The interval version of the bound, for every `k ≥ 5` and every `N ≥ 2`. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 2 ≤ N →
    (r k N : ℝ) ≤ C * (N : ℝ) / Real.exp (c * Real.log (N : ℝ) ^ ε)

/-- Cyclic-to-interval transfer: a `k`-AP-free subset of `ZMod p` is no larger than `r k p`. -/
def H2 : Prop :=
  ∀ k p : ℕ, 2 ≤ k → p.Prime → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ r k p

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hb⟩ := h1 k hk
  refine ⟨C, c, ε, hC, hc, hε, ?_⟩
  intro p hp E hE
  have hcard : (E.card : ℝ) ≤ (r k p : ℝ) := by exact_mod_cast h2 k p (by omega) hp E hE
  exact hcard.trans (hb p hp.two_le)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R2_H2_R2
