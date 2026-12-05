import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1

/-!
# From the integer bound to the cyclic bound for long progressions

The target asks, for every `k ≥ 5`, for a saving `|E| ≤ C p exp (-c (log p)^ε)` for subsets `E`
of `ZMod p` (`p` a large prime) with no `k`-term progression of nonzero step. We split it into:

* `H1` (cyclic-to-interval transfer): for `k ≥ 2` and `p > 0`, a subset of `ZMod p` with no
  `k`-term progression of nonzero step has at most `r k p` elements. Proof idea: the
  representatives `x.val + 1 ∈ [1, p]` form a set of the same size, and an integer progression of
  positive step inside `[1, p]` has step `< p`, so it reduces to a progression of nonzero step
  modulo `p`.
* `H2` (the integer bound): for `k ≥ 5`, `r k N ≤ C N exp (-c (log N)^ε)` for all large `N`.

`main` applies `H1` and then `H2` at `N = p`.
-/
-- Credit: @SSmurf

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1

open Filter

/-- Cyclic-to-interval transfer: progression-free subsets of `ZMod p` are no larger than
progression-free subsets of `[1, p]`. -/
def H1 : Prop :=
  ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ Erdos142.r k p

/-- Stretched-exponential saving for long progressions in `[1, N]`, for all large `N`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (Erdos142.r k N : ℝ) ≤ C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hb⟩ := h2 k hk
  refine ⟨C, c, ε, hC, hc, hε, ?_⟩
  filter_upwards [hb] with p hbp hp E hE
  have hcard : E.card ≤ Erdos142.r k p := h1 k p (by omega) hp.pos E hE
  have hcard' : (E.card : ℝ) ≤ (Erdos142.r k p : ℝ) := by exact_mod_cast hcard
  exact hcard'.trans hbp

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1
