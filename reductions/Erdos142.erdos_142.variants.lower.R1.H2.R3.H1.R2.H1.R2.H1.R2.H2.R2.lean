import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R2

/-!
# From the integer bound to the cyclic bound for 4-term progressions

The target asks for a stretched-exponential saving `|E| ≤ C p / exp (c (log p)^ε)` for subsets
`E` of `ZMod p` with no 4-term progression of nonzero step. We split it into:

* `H1` (cyclic-to-interval transfer): for `k ≥ 2` and `p > 0`, a subset of `ZMod p` with no
  `k`-term progression of nonzero step has at most `r k p` elements. Proof idea: the
  representatives `x.val + 1 ∈ [1, p]` form a set of the same size, and an integer progression of
  positive step inside `[1, p]` has step `< p`, so it reduces to a progression of nonzero step
  modulo `p`.
* `H2` (the integer bound): `r 4 N ≤ C N / exp (c (log N)^ε)` for every `N ≥ 2`.

`main` applies `H1` with `k = 4` and then `H2` at `N = p ≥ 2`.
-/
-- Credit: @SSmurf

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R2_H2_R2

/-- Cyclic-to-interval transfer: progression-free subsets of `ZMod p` are no larger than
progression-free subsets of `[1, p]`. -/
def H1 : Prop :=
  ∀ k p : ℕ, 2 ≤ k → 0 < p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
    E.card ≤ Erdos142.r k p

/-- Stretched-exponential saving for 4-term progressions in `[1, N]`. -/
def H2 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, 2 ≤ N →
    (Erdos142.r 4 N : ℝ) ≤ C * (N : ℝ) / Real.exp (c * Real.log (N : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R2.H2 := by
  intro h1 h2
  obtain ⟨C, c, ε, hC, hc, hε, hb⟩ := h2
  refine ⟨C, c, ε, hC, hc, hε, ?_⟩
  intro p hp E hE
  have hcard : E.card ≤ Erdos142.r 4 p := h1 4 p (by norm_num) hp.pos E hE
  have hcard' : (E.card : ℝ) ≤ (Erdos142.r 4 p : ℝ) := by exact_mod_cast hcard
  exact hcard'.trans (hb p hp.two_le)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R2_H2_R2
