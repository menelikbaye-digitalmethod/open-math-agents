import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1

/-!
# From `r 5` to 5-AP-free subsets of `range N`

The target asks for a stretched-exponential saving `|A| exp (c (log N)^ε) ≤ N` for subsets `A` of
`range N = {0, …, N-1}` with no 5-term progression of positive step. We split it into:

* `H1` (shift transfer): for `k ≥ 2`, a subset of `range N` with no `k`-term progression of
  positive step has at most `r k N` elements. Proof idea: `x ↦ x + 1` maps it bijectively onto a
  subset of `[1, N]`, and translation preserves progressions.
* `H2` (the integer bound): `r 5 N * exp (c (log N)^ε) ≤ N` for all large `N`.

`main` applies `H1` with `k = 5` and multiplies by the positive factor `exp (c (log N)^ε)`.
-/
-- Credit: @SSmurf

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R2

/-- Shift transfer: progression-free subsets of `range N` are no larger than `r k N`. -/
def H1 : Prop :=
  ∀ k N : ℕ, 2 ≤ k → ∀ A : Finset ℕ, A ⊆ Finset.range N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ A) →
    A.card ≤ Erdos142.r k N

/-- Stretched-exponential saving for 5-term progressions in `[1, N]`, for all large `N`. -/
def H2 : Prop :=
  ∃ N₀ : ℕ, ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ N : ℕ, N₀ ≤ N →
    (Erdos142.r 5 N : ℝ) * Real.exp (c * Real.log (N : ℝ) ^ ε) ≤ (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨N₀, c, ε, hc, hε, hb⟩ := h2
  refine ⟨N₀, c, ε, hc, hε, ?_⟩
  intro N hN A hA hfree
  have hcard : A.card ≤ Erdos142.r 5 N := h1 5 N (by norm_num) A hA hfree
  have hcard' : (A.card : ℝ) ≤ (Erdos142.r 5 N : ℝ) := by exact_mod_cast hcard
  calc (A.card : ℝ) * Real.exp (c * Real.log (N : ℝ) ^ ε)
      ≤ (Erdos142.r 5 N : ℝ) * Real.exp (c * Real.log (N : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_right hcard' (Real.exp_pos _).le
    _ ≤ (N : ℝ) := hb N hN

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R1_H1_R2
