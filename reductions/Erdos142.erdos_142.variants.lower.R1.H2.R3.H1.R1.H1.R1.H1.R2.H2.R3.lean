import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2

/-!
# From the bound on `r k` to the existence of progressions in dense sets

The target says: for `k ≥ 5`, every `S ⊆ [1, M]` with more than `C M exp (-c (log M)^ε)` elements
contains a `k`-term progression of positive step, for all large `M`. We split it into:

* `H1` (counting transfer): a subset of `[1, M]` with no `k`-term progression of positive step
  has at most `r k M` elements (for `k ≥ 2`). Proof idea: such a set is
  `Set.IsAPOfLengthFree k`, so it is one of the sets in the supremum defining `r k M`.
* `H2` (the bound): for `k ≥ 5`, `r k M ≤ C M exp (-c (log M)^ε)` for all large `M`.

`main` argues by contradiction: a set with no progression has at most `r k M` elements by `H1`,
which is at most the threshold by `H2`.
-/
-- Credit: @SSmurf

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3

open Filter

/-- Counting transfer: progression-free subsets of `[1, M]` have at most `r k M` elements. -/
def H1 : Prop :=
  ∀ k M : ℕ, 2 ≤ k → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 M →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, i < k → a + i * d ∈ S) →
    S.card ≤ Erdos142.r k M

/-- Stretched-exponential bound for `r k`, `k ≥ 5`, for all large `M`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ᶠ M : ℕ in atTop, (Erdos142.r k M : ℝ) ≤ C * (M : ℝ) * Real.exp (-c * Real.log (M : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hb⟩ := h2 k hk
  refine ⟨C, c, ε, hC, hc, hε, ?_⟩
  filter_upwards [hb] with M hM S hS hbig
  by_contra hno
  have hcard : S.card ≤ Erdos142.r k M := h1 k M (by omega) S hS hno
  have hcard' : (S.card : ℝ) ≤ (Erdos142.r k M : ℝ) := by exact_mod_cast hcard
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H2_R3
