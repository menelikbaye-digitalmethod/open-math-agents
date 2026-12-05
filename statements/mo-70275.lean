import Mathlib

open MeasureTheory Filter Asymptotics

namespace OMA.S_mo_70275

/-- The asker's correlation coefficient
`ρ_j = (E[X_i X_{i+j}] - E[X_i] E[X_{i+j}]) / (E[X_i] E[X_{i+j}])`, taken at `i = 0`
(by stationarity it does not depend on `i`). -/
noncomputable def rho {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (j : ℕ) : ℝ :=
  ((∫ ω, X 0 ω * X j ω ∂P) - (∫ ω, X 0 ω ∂P) * (∫ ω, X j ω ∂P)) /
    ((∫ ω, X 0 ω ∂P) * (∫ ω, X j ω ∂P))

/--
MathOverflow 70275, "Product of correlated random variables"
(https://mathoverflow.net/questions/70275), the specific question in the edit:

Let `X_1, X_2, …` be a stationary sequence of correlated random variables with values in
`{-1, +1}`, `P[X_i = +1] = p`, `p ∈ (0,1)`, whose correlation `ρ_j` (defined as above,
dividing by `E[X_i] E[X_{i+j}]`) satisfies `ρ_j = O(e^{-κ j})` for some `κ > 0`.
Let `P_n = E[∏_{i=1}^n X_i]`.
"Is it true that one can find a sequence `c_n = O(e^{-λ n})` for some `λ > 0` such that
`P_n = ∏_{i=1}^n (2p - 1 + c_i)`?"

Translation choices: indices start at `0` (`X 0, …, X (n-1)` play the role of
`X_1, …, X_n`, and `c i` that of `c_{i+1}`); stationarity is invariance of the law of the
whole path `(X_i)_i` under the shift; `ρ_j = O(e^{-κ j})` is `Asymptotics.IsBigO` at
`atTop`; the product identity is required for every `n` (for `n = 0` both sides are `1`).
-/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → ℝ) (p : ℝ),
      (∀ i, Measurable (X i)) →
      (∀ i ω, X i ω = 1 ∨ X i ω = -1) →
      Measure.map (fun ω i => X (i + 1) ω) P = Measure.map (fun ω i => X i ω) P →
      0 < p → p < 1 →
      (∀ i, P.real {ω | X i ω = 1} = p) →
      (∃ κ : ℝ, 0 < κ ∧ rho P X =O[atTop] fun j : ℕ => Real.exp (-κ * j)) →
      ∃ lam : ℝ, 0 < lam ∧ ∃ c : ℕ → ℝ, (c =O[atTop] fun n : ℕ => Real.exp (-lam * n)) ∧
        ∀ n : ℕ, (∫ ω, ∏ i ∈ Finset.range n, X i ω ∂P) =
          ∏ i ∈ Finset.range n, (2 * p - 1 + c i) := by
  sorry

end OMA.S_mo_70275
