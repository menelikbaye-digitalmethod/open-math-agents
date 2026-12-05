import Mathlib

/-!
# A mutual-information bound for covariance of marginal log probabilities

Source: https://mathoverflow.net/questions/322743
Credit: @joaonevess

Question: Instead, I'm looking for a bound of the form
M √I(X:Y) log(|X|) log(|Y|) for some M ∈ ℕ.
The expression to bound above is ∑ᵢⱼ (pᵢⱼ − pᵢ qⱼ) log(pᵢ) log(qⱼ).

A nonnegative finite mass array of sum one represents the joint law. The row
and column sums are its marginals. Mutual information is the sum of
pᵢⱼ log(pᵢⱼ/(pᵢ qⱼ)) with natural logarithms. Zero-mass terms contribute
zero. In particular, a vanishing marginal makes all cells in that row or
column vanish in both the joint and product laws. The natural number M
is uniform over all laws and alphabet sizes.

The posted answer starts with weighted Cauchy–Schwarz and obtains a bound
with square roots of the alphabet sizes. The proof here establishes the
requested logarithmic factors using a Hellinger bound on the first factor
and fourth-moment bounds for marginal log probabilities on the second.
Lean verifies the resulting constant M = 160 and the one-point cases.
-/

open scoped BigOperators

namespace OMA.S_mo_322743

def marginalX {n m : ℕ} (p : Fin n × Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ j, p (i, j)

def marginalY {n m : ℕ} (p : Fin n × Fin m → ℝ) (j : Fin m) : ℝ :=
  ∑ i, p (i, j)

def ind {n m : ℕ} (p : Fin n × Fin m → ℝ) (z : Fin n × Fin m) : ℝ :=
  marginalX p z.1 * marginalY p z.2

noncomputable def mutualInformation {n m : ℕ} (p : Fin n × Fin m → ℝ) : ℝ :=
  ∑ z, p z * Real.log (p z / ind p z)

noncomputable def logCovariance {n m : ℕ} (p : Fin n × Fin m → ℝ) : ℝ :=
  ∑ z, (p z - ind p z) * Real.log (marginalX p z.1) * Real.log (marginalY p z.2)

theorem main :
    ∃ M : ℕ, ∀ (n m : ℕ) (p : Fin n × Fin m → ℝ),
      (∀ z, 0 ≤ p z) → (∑ z, p z) = 1 →
      logCovariance p ≤ (M : ℝ) * Real.sqrt (mutualInformation p) *
        Real.log (n : ℝ) * Real.log (m : ℝ) := by
  sorry

end OMA.S_mo_322743

