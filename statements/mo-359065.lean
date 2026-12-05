import Mathlib

/-! MathOverflow 359065, as1, “Convergence of the expectation of a random variable
when conditioned on its sum with another, independent but not identically distributed”
(https://mathoverflow.net/q/359065). We state the proposed asymptotic estimate,
not a Gaussian approximation. Write `m n = n * s n` for the nonnegative integer
observed total. By independence, conditional on the total `t`, the mass at
`X = k` is proportional to its binomial mass times the Poisson mass at `t-k`.
Cancelling the common positive factor `exp (-λ) * q^n / t!` gives `weight` below,
where `λ = n*(q+ε)`. The conditional expectation is used only on positive-mass
events (automatically the case eventually since `q > 0` and `ε → 0`). Dieter
Kadelka pointed out in the comments that zero perturbations would imply eventual
exact equality, and gave a numerical discrepancy; one finite n alone does not
settle that asymptotic assertion. -/
namespace OMA.S_mo_359065
open Filter
open scoped Topology BigOperators

noncomputable def weight (n t k : ℕ) (q ε : ℝ) : ℝ :=
  if k ≤ t then (n.choose k : ℝ) * (t.descFactorial k : ℝ) *
    ((1-q)/q)^k * ((n : ℝ)*(q+ε))^(t-k) else 0

noncomputable def mean (n t : ℕ) (q ε : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (n+1), (k : ℝ) * weight n t k q ε) /
  (∑ k ∈ Finset.range (n+1), weight n t k q ε)

theorem main : ∀ (q : ℝ), 0 < q → q < 1 → ∀ (ε : ℕ → ℝ) (m : ℕ → ℕ),
    (∀ n, 0 ≤ q + ε n) → Tendsto ε atTop (𝓝 0) →
    Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      |mean n (m n) q (ε n) / n - (1-q)| ≤
        C * (|(m n : ℝ)/n - 1| + |ε n|) := by
  sorry

end OMA.S_mo_359065
