import Mathlib

/-!
# MathOverflow 414524: Multiple Fourier series

Source: https://mathoverflow.net/questions/414524
Credit: @YevhenDiachenko0

For `n > 1` the post studies the spherical partial sums
`S(R) = ∑_{m ∈ ℤ^n, 0 < |m| ≤ R} e^{2π i m·x} / |m|^α` (with `|m|` the Euclidean norm, `α > 0`)
and states precisely what the asker expects: for any fixed `x ∈ ℝ^n` and any `α > n/2 - 1/2`
the limit `lim_{R → ∞} S(R)` exists, and for any fixed `x ∈ ℝ^n` and any `α < n/2 - 1/2`
one has `lim_{R → ∞} |S(R)| = ∞`.  `main` is the conjunction of these two expectations,
for all `n ≥ 2`, all `x` and all `α > 0`, exactly as displayed in the post.

Conventions: `R` ranges over the reals (limit along `atTop` on `ℝ`); the sum is a `finsum` over the
finite set of nonzero integer vectors with `sqrt (∑ m_i^2) ≤ R`; `|m|^α` is the real power.
-/

open Filter Topology

namespace OMA.S_mo_414524

/-- The spherical partial sum `∑_{0 < |m| ≤ R} e^{2π i m·x} / |m|^α` over `m ∈ ℤ^n`. -/
noncomputable def S (n : ℕ) (x : Fin n → ℝ) (α R : ℝ) : ℂ :=
  ∑ᶠ m ∈ {m : Fin n → ℤ | m ≠ 0 ∧ Real.sqrt (∑ i, (m i : ℝ) ^ 2) ≤ R},
    Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (m i : ℝ) * x i : ℝ) : ℂ)) /
      ((Real.sqrt (∑ i, (m i : ℝ) ^ 2) ^ α : ℝ) : ℂ)

theorem main : ∀ n : ℕ, 2 ≤ n → ∀ x : Fin n → ℝ, ∀ α : ℝ, 0 < α →
    ((n : ℝ) / 2 - 1 / 2 < α → ∃ L : ℂ, Tendsto (fun R : ℝ => S n x α R) atTop (𝓝 L)) ∧
    (α < (n : ℝ) / 2 - 1 / 2 → Tendsto (fun R : ℝ => ‖S n x α R‖) atTop atTop) := by
  sorry

end OMA.S_mo_414524
