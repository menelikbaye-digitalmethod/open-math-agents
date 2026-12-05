import Mathlib

/-!
# The affine chart x₀ = 1 of the prime-number scheme is one point

Source: https://mathoverflow.net/questions/473454

In `R = ℂ[x₀, x₁, x₂, …]` let `φ` send `x₀ ↦ 1` and `xᵢ ↦ pᵢ` (the `i`-th prime), let `K` be the set
of homogeneous polynomials of positive degree with coefficients in `{-1, 0, 1}` that `φ` kills,
and let `I = (K)`. The question asks what can be said about `I` and `Proj(R/I)`. `main` describes the
chart `D₊(x₀)`: a point `y` of `ℂ^ℕ` with `y₀ = 1` lies on the zero locus of `I` exactly when
`y = (1, 2, 3, 5, 7, 11, …)`, so this chart of `Proj(R/I)` has a single complex point.
-/

open MvPolynomial

namespace OMA.S_mo_473454

/-- The point `(1, 2, 3, 5, 7, 11, …)` of `ℂ^ℕ`: `x₀ ↦ 1` and `xᵢ ↦ pᵢ`, the `i`-th prime. -/
noncomputable def primePoint (i : ℕ) : ℂ :=
  if i = 0 then 1 else (Nat.nth Nat.Prime (i - 1) : ℂ)

/-- The set `K` of the question: homogeneous polynomials of positive degree in `x₀, x₁, …`
with all coefficients in `{-1, 0, 1}` that vanish at `(1, 2, 3, 5, 7, …)`. -/
def K : Set (MvPolynomial ℕ ℂ) :=
  {f | (∃ i : ℕ, 1 ≤ i ∧ f.IsHomogeneous i) ∧
    (∀ m, f.coeff m = -1 ∨ f.coeff m = 0 ∨ f.coeff m = 1) ∧ eval primePoint f = 0}

theorem main : {y : ℕ → ℂ | y 0 = 1 ∧ ∀ f ∈ Ideal.span K, eval y f = 0} = {primePoint} := by
  sorry

end OMA.S_mo_473454
