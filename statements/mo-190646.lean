import Mathlib

/-!
# Positivity of Hall-Littlewood polynomials at -t for strictly 2-separated weights

Source: https://mathoverflow.net/questions/190646
Credit: Sudharsan Rajendiran

The asker considers λ = (λ₁, …, λₙ) of nonnegative integers with λᵢ ≥ λᵢ₊₁ + 2 and the polynomial
P_λ(x₁,…,xₙ; t) = Σ_{σ ∈ Sₙ} σ( x₁^λ₁ ⋯ xₙ^λₙ ∏_{i<j} (xᵢ - t xⱼ)/(xᵢ - xⱼ) ),
and states the strong belief (confirmed by computations and a geometric argument) that
P_λ(x₁,…,xₙ; -t) has positive (nonnegative) coefficients. No answer settles the claim.

Formalisation conventions:
* Polynomials live in `MvPolynomial (Option (Fin n)) ℤ`: the variable `some i` is xᵢ and `none` is t.
* A permutation σ acts by `rename (Option.map σ)` (xᵢ ↦ x_{σ i}, t fixed). Since σ maps the
  Vandermonde product Δ = ∏_{i<j} (xᵢ - xⱼ) to sign(σ) Δ, the polynomial P = P_λ(x; -t) is
  characterised by P * Δ = Σ_σ sign(σ) σ( x^λ ∏_{i<j} (xᵢ + t xⱼ) ) (Δ is a nonzero divisor, so P is unique).
* Positive coefficients is read as: every coefficient is ≥ 0.
-/

namespace OMA.S_mo_190646

open MvPolynomial

/-- The numerator x^λ ∏_{i<j} (xᵢ + t xⱼ), i.e. the Hall-Littlewood numerator with t replaced by -t. -/
noncomputable def num (n : ℕ) (lam : Fin n → ℕ) : MvPolynomial (Option (Fin n)) ℤ :=
  (∏ i : Fin n, X (some i) ^ lam i) *
    ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (X (some i) + X none * X (some j))

/-- The antisymmetrisation Σ_σ sign(σ) σ(num). -/
noncomputable def antisym (n : ℕ) (lam : Fin n → ℕ) : MvPolynomial (Option (Fin n)) ℤ :=
  ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • rename (Option.map σ) (num n lam)

/-- The Vandermonde product ∏_{i<j} (xᵢ - xⱼ). -/
noncomputable def vandermonde (n : ℕ) : MvPolynomial (Option (Fin n)) ℤ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (X (some i) - X (some j))

theorem main :
    ∀ (n : ℕ) (lam : Fin n → ℕ),
      (∀ i j : Fin n, j.val = i.val + 1 → lam j + 2 ≤ lam i) →
      ∀ P : MvPolynomial (Option (Fin n)) ℤ, P * vandermonde n = antisym n lam →
        ∀ m, 0 ≤ P.coeff m := by
  sorry

end OMA.S_mo_190646
