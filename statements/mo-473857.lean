import Mathlib

/-!
# Weighted squared norm of a truncated multivariate normal vector

Source: https://mathoverflow.net/questions/473857
Credit: Sudharsan Rajendiran

Let X ~ N(0, Σ) in ℝ^n where the precision matrix Q = Σ⁻¹ is diag(n, n-1, …, 1) plus the
upper-left triangle of ones with zero diagonal: with 0-based indices, Q i i = n - i and, for i ≠ j,
Q i j = 1 if i + j ≤ n - 1 and Q i j = 0 otherwise. The asker wants an upper bound
E[ ∑ᵢ Q i i X_i² | X ≥ 0 ] ≤ ε n with a constant ε < 1 (numerical experiments give ε < 0.7).

Formalisation conventions: the conditional expectation given X ≥ 0 (coordinatewise) is written via the
Gaussian density: the ratio of the Lebesgue integrals over the closed positive orthant of
(∑ᵢ Q i i xᵢ²) exp(-xᵀQx/2) and of exp(-xᵀQx/2). For n = 1 the quantity equals exactly 1 = n
(a half-normal second moment), so no ε < 1 works there; to avoid this trivial counterexample we add
the hypothesis n ≥ 2. The constant ε is required to be independent of n.
-/

namespace OMA.S_mo_473857

/-- The precision matrix Q = Σ⁻¹ of size n. -/
noncomputable def Q (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if i = j then (n : ℝ) - ((i : ℕ) : ℝ) else if (i : ℕ) + (j : ℕ) + 1 ≤ n then 1 else 0

/-- The quadratic form xᵀ Q x. -/
noncomputable def quad (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, Q n i j * x i * x j

/-- The unnormalised Gaussian density exp(-xᵀQx/2). -/
noncomputable def dens (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-(quad n x) / 2)

/-- The closed positive orthant {x | x ≥ 0}. -/
def orthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- E[ ∑ᵢ Q i i X_i² | X ≥ 0 ] for X ~ N(0, Q⁻¹). -/
noncomputable def condMoment (n : ℕ) : ℝ :=
  (∫ x in orthant n, (∑ i : Fin n, Q n i i * x i ^ 2) * dens n x) /
    (∫ x in orthant n, dens n x)

theorem main :
    ∃ ε : ℝ, ε < 1 ∧ ∀ n : ℕ, 2 ≤ n → condMoment n ≤ ε * (n : ℝ) := by
  sorry

end OMA.S_mo_473857
