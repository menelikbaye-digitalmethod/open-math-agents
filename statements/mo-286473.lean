import Mathlib

/-!
# Characterizing n-exceptions of the ring of symmetric polynomials

Source: https://mathoverflow.net/questions/286473
Credit: @zarnab222-dev

The source calls a homogeneous symmetric polynomial f(x_1, ..., x_n) of degree d an n-exception if the real
span of A_f = {df/dx_1, ..., df/dx_n, sum_j x_j d^2 f/dx_j^2} has dimension exactly n, and states:
the power sums p_k = x_1^k + ... + x_n^k are n-exceptions if n >= 3 and k > 1 (it states the same for the
elementary symmetric polynomials e_k, which is not stated here).
This states the power-sum claim for all n >= 3 and k >= 2, with real coefficients, using the Mathlib power sum
`MvPolynomial.psum` and formal partial derivatives `MvPolynomial.pderiv`.
-/

namespace OMA.S_mo_286473

open MvPolynomial

/-- The polynomial sum_j x_j d^2 f / dx_j^2. -/
noncomputable def E {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j, X j * pderiv j (pderiv j f)

/-- The set A_f of the source. -/
def A {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : Set (MvPolynomial (Fin n) ℝ) :=
  Set.range (fun i => pderiv i f) ∪ {E f}

/-- `f` is a homogeneous symmetric polynomial of degree `d` whose set `A_f` spans a space of dimension `n`. -/
def IsException (n d : ℕ) (f : MvPolynomial (Fin n) ℝ) : Prop :=
  f.IsHomogeneous d ∧ f.IsSymmetric ∧ Module.finrank ℝ (Submodule.span ℝ (A f)) = n

theorem main : ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 2 ≤ k → IsException n k (psum (Fin n) ℝ k) := by
  sorry

end OMA.S_mo_286473
