import Mathlib

/-!
# Decomposition of injective modules over Noetherian rings

Source: https://mathoverflow.net/questions/293187
Credit: @xor2k

The question (MathOverflow 293187) reads:
  Let A = C[x_1, ..., x_n] be a polynomial algebra over the complex numbers. [...]
  Since A is projective over itself, the C-dual module A^* = C[[x_1, ..., x_n]] is known to be
  injective and the generatings x_i of A act on A^* by partial derivatives d/dx^i. [...]
  As I can see, for any y in C^n the module A^* has the indecomposible A-submodules
  M_y = { p(x) e^{yx} | p(x) in A }, where yx stands for the inner product of vectors in C^n. [...]
  Is it true that A^* is isomorphic to the direct sum over y in C^n of the M_y ?

What is stated: the answer YES, for every n >= 1, as the existence of an isomorphism of
A-modules between the dual A^* and the external direct sum of the modules M_y over all
y in C^n. This is the weakest reading of the question (any isomorphism, not necessarily the sum
map of the inclusions). The case n = 0 is excluded (there A = C and both sides are C). The
reference request at the end of the post is not stated.

Conventions:
* `A n` is `MvPolynomial (Fin n) ℂ`, and `Dual n` is the C-dual `A n →ₗ[ℂ] ℂ` with its usual
  A-module structure, (p • φ)(r) = φ(p * r).
* The identification of A^* with C[[x]] under which x_i acts by the partial derivative d/dx_i is
  `toSeries`: the functional φ goes to the series with coefficient φ(x^α) / α! at x^α, where
  α! is the product of the factorials of the exponents. Indeed the coefficient of x^α in
  d/dx_i of this series is φ(x^(α + e_i)) / α!, which is the coefficient of x^α in the series of
  x_i • φ.
* `expSeries y` is e^{yx}, the series with coefficient y^α / α! at x^α.
* `M n y` is the A-submodule of `Dual n` spanned by the functionals whose series is p(x) e^{yx}
  for a polynomial p; the set of these functionals is already a submodule (the question says so,
  and d/dx_i (p e^{yx}) = (d p/d x_i + y_i p) e^{yx}), so the span adds nothing.
* The direct sum is `DirectSum` over the index type `Fin n → ℂ` of the submodules `M n y`
  viewed as A-modules.
-/

namespace OMA.S_mo_293187

/-- The C-dual of the polynomial ring `C[x_0, ..., x_(n-1)]`. -/
abbrev Dual (n : ℕ) : Type := Module.Dual ℂ (MvPolynomial (Fin n) ℂ)

/-- The A-module structure of the dual: `(p • φ) r = φ (p * r)`. -/
noncomputable instance (n : ℕ) : Module (MvPolynomial (Fin n) ℂ) (Dual n) where
  smul p φ := LinearMap.comp (φ : Module.Dual ℂ (MvPolynomial (Fin n) ℂ))
    (LinearMap.mulLeft ℂ p)
  one_smul φ := LinearMap.ext fun r => by
    show φ (1 * r) = φ r
    rw [one_mul]
  mul_smul p q φ := LinearMap.ext fun r => by
    show φ ((p * q) * r) = φ (q * (p * r))
    congr 1
    ring
  smul_zero p := LinearMap.ext fun r => rfl
  smul_add p φ ψ := LinearMap.ext fun r => rfl
  add_smul p q φ := LinearMap.ext fun r => by
    show φ ((p + q) * r) = φ (p * r) + φ (q * r)
    rw [add_mul, map_add]
  zero_smul φ := LinearMap.ext fun r => by
    show φ (0 * r) = 0
    rw [zero_mul, map_zero]

/-- `α!`, the product of the factorials of the exponents of `x^α`. -/
noncomputable def fact {n : ℕ} (α : Fin n →₀ ℕ) : ℂ := ∏ i, ((α i).factorial : ℂ)

/-- The power series of a functional: coefficient `φ(x^α) / α!` at `x^α`. -/
noncomputable def toSeries {n : ℕ} (φ : Dual n) : MvPowerSeries (Fin n) ℂ :=
  fun α => (φ : Module.Dual ℂ (MvPolynomial (Fin n) ℂ)) (MvPolynomial.monomial α 1) / fact α

/-- The series `e^{yx}`: coefficient `y^α / α!` at `x^α`. -/
noncomputable def expSeries {n : ℕ} (y : Fin n → ℂ) : MvPowerSeries (Fin n) ℂ :=
  fun α => (∏ i, y i ^ α i) / fact α

/-- `M_y`: the functionals whose series is `p(x) e^{yx}` for a polynomial `p`. -/
noncomputable def M (n : ℕ) (y : Fin n → ℂ) : Submodule (MvPolynomial (Fin n) ℂ) (Dual n) :=
  Submodule.span (MvPolynomial (Fin n) ℂ)
    {φ | ∃ p : MvPolynomial (Fin n) ℂ, toSeries φ = (p : MvPowerSeries (Fin n) ℂ) * expSeries y}

/-- Is `A^*` isomorphic, as an A-module, to the direct sum of the `M_y` over `y` in `C^n`? -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    Nonempty (Dual n ≃ₗ[MvPolynomial (Fin n) ℂ] DirectSum (Fin n → ℂ) (fun y => ↥(M n y))) := by
  sorry

end OMA.S_mo_293187
