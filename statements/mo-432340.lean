import Mathlib

/-!
# MathOverflow 432340: Unitary equivalence of symmetric and homogenous polynomials

Source: https://mathoverflow.net/questions/432340
Credit: @YevhenDiachenko0

The question: for homogeneous polynomials `f, g` of degree `n` in `m` variables over `ℂ`, one wants to
decide whether `f(x) = g(U x)` for some `U ∈ SU(m)`. The asker considers the polynomial invariants of
classical invariant theory (polynomials in the coefficients `α` of the form, not in their conjugates,
invariant under the change of basis `x' = U x`, `U ∈ SU(m)`) and asks: are these polynomial invariants
sufficient to guarantee the equivalence of the two polynomials, or only necessary?
`main` is the claim that they are sufficient (a complete set of invariants).

Conventions. A form is an `MvPolynomial (Fin m) ℂ` that is homogeneous of degree `n`. A polynomial in
the coefficients is an `MvPolynomial (Fin m →₀ ℕ) ℂ` (one variable `α_d` per exponent vector `d`),
evaluated at the coefficients of a form. `subst U g` is `g(U x)`. The post says "symmetric and
homogeneous" and displays the general homogeneous form; we impose homogeneity and also, literally,
symmetry under permuting the variables (`MvPolynomial.IsSymmetric`). The symmetry hypotheses only
weaken the claim, so a refutation of `main` also refutes the claim for all homogeneous forms
(the reading in which "symmetric" refers to symmetric tensors).
-/

namespace OMA.S_mo_432340

open MvPolynomial

/-- Change of variables `x' = U x`: `(subst U g)(x) = g(U x)`, i.e. the variable `x_i` of `g`
is replaced by `∑ j, U i j * x_j`. -/
noncomputable def subst {m : ℕ} (U : Matrix (Fin m) (Fin m) ℂ) (g : MvPolynomial (Fin m) ℂ) :
    MvPolynomial (Fin m) ℂ :=
  bind₁ (fun i => ∑ j, C (U i j) * X j) g

/-- The value at the form `f` of a polynomial `P` in the coefficients `α_d` (one variable of `P`
for every exponent vector `d`). -/
noncomputable def evalCoeffs {m : ℕ} (P : MvPolynomial (Fin m →₀ ℕ) ℂ)
    (f : MvPolynomial (Fin m) ℂ) : ℂ :=
  eval (fun d => coeff d f) P

/-- `P` is a polynomial invariant of forms of degree `n` in `m` variables under `SU(m)`. -/
def IsInvariant (m n : ℕ) (P : MvPolynomial (Fin m →₀ ℕ) ℂ) : Prop :=
  ∀ U ∈ Matrix.specialUnitaryGroup (Fin m) ℂ, ∀ f : MvPolynomial (Fin m) ℂ,
    f.IsHomogeneous n → evalCoeffs P (subst U f) = evalCoeffs P f

theorem main : ∀ (m n : ℕ) (f g : MvPolynomial (Fin m) ℂ),
    f.IsHomogeneous n → g.IsHomogeneous n → f.IsSymmetric → g.IsSymmetric →
    (∀ P, IsInvariant m n P → evalCoeffs P f = evalCoeffs P g) →
    ∃ U ∈ Matrix.specialUnitaryGroup (Fin m) ℂ, f = subst U g := by
  sorry

end OMA.S_mo_432340
