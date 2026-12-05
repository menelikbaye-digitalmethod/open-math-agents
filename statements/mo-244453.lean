import Mathlib

/-!
Source: https://mathoverflow.net/questions/244453
Credit: @joaonevess

Is there a symplectic structure on M₂ₙ(ℝ), not necessarily with constant
coefficients, such that the space of smooth invariant functions, those
smooth functions f: M₂ₙ(ℝ) → ℝ with f(AB) = f(BA) for all A,B ∈ M₂ₙ(ℝ),
would be closed under the Poisson bracket?

The posted answer proposes a coisotropic construction. The disproof here
uses an obstruction at the zero matrix. For trace and the trace of the
square, bracket invariance forces the trace Hamiltonian at zero to be
scalar. Alternation makes it traceless, contradicting nondegeneracy.

Mat n comprises all real square matrices of size 2n, with n positive.
A symplectic form is a smooth field of alternating bilinear forms,
nondegenerate at each matrix. The field flat sends a tangent vector to
its contraction with the form. Bijectivity of this map expresses
nondegeneracy in finite dimension. The cyclic first-derivative condition
is the vanishing of the exterior derivative. Its inverse takes the
differential of g to its Hamiltonian vector, and the bracket evaluates
the differential of f on that vector. Invariant requires smoothness and
the exact stated AB/BA equality.
-/

namespace OMA.S_mo_244453

open scoped Matrix.Norms.Operator ContDiff

abbrev Mat (n : ℕ) := Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ

abbrev BoundedMap (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

abbrev BoundedEquiv (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E ≃L[ℝ] F

structure SymplecticForm (n : ℕ) where
  flat : Mat n → BoundedMap (Mat n) (BoundedMap (Mat n) ℝ)
  smooth : ContDiff ℝ ∞ flat
  alternating : ∀ A v, flat A v v = 0
  nondegenerate : ∀ A, Function.Bijective (flat A)
  closed : ∀ A x y z,
    fderiv ℝ flat A x y z + fderiv ℝ flat A y z x + fderiv ℝ flat A z x y = 0

noncomputable def SymplecticForm.equiv {n : ℕ} (form : SymplecticForm n) (A : Mat n) :
    BoundedEquiv (Mat n) (BoundedMap (Mat n) ℝ) :=
  ContinuousLinearEquiv.ofBijective (form.flat A)
    (LinearMap.ker_eq_bot.mpr (form.nondegenerate A).1)
    (LinearMap.range_eq_top.mpr (form.nondegenerate A).2)

noncomputable def poissonBracket {n : ℕ} (form : SymplecticForm n) (f g : Mat n → ℝ) :
    Mat n → ℝ :=
  fun A => fderiv ℝ f A ((form.equiv A).symm (fderiv ℝ g A))

def Invariant {n : ℕ} (f : Mat n → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ A B, f (A * B) = f (B * A)

theorem main :
    ∀ n : ℕ, 0 < n → ∃ form : SymplecticForm n,
      ∀ f g : Mat n → ℝ, Invariant f → Invariant g → Invariant (poissonBracket form f g) := by
  sorry

end OMA.S_mo_244453
