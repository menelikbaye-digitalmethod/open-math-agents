import Mathlib

/-!
# Linearization stability: the level set of a `C¹` map with surjective derivative and split kernel

Source: https://mathoverflow.net/questions/434956

The question quotes a theorem of Fischer and Marsden (1975, Linearization stability of nonlinear
PDEs): if `Φ : X → Y` is a `C¹` map of Banach manifolds, `x₀ ∈ X`, `Φ(x₀) = y₀`, and `TΦ(x₀)` is
surjective with split kernel, then the equation `Φ(x) = y₀` is linearization stable about `x₀`.
The asker wants one sentence of the proof explained, in the Banach space version of the implicit
function theorem:

> From the implicit function theorem, the set `Φ⁻¹(y₀)` is a `C¹` submanifold near `x₀` with
> tangent space the kernel of `TΦ(x₀)`.

`main` is this sentence, for Banach spaces: it is the affirmative claim, under exactly the
hypotheses of the quoted theorem (nothing added, nothing dropped).
For real Banach spaces `E`, `F`, a `C¹` map `f : E → F` and a point `a : E` such that `f'(a)` is
surjective with split kernel, the level set `f ⁻¹' {f a}`

1. is a `C¹` submanifold of `E` near `a` whose tangent space at `a` is `ker f'(a)`
   (`IsC1SubmanifoldNear`, defined through a straightening chart), and
2. has, as its set of tangent vectors at `a` in the sense of curves (the sense used in the proof
   quoted in the question: a curve `x(λ)` in `Φ⁻¹(y₀)` tangent to `h`), exactly `ker f'(a)`
   (`curveVelocities`).

For a submanifold the two descriptions of the tangent space agree; both are asserted, so that
the statement holds for either reading of the words tangent space.

## Conventions and reading choices

* The question asks for the Banach space version, so the Banach manifolds `X`, `Y` are replaced by
  real Banach spaces `E`, `F` (`NormedAddCommGroup`, `NormedSpace ℝ`, `CompleteSpace`), in
  arbitrary universes. `Φ` is `f`, `x₀` is `a`, `y₀` is `f a`, and `TΦ(x₀)` is `fderiv ℝ f a`.
* `Φ` is `C¹` on all of `E`, as in the quoted theorem: `ContDiff ℝ 1 f`.
* Surjective with splitting kernel: `Function.Surjective (fderiv ℝ f a)` and the kernel
  `LinearMap.ker (fderiv ℝ f a)` is `ClosedComplemented`, i.e. there is a continuous linear
  projection of `E` onto it (the kernel is closed, and has a closed complementary subspace).
* `IsC1SubmanifoldNear S a T` is the usual definition of a `C¹` submanifold (here of the Banach
  manifold `E`, with its identity chart) at the point `a ∈ S`, together with its tangent space `T`
  at `a`: there are an open set `U ∋ a`, a splitting subspace `E₁` of `E` and a `C¹`
  diffeomorphism `φ` from `U` onto an open subset of `E` (an `OpenPartialHomeomorph E E` with
  `φ` of class `C¹` on its source and `φ.symm` of class `C¹` on its target) such that
  `S ∩ U = {x ∈ U | φ x ∈ E₁}`, i.e. `φ` maps `S ∩ U` onto `E₁ ∩ φ(U)`. The tangent space of `S`
  at `a` is then `(dφ(a))⁻¹ (E₁)`. Near means: the straightening takes place on the open
  neighbourhood `U` of `a`.
* `curveVelocities S a` is the set of all `v` for which there are `ε > 0` and a `C¹` curve
  `γ : (-ε, ε) → E` with values in `S`, `γ 0 = a` and `γ'(0) = v` (`HasDerivAt`, so there is no
  junk value for a curve that is not differentiable).
* There are no junk values in `main`: `f` is `C¹`, so `fderiv ℝ f a` is the genuine derivative.
* Linearization stability itself, and the Banach manifold setting of the quoted theorem, are not
  part of the sentence the question asks about; they are not formalized (the question asks for
  the Banach space version of the implicit function theorem).
-/

namespace OMA.S_mo_434956

universe u v

/-- `S ⊆ E` is a `C¹` submanifold of the Banach space `E` near the point `a ∈ S`, and `T` is its
tangent space at `a`.  This is the standard definition through a straightening chart: there are
an open partial homeomorphism `φ` of `E` with `a` in its (open) source `U`, `C¹` on `U` with
`C¹` inverse on `φ.target`, and a closed subspace `E₁` with a closed complement (that is,
`E₁.ClosedComplemented`), such that `φ` maps `S ∩ U` onto `E₁ ∩ φ.target`, i.e. a point `x` of
`U` lies in `S` iff `φ x ∈ E₁`.  The tangent space of `S` at `a` is `(dφ(a))⁻¹ (E₁)`. -/
def IsC1SubmanifoldNear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (a : E) (T : Submodule ℝ E) : Prop :=
  a ∈ S ∧ ∃ (φ : OpenPartialHomeomorph E E) (E₁ : Submodule ℝ E),
    a ∈ φ.source ∧ ContDiffOn ℝ 1 φ φ.source ∧ ContDiffOn ℝ 1 φ.symm φ.target ∧
    E₁.ClosedComplemented ∧ (∀ x ∈ φ.source, x ∈ S ↔ φ x ∈ E₁) ∧
    (T : Set E) = fderiv ℝ φ a ⁻¹' (E₁ : Set E)

/-- The tangent vectors at `a` of `S ⊆ E` in the sense of curves: the set of all velocities `γ'(0)`
of `C¹` curves `γ : (-ε, ε) → E` with `γ 0 = a` and `γ t ∈ S` for all `t ∈ (-ε, ε)`. -/
def curveVelocities {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (a : E) : Set E :=
  {v | ∃ (ε : ℝ) (γ : ℝ → E), 0 < ε ∧ ContDiffOn ℝ 1 γ (Set.Ioo (-ε) ε) ∧
    (∀ t ∈ Set.Ioo (-ε) ε, γ t ∈ S) ∧ γ 0 = a ∧ HasDerivAt γ v 0}

/-- Let `f : E → F` be a `C¹` map of real Banach spaces and `a : E` a point at which `f'(a)` is
surjective with split (closed complemented) kernel.  Then the level set `f ⁻¹' {f a}` is a `C¹`
submanifold of `E` near `a` with tangent space `ker f'(a)` at `a`, and `ker f'(a)` is exactly the
set of velocities at `a` of `C¹` curves in the level set. -/
theorem main : ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → F) (a : E), ContDiff ℝ 1 f →
    Function.Surjective (fderiv ℝ f a) →
    (LinearMap.ker (fderiv ℝ f a : E →ₗ[ℝ] F)).ClosedComplemented →
    IsC1SubmanifoldNear (f ⁻¹' {f a}) a (LinearMap.ker (fderiv ℝ f a : E →ₗ[ℝ] F)) ∧
      curveVelocities (f ⁻¹' {f a}) a = ↑(LinearMap.ker (fderiv ℝ f a : E →ₗ[ℝ] F)) := by
  sorry

end OMA.S_mo_434956
