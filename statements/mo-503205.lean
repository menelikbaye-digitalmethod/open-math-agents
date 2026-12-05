import Mathlib

/-!
# Adjoint space of a compact irreducible symmetric space

Source: https://mathoverflow.net/questions/503205 (emiliocba, 28 October 2025)
Credit: @sobrien032

Question 2: Does equality hold in \eqref{503205_star}?
Question 3: Is it true that $\widetilde\theta(z)=z^{-1}$ for all $z\in Z$?

`main` states the affirmative answers to Questions 2 and 3 as a conjunction.

Conventions:
* The range is the explicit opening hypotheses of the question, namely effective orthogonal
  symmetric Lie algebras of compact type and their simply connected Lie groups. This includes
  the irreducible case highlighted in the title and note.
* `L` is the finite-dimensional real Lie algebra, `θ` is its involutive Lie automorphism and
  `U` is a simply connected, finite-dimensional real Lie group without boundary. It is
  Hausdorff and second countable. The finite-dimensional Lie-theoretic data are taken in
  Lean's base universe. Smooth means C-infinity. The group automorphism `φ` represents `θ̃`.
* Compact type means that the Killing form is negative definite, the standard criterion for
  a real Lie algebra to be compact semisimple. Its negative gives an invariant positive definite
  form preserved by `θ`, so the pair is orthogonal. The ideal hypothesis expresses exactly
  that the fixed Lie subalgebra contains no nonzero Lie ideal of `L`.
* `LieAlgebraIdentification` identifies `L` with the tangent space at the identity, represented
  in Mathlib's model-space coordinates. The Lie bracket is the derivative at the identity of
  the adjoint action, where the adjoint action of `g` is the differential at the identity of
  conjugation by `g`. The identification also expresses `dθ̃ = θ`.
* The fixed points of `φ` are `K`. Mathlib's `Subgroup.center U` is `Z`. The set
  `centralCosets φ` is the union of left cosets `zK` over `z ∈ Z`, and `kZ φ` is `K_Z`.
* Question 1 is omitted because it asks for a bibliographic reference. The covering property
  of the adjoint-space quotient is part of the source's setup.
-/

namespace OMA.S_mo_503205

open scoped Manifold ContDiff

/-- A tangent Lie algebra identification that intertwines the two involutions. -/
structure LieAlgebraIdentification
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {U : Type*} [Group U] [TopologicalSpace U] [ChartedSpace H U]
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (φ : U ≃* U) where
  tangent : L ≃ₗ[ℝ] E
  bracket : ∀ x y : L, tangent ⁅x, y⁆ =
    mfderiv I 𝓘(ℝ, E) (fun g : U => mfderiv I I (MulAut.conj g) 1 (tangent y)) 1 (tangent x)
  involution : ∀ x : L, mfderiv I I φ 1 (tangent x) = tangent (θ x)

/-- The union of the left translates of the fixed-point set by central elements. -/
def centralCosets {U : Type*} [Group U] (φ : U ≃* U) : Set U :=
  {u | ∃ z ∈ Subgroup.center U, ∃ k ∈ Function.fixedPoints φ, u = z * k}

/-- The subgroup defining the adjoint space, viewed as a set. -/
def kZ {U : Type*} [Group U] (φ : U ≃* U) : Set U :=
  {u | u⁻¹ * φ u ∈ Subgroup.center U}

/-- The fixed-point Lie subalgebra contains no nonzero ideal of the ambient Lie algebra. -/
def Effective {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) : Prop :=
  ∀ J : LieIdeal ℝ L, (∀ x ∈ J, θ x = x) → J = ⊥

/-- The two proposed identities for the adjoint space of a compact-type symmetric pair. -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (H : Type) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
      (U : Type) [Group U] [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
      [ChartedSpace H U] [LieGroup I ∞ U] [SimplyConnectedSpace U]
      (L : Type) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
      (θ : L ≃ₗ⁅ℝ⁆ L) (φ : U ≃* U),
      Function.Involutive θ → (∀ x : L, x ≠ 0 → killingForm ℝ L x x < 0) →
      Effective θ → Function.Involutive φ → ContMDiff I I ∞ φ →
      Nonempty (LieAlgebraIdentification I θ φ) →
      centralCosets φ = kZ φ ∧ (∀ z ∈ Subgroup.center U, φ z = z⁻¹) := by
  sorry

end OMA.S_mo_503205
