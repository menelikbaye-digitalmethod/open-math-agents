import Mathlib

/-! # John ellipsoids of the two-rebit and two-qubit state bodies (MathOverflow 369287)

Reading taken: the question asks what the John (maximum volume inscribed) ellipsoids of
A and B are, and asks "Might the John ellipsoids and inspheres simply coincide?".
`main` states that they coincide, for both A (real symmetric, 𝕜 = ℝ, dimension 9) and
B (Hermitian, 𝕜 = ℂ, dimension 15).

Conventions.
* The body is the set of positive semidefinite, trace 1 matrices (the closure of the
  positive definite ones, as John's theorem concerns compact convex bodies).
* It lives in the affine hyperplane 1/4 • I + V, where V is the real vector space of
  traceless Hermitian 4 × 4 matrices, with the Hilbert-Schmidt norm.
* An ellipsoid is the image of the Hilbert-Schmidt unit ball of V under
  X ↦ 1/4 • I + C + L X. Its volume is |det L| times the volume of the unit ball,
  so volumes are compared through |det L|.
* The insphere is the ball centred at 1/4 • I of radius 1/√12 = 1/√(4·3).
* "The John ellipsoid is the insphere" means: the insphere lies in the body, no inscribed
  ellipsoid has larger volume, and every inscribed ellipsoid of that volume equals it.
-/

namespace OMA.S_mo_369287

/-- Traceless Hermitian 4 × 4 matrices, as a real vector space. -/
noncomputable def traceless (𝕜 : Type) [RCLike 𝕜] :
    Submodule ℝ (Matrix (Fin 4) (Fin 4) 𝕜) where
  carrier := {X | X.IsHermitian ∧ X.trace = 0}
  zero_mem' := And.intro Matrix.isHermitian_zero (by simp)
  add_mem' := fun {a b} (h : a.IsHermitian ∧ a.trace = 0) (k : b.IsHermitian ∧ b.trace = 0) =>
    And.intro (h.1.add k.1) (by rw [Matrix.trace_add, h.2, k.2, add_zero])
  smul_mem' := fun c X (h : X.IsHermitian ∧ X.trace = 0) =>
    And.intro
      (Matrix.IsHermitian.ext fun i j => by
        rw [Matrix.smul_apply, Matrix.smul_apply, star_smul, star_trivial c, h.1.apply])
      (by rw [Matrix.trace_smul, h.2, smul_zero])

/-- Squared Hilbert-Schmidt norm. -/
noncomputable def hsNormSq {𝕜 : Type} [RCLike 𝕜] (X : Matrix (Fin 4) (Fin 4) 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖X i j‖ ^ 2

/-- Density matrices: Hermitian, positive semidefinite, trace one. -/
def IsState {𝕜 : Type} [RCLike 𝕜] (ρ : Matrix (Fin 4) (Fin 4) 𝕜) : Prop :=
  ρ.IsHermitian ∧ (∀ x : Fin 4 → 𝕜, 0 ≤ RCLike.re (dotProduct (star x) (ρ.mulVec x))) ∧
    ρ.trace = 1

/-- The ellipsoid with centre 1/4 • I + C and shape L. -/
noncomputable def ellipsoid {𝕜 : Type} [RCLike 𝕜] (C : traceless 𝕜)
    (L : traceless 𝕜 →ₗ[ℝ] traceless 𝕜) : Set (Matrix (Fin 4) (Fin 4) 𝕜) :=
  (fun X : traceless 𝕜 => ((1 : ℝ) / 4) • (1 : Matrix (Fin 4) (Fin 4) 𝕜)
      + (C : Matrix (Fin 4) (Fin 4) 𝕜) + (L X : Matrix (Fin 4) (Fin 4) 𝕜)) ''
    {X : traceless 𝕜 | hsNormSq (X : Matrix (Fin 4) (Fin 4) 𝕜) ≤ 1}

/-- Radius of the insphere. -/
noncomputable def inradius : ℝ := (Real.sqrt 12)⁻¹

/-- Shape map of the insphere. -/
noncomputable def ballMap (𝕜 : Type) [RCLike 𝕜] : traceless 𝕜 →ₗ[ℝ] traceless 𝕜 :=
  inradius • LinearMap.id

/-- The John ellipsoid of the body of states is the insphere. -/
def JohnEqInsphere (𝕜 : Type) [RCLike 𝕜] : Prop :=
  (∀ ρ ∈ ellipsoid (0 : traceless 𝕜) (ballMap 𝕜), IsState ρ) ∧
    ∀ (C : traceless 𝕜) (L : traceless 𝕜 →ₗ[ℝ] traceless 𝕜),
      (∀ ρ ∈ ellipsoid C L, IsState ρ) →
        |LinearMap.det L| ≤ |LinearMap.det (ballMap 𝕜)| ∧
        (|LinearMap.det L| = |LinearMap.det (ballMap 𝕜)| →
          ellipsoid C L = ellipsoid (0 : traceless 𝕜) (ballMap 𝕜))

theorem main : JohnEqInsphere ℝ ∧ JohnEqInsphere ℂ := by
  sorry

end OMA.S_mo_369287
