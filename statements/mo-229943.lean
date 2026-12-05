import Mathlib

/-!
# Hyperbolic 3-manifold groups acting on the plane

Source: https://mathoverflow.net/questions/229943
Credit: @ArturGajowy

Steven Frankel asks:
"Can the fundamental group of a closed hyperbolic 3-manifold act freely on the plane
by homeomorphisms? Freely and cocompactly? Freely, cocompactly, and preserving
orientation?"

In the comments, the author clarifies that the action is by homeomorphisms and that
cocompactness means every point can be taken into some fixed compact set.

Conventions used in this formalization:
* By the Killing–Hopf theorem, the fundamental group of a closed hyperbolic 3-manifold
  is (up to isomorphism) a subgroup `Γ` of the orthochronous Lorentz group `O⁺(3, 1) ≅ Isom(ℍ³)`
  acting freely, properly discontinuously, and cocompactly on the hyperboloid model `ℍ³`.
  Using the full orthochronous isometry group `O⁺(3, 1)` covers both orientable and
  non-orientable closed hyperbolic 3-manifolds.
* By Kneser's theorem (1926), a homeomorphism of `ℝ²` is orientation-preserving if and
  only if it is isotopic to the identity through homeomorphisms of `ℝ²` (equivalently,
  realized by a level-preserving homeomorphism of `[0, 1] × ℝ²`).
* The three progressively stronger questions in the source (free; free and cocompact;
  free, cocompact, and orientation-preserving) have the conjunction equivalent to the
  strongest affirmative statement, which is stated as `main`.
-/

namespace OMA.S_mo_229943

open scoped unitInterval

/-- The Minkowski bilinear form of signature `(3, 1)` on `ℝ⁴`:
`-x₀y₀ + x₁y₁ + x₂y₂ + x₃y₃`. -/
def minkowskiForm (x y : Fin 4 → ℝ) : ℝ :=
  -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

/-- The hyperboloid model of hyperbolic 3-space `ℍ³`: the upper sheet of the
two-sheeted hyperboloid `{x ∈ ℝ⁴ | ⟨x, x⟩_L = -1 ∧ 0 < x₀}` with the subspace topology. -/
abbrev H3 : Type :=
  {x : Fin 4 → ℝ // minkowskiForm x x = -1 ∧ 0 < x 0}

/-- The orthochronous Lorentz group `O⁺(3, 1) ≅ Isom(ℍ³)` as a subgroup of `GL(4, ℝ)`:
invertible `4 × 4` real matrices preserving the Minkowski form and the upper sheet `ℍ³`. -/
def OrthochronousLorentz : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℝ) where
  carrier :=
    {g | (∀ x y : Fin 4 → ℝ, minkowskiForm (g.val.mulVec x) (g.val.mulVec y) = minkowskiForm x y) ∧
         (∀ x : H3, 0 < g.val.mulVec x.val 0)}
  one_mem' := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · simp [Matrix.one_mulVec]
    · simpa [Matrix.one_mulVec] using x.property.2
  mul_mem' := by
    rintro a b ⟨ha_form, ha_pos⟩ ⟨hb_form, hb_pos⟩
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · rw [Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ha_form, hb_form]
    · let bx : H3 := ⟨b.val.mulVec x.val, ⟨by rw [hb_form, x.property.1], hb_pos x⟩⟩
      simpa only [Units.val_mul, ← Matrix.mulVec_mulVec] using ha_pos bx
  inv_mem' := by
    rintro g ⟨hg_form, hg_pos⟩
    have hinv_form : ∀ x y : Fin 4 → ℝ,
        minkowskiForm (g⁻¹.val.mulVec x) (g⁻¹.val.mulVec y) = minkowskiForm x y := by
      intro x y
      have h := hg_form (g⁻¹.val.mulVec x) (g⁻¹.val.mulVec y)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.one_mulVec, Matrix.one_mulVec] at h
      exact h.symm
    refine ⟨hinv_form, fun x => ?_⟩
    set w : Fin 4 → ℝ := g⁻¹.val.mulVec x.val
    have hw_form : minkowskiForm w w = -1 := by
      rw [hinv_form, x.property.1]
    by_contra hle
    push Not at hle
    have hw_neg : w 0 < 0 := by
      have hsq : w 0 * w 0 = 1 + w 1 * w 1 + w 2 * w 2 + w 3 * w 3 := by
        unfold minkowskiForm at hw_form
        linarith
      have hge1 : 1 ≤ w 0 * w 0 := by
        nlinarith [mul_self_nonneg (w 1), mul_self_nonneg (w 2), mul_self_nonneg (w 3)]
      have hne0 : w 0 ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hge1
        linarith
      exact lt_of_le_of_ne hle hne0
    let negw : H3 :=
      ⟨-w, ⟨by simpa only [minkowskiForm, Pi.neg_apply, neg_mul_neg] using hw_form,
            by simpa using hw_neg⟩⟩
    have hpos := hg_pos negw
    have hgx : g.val.mulVec w = x.val := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    have hneg : g.val.mulVec (-w) 0 = -x.val 0 := by
      rw [Matrix.mulVec_neg, hgx]
      rfl
    change 0 < g.val.mulVec (-w) 0 at hpos
    rw [hneg] at hpos
    linarith [x.property.2]

/-- The action of `O⁺(3, 1)` on hyperbolic 3-space `ℍ³`. -/
def actH3 (g : OrthochronousLorentz) (x : H3) : H3 :=
  ⟨g.val.val.mulVec x.val, ⟨by rw [g.property.1, x.property.1], g.property.2 x⟩⟩

/-- A subgroup `Γ ≤ O⁺(3, 1)` is the fundamental group of a closed hyperbolic 3-manifold
when it acts freely, properly discontinuously, and cocompactly on `ℍ³`. -/
def IsClosedHyperbolic3ManifoldGroup (Γ : Subgroup OrthochronousLorentz) : Prop :=
  (∀ g ∈ Γ, ∀ x : H3, actH3 g x = x → g = 1) ∧
  (∀ K : Set H3, IsCompact K → {g : Γ | ∃ x ∈ K, actH3 g.val x ∈ K}.Finite) ∧
  (∃ K : Set H3, IsCompact K ∧ ∀ x : H3, ∃ g ∈ Γ, actH3 g x ∈ K)

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane : Type := ℝ × ℝ

/-- An action of `Γ` on the plane by homeomorphisms is free if no non-identity element
fixes a point. -/
def IsFreeAction {Γ : Type*} [Group Γ] (ρ : Γ →* (Plane ≃ₜ Plane)) : Prop :=
  ∀ g : Γ, ∀ x : Plane, ρ g x = x → g = 1

/-- An action of `Γ` on the plane is cocompact (in the sense clarified by the author)
if there is a compact set meeting every orbit. -/
def IsCocompactAction {Γ : Type*} [Group Γ] (ρ : Γ →* (Plane ≃ₜ Plane)) : Prop :=
  ∃ K : Set Plane, IsCompact K ∧ ∀ x : Plane, ∃ g : Γ, ρ g x ∈ K

/-- A homeomorphism of `ℝ²` is orientation-preserving iff it is isotopic to the identity
through homeomorphisms of `ℝ²` (Kneser's theorem). -/
def IsOrientationPreserving (h : Plane ≃ₜ Plane) : Prop :=
  ∃ H : (I × Plane) ≃ₜ (I × Plane),
    (∀ t x, (H (t, x)).1 = t) ∧
    (∀ x, (H (0, x)).2 = x) ∧
    (∀ x, (H (1, x)).2 = h x)

/-- An action of `Γ` on `ℝ²` by homeomorphisms is orientation-preserving if every
element acts by an orientation-preserving homeomorphism. -/
def IsOrientationPreservingAction {Γ : Type*} [Group Γ] (ρ : Γ →* (Plane ≃ₜ Plane)) : Prop :=
  ∀ g : Γ, IsOrientationPreserving (ρ g)

/-- Does the fundamental group of some closed hyperbolic 3-manifold act freely,
cocompactly, and orientation-preservingly on the plane by homeomorphisms? -/
theorem main :
    ∃ (Γ : Subgroup OrthochronousLorentz),
      IsClosedHyperbolic3ManifoldGroup Γ ∧
        ∃ ρ : Γ →* (Plane ≃ₜ Plane),
          IsFreeAction ρ ∧ IsCocompactAction ρ ∧ IsOrientationPreservingAction ρ := by
  sorry

end OMA.S_mo_229943
