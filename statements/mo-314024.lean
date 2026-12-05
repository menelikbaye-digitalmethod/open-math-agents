import Mathlib

/-!
# Legendre transform on signed measure space

Source: https://mathoverflow.net/questions/314024 (28 October 2018).

The question asks, for an open set `X ⊆ ℝ^n` and the space `M(X)` of finite signed Borel
measures on `X`, with a lower-semicontinuous convex functional `L` on `M(X)`:
(1) What is the dual space `E*` of `M(X)`?
(2) Does the Legendre–Fenchel biconjugation identity
    `L(p) = sup_{f ∈ E*} (⟨f, p⟩ - L*(f))`
    hold, where `L*(f) = sup_{p ∈ M(X)} (⟨p, f⟩ - L(p))`?

Part (1) is an open-ended descriptive question (under the canonical total variation norm, `E*` is
the continuous dual Banach space `StrongDual ℝ M(X)`, an abstract M-space strictly larger than
bounded Borel functions; under the weak-* topology on Radon measures, the dual is `C₀(X)`).

This file formalizes the precise mathematical question in part (2) for `M(X)` equipped with its
canonical total variation Banach space norm `‖p‖ = |p|(X)` and its continuous dual
`E* = StrongDual ℝ M(X)`. To accommodate both finite-valued (`M(X) → ℝ`) and extended-real-valued
(`M(X) → (-∞, +∞]`) convex functionals—and because `L*` naturally takes values in `[-∞, +∞]`—we
state the identity for any `L : M(X) → EReal` that never takes the value `-∞` (`⊥`), is
lower-semicontinuous in the total variation topology, and is convex.
-/

namespace OMA.S_mo_314024

open MeasureTheory

/-- The space of finite signed measures on a measurable space `X`, equipped with the total
variation norm `‖p‖ = |p|(X)`. -/
def SignedMeasureTV (X : Type*) [MeasurableSpace X] : Type _ :=
  SignedMeasure X

/-- Underlying `SignedMeasure` of an element of `SignedMeasureTV X`. -/
def SignedMeasureTV.toSignedMeasure {X : Type*} [MeasurableSpace X]
    (p : SignedMeasureTV X) : SignedMeasure X := p

noncomputable instance {X : Type*} [MeasurableSpace X] : AddCommGroup (SignedMeasureTV X) :=
  inferInstanceAs (AddCommGroup (SignedMeasure X))

noncomputable instance {X : Type*} [MeasurableSpace X] : Module ℝ (SignedMeasureTV X) :=
  inferInstanceAs (Module ℝ (SignedMeasure X))

noncomputable instance {X : Type*} [MeasurableSpace X] : Norm (SignedMeasureTV X) where
  norm p := p.toSignedMeasure.totalVariation.real Set.univ

noncomputable instance {X : Type*} [MeasurableSpace X] :
    NormedAddCommGroup (SignedMeasureTV X) :=
  NormedAddCommGroup.ofCore (𝕜 := ℝ) {
    norm_nonneg := fun _ => measureReal_nonneg
    norm_smul := fun c p => by
      let p' : SignedMeasure X := p.toSignedMeasure
      change (c • p').totalVariation.real Set.univ = ‖c‖ * p'.totalVariation.real Set.univ
      rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
        VectorMeasure.variation_smul, Measure.real, Measure.smul_apply,
        Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul, ENNReal.coe_toReal,
        coe_nnnorm, Measure.real]
    norm_triangle := fun p q => by
      let p' : SignedMeasure X := p.toSignedMeasure
      let q' : SignedMeasure X := q.toSignedMeasure
      change (p' + q').totalVariation.real Set.univ ≤
        p'.totalVariation.real Set.univ + q'.totalVariation.real Set.univ
      rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
        SignedMeasure.totalVariation_eq_variation]
      have hle : (p' + q').variation Set.univ ≤ p'.variation Set.univ + q'.variation Set.univ :=
        VectorMeasure.variation_add_le Set.univ
      have hp : p'.variation Set.univ ≠ ⊤ := by
        rw [← SignedMeasure.totalVariation_eq_variation]; exact measure_ne_top _ _
      have hq : q'.variation Set.univ ≠ ⊤ := by
        rw [← SignedMeasure.totalVariation_eq_variation]; exact measure_ne_top _ _
      rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_add hp hq]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp, hq⟩) hle
    norm_eq_zero_iff := fun p => by
      let p' : SignedMeasure X := p.toSignedMeasure
      change p'.totalVariation.real Set.univ = 0 ↔ p' = 0
      constructor
      · intro h
        have htv : p'.totalVariation Set.univ = 0 := by
          rw [Measure.real, ENNReal.toReal_eq_zero_iff] at h
          exact h.resolve_right (measure_ne_top _ _)
        ext s hs
        have hs0 : p'.totalVariation s = 0 :=
          le_antisymm ((measure_mono (Set.subset_univ s)).trans_eq htv) zero_le
        exact SignedMeasure.null_of_totalVariation_zero _ hs0
      · intro h
        rw [h, SignedMeasure.totalVariation_zero, Measure.real, Measure.coe_zero,
          Pi.zero_apply, ENNReal.toReal_zero]
  }

noncomputable instance {X : Type*} [MeasurableSpace X] :
    NormedSpace ℝ (SignedMeasureTV X) where
  norm_smul_le c p := by
    let p' : SignedMeasure X := p.toSignedMeasure
    change (c • p').totalVariation.real Set.univ ≤ ‖c‖ * p'.totalVariation.real Set.univ
    rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
      VectorMeasure.variation_smul, Measure.real, Measure.smul_apply,
      Measure.nnreal_smul_coe_apply, ENNReal.toReal_mul, ENNReal.coe_toReal,
      coe_nnnorm, Measure.real]

/-- The Legendre–Fenchel conjugate `L*(f) = sup_{p ∈ M(X)} (⟨f, p⟩ - L(p))` on the continuous
dual `StrongDual ℝ (SignedMeasureTV X)`. -/
noncomputable def legendre {X : Type*} [MeasurableSpace X]
    (L : SignedMeasureTV X → EReal) (f : StrongDual ℝ (SignedMeasureTV X)) : EReal :=
  ⨆ p : SignedMeasureTV X, (f p : EReal) - L p

/-- For any open set `X ⊆ ℝ^n` and any lower-semicontinuous convex functional
`L : M(X) → (-∞, +∞]` on the Banach space `M(X)` of finite signed Borel measures on `X`
(equipped with the total variation norm), the Fenchel–Moreau biconjugation identity holds:
`L(p) = sup_{f ∈ M(X)*} (⟨f, p⟩ - L*(f))`. -/
theorem main :
    ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))), IsOpen X →
      ∀ (L : SignedMeasureTV X → EReal),
        (∀ p, L p ≠ ⊥) →
        LowerSemicontinuous L →
        (∀ p q : SignedMeasureTV X, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
          L (a • p + b • q) ≤ (a : EReal) * L p + (b : EReal) * L q) →
        ∀ p : SignedMeasureTV X,
          L p = ⨆ f : StrongDual ℝ (SignedMeasureTV X), (f p : EReal) - legendre L f := by
  sorry

end OMA.S_mo_314024
