import Mathlib

/-!
# Spectrum of multiplicative morphisms

Source: https://mathoverflow.net/questions/348805

Given a continuous map `T : [0, 1] → [0, 1]` that is neither surjective nor injective, consider
the bounded linear composition operator `Φ : C([0, 1], ℂ) →L[ℂ] C([0, 1], ℂ)` defined by
`Φ f = f ∘ T`. Does there exist such a `T` for which the distance between the peripheral
spectrum `σ_ph(Φ)` and the remainder of the spectrum `σ(Φ) \ σ_ph(Φ)` satisfies
`0 < dist(σ_ph(Φ), σ(Φ) \ σ_ph(Φ)) < 1`?
-/

namespace OMA.S_mo_348805

open scoped NNReal ENNReal

/-- The unit interval `[0, 1]` as a compact subtype of `ℝ`. -/
abbrev I : Type := Set.Icc (0 : ℝ) 1

/-- The composition (Koopman) operator `f ↦ f ∘ T` on `C([0, 1], ℂ)`. -/
noncomputable def koopmanOp (T : C(I, I)) : C(I, ℂ) →L[ℂ] C(I, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.comp T
      map_add' := fun _ _ => by ext _; rfl
      map_smul' := fun _ _ => by ext _; rfl }
    1
    (fun f => by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      exact ContinuousMap.norm_coe_le_norm f (T x))

/-- The peripheral spectrum of a bounded operator on a complex Banach space: the points of the
spectrum whose modulus equals the spectral radius. -/
noncomputable def peripheralSpectrum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) : Set ℂ :=
  {z ∈ spectrum ℂ A | (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ A}

/-- The infimal Euclidean distance between two subsets of `ℂ` (defaulting to `0` if empty). -/
noncomputable def setDist (A B : Set ℂ) : ℝ :=
  sInf {d : ℝ | ∃ a ∈ A, ∃ b ∈ B, d = dist a b}

/-- Existence of a non-surjective, non-injective continuous self-map `T : [0, 1] → [0, 1]` whose
composition operator has `0 < dist(σ_ph(Φ), σ(Φ) \ σ_ph(Φ)) < 1`. -/
theorem main :
    ∃ T : C(I, I),
      ¬ Function.Surjective T ∧
      ¬ Function.Injective T ∧
      0 < setDist (peripheralSpectrum (koopmanOp T))
            (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) ∧
      setDist (peripheralSpectrum (koopmanOp T))
            (spectrum ℂ (koopmanOp T) \ peripheralSpectrum (koopmanOp T)) < 1 := by
  sorry

end OMA.S_mo_348805
