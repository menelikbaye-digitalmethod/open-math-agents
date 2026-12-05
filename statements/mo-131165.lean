import Mathlib

/-!
# An integral with Gamma functions (Part 2)
[Source](https://mathoverflow.net/questions/131165)

Generalization of the massless 1-loop integral
`∫ d^d q / (‖q‖^{ν₁} ‖q ± k₁‖^{ν₂} ‖q ± k₂‖^{ν₃})`
to an arbitrary number `n` of factors via Schwinger parameterization, together with
the exact sign-symmetry and strict sign-asymmetry of the 3-factor integral.
-/

namespace OMA.S_mo_131165

open MeasureTheory Set

/-- The general `n`-factor denominator integral over `ℝ^d` as a Lebesgue integral in `ℝ≥0∞`. -/
noncomputable def multiFactorIntegral {d n : ℕ} (ν : Fin n → ℝ)
    (k : Fin n → EuclideanSpace ℝ (Fin d)) : ENNReal :=
  ∫⁻ q : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (∏ i : Fin n, ‖q - k i‖ ^ (-(ν i)))

/-- The `3`-factor integral with signs `s₁, s₂ ∈ {±1}` as in the MathOverflow question. -/
noncomputable def threeFactorIntegral {d : ℕ} (ν₁ ν₂ ν₃ : ℝ)
    (k₁ k₂ : EuclideanSpace ℝ (Fin d)) (s₁ s₂ : ℝ) : ENNReal :=
  ∫⁻ q : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (‖q‖ ^ (-ν₁) * ‖q + s₁ • k₁‖ ^ (-ν₂) * ‖q + s₂ • k₂‖ ^ (-ν₃))

theorem main :
    (∀ (d n : ℕ), 0 < d → 0 < n →
      ∀ (ν : Fin n → ℝ), (∀ i, 0 < ν i) →
      ∀ (k : Fin n → EuclideanSpace ℝ (Fin d)),
        multiFactorIntegral ν k =
          ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2) / ∏ i : Fin n, Real.Gamma (ν i / 2)) *
          ∫⁻ t : Fin n → ℝ in Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)),
            ENNReal.ofReal (
              (∏ i : Fin n, t i ^ (ν i / 2 - 1)) *
              (∑ i : Fin n, t i) ^ (-(d : ℝ) / 2) *
              Real.exp (-(∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) /
                (2 * ∑ i : Fin n, t i)))) ∧
    (∀ (d : ℕ) (ν₁ ν₂ ν₃ : ℝ) (k₁ k₂ : EuclideanSpace ℝ (Fin d)),
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 1 =
        threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ (-1) (-1) ∧
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 (-1) =
        threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ (-1) 1) ∧
    (∃ (d : ℕ) (_ : 0 < d) (ν₁ ν₂ ν₃ : ℝ) (_ : 0 < ν₁) (_ : 0 < ν₂) (_ : 0 < ν₃)
      (k₁ k₂ : EuclideanSpace ℝ (Fin d)),
      k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₁ ≠ k₂ ∧ k₁ ≠ -k₂ ∧
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 (-1) <
        threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 1 ∧
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 1 ≠ ⊤) := by
  sorry

end OMA.S_mo_131165
