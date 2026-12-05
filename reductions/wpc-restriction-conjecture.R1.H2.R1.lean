import OMAReductions.R_wpc_restriction_conjecture_R1

-- Credit: @Oceanswave
/-! Reduces `wpc-restriction-conjecture.R1.H2` (Fourier restriction in dimensions `n ≥ 3`) by
normalizing arbitrary `L^∞` functions `g` on the unit sphere to the unit ball `‖g w‖ ≤ 1` a.e.
(handling `eLpNorm g ⊤ σ = 0` separately via a.e. zero integration and scaling nonzero `g` by
`(eLpNorm g ⊤ σ).toReal⁻¹`) and discretizing the operator norm constant to `C : ℕ` (`1 ≤ C`). -/

open MeasureTheory
open scoped ENNReal

namespace OMA.R_wpc_restriction_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 3 ≤ n → ∀ p : ℝ, 2 * (n : ℝ) / (n - 1) < p → ∃ C : ℕ, 1 ≤ C ∧
    ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
      AEStronglyMeasurable g ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
      (∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val), ‖g w‖ ≤ 1) →
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)) →
  (∀ n : ℕ, 3 ≤ n → ∀ p : ℝ, 2 * (n : ℝ) / (n - 1) < p → ∃ C : ℝ, 0 < C ∧
    ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
    MemLp g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
    eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))
      (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal C *
      eLpNorm g ⊤ ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ p : ℝ, 2 * (n : ℝ) / (n - 1) < p → ∃ C : ℕ, 1 ≤ C ∧
    ∀ g : EuclideanSpace ℝ (Fin n) → ℂ,
      AEStronglyMeasurable g ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) →
      (∀ᵐ w ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val), ‖g w‖ ≤ 1) →
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) => ∫ w, Complex.exp (Complex.I * ((inner ℝ x w : ℝ) : ℂ)) * g w
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)

theorem main : H1 → H2 → OMA.R_wpc_restriction_conjecture_R1.H2 := fun h1 h2 => h1 h2

end OMA.R_wpc_restriction_conjecture_R1_H2_R1
