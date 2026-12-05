import Mathlib

/-!
# Fractional reverse spectral-radius Cauchy–Schwarz inequality

Source: https://mathoverflow.net/questions/426220 (Joseph Van Name, CC BY-SA 4.0)

The spectral radii use Mathlib's algebraic spectrum over the complex numbers.
The denominator is required to be positive for the proposed fraction.
-/

open scoped Kronecker

namespace OMA.S_mo_426220

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def phi {n r : ℕ} (A : Fin r → Mat n) : Module.End ℂ (Mat n) :=
  ∑ i, (LinearMap.mulRight ℂ (A i).conjTranspose).comp
    (LinearMap.mulLeft ℂ (A i))

noncomputable def tensorSum {n d r : ℕ} (A : Fin r → Mat n) (X : Fin r → Mat d) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ :=
  ∑ i, A i ⊗ₖ X i

theorem main : ∀ (n d r : ℕ) (A : Fin r → Mat n),
    1 ≤ d → d ≤ n → ¬ IsNilpotent (phi A) →
    ∃ X : Fin r → Mat d,
      0 < (spectralRadius ℂ (phi A)).toReal * (spectralRadius ℂ (phi X)).toReal ∧
      (d : ℝ) / n ≤ (spectralRadius ℂ (tensorSum A X)).toReal ^ 2 /
        ((spectralRadius ℂ (phi A)).toReal * (spectralRadius ℂ (phi X)).toReal) := by
  sorry

end OMA.S_mo_426220
