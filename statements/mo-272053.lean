import Mathlib

/-! # Maslov canonical operator
Source: https://mathoverflow.net/questions/272053

In a mixed-coordinate chart, the pulled-back test function has support in a
compact subset of the open chart image. The local Jacobian and exponential
phase are multiplied by the test function *before* extension by zero. The
result can be partially Fourier transformed on every fiber. In the Fourier
kernel the integrated momentum pairs with its complementary position coordinate.
-/

namespace OMA.S_mo_272053

open Set MeasureTheory
open scoped ContDiff

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def amplitude {m k : ℕ} (V : Set (E m × E k))
    (J : E m × E k → ℂ) (S : E m × E k → ℝ)
    (φ : E m × E k → ℂ) (h : ℝ) (z : E m × E k) : ℂ := by
  classical
  exact if z ∈ V then J z * Complex.exp (Complex.I * ↑(h * S z)) * φ z else 0

noncomputable def kernel {k : ℕ} (b : E k) (h : ℝ) (p : E k) : ℂ :=
  Complex.exp (Complex.I * ↑(h * ∑ i : Fin k, b i * p i))

theorem main :
    ∀ (m k : ℕ) (V : Set (E m × E k)) (C : Set (E m × E k)),
    IsOpen V → IsCompact C → C ⊆ V →
    ∀ (J : E m × E k → ℂ) (S : E m × E k → ℝ) (φ : E m × E k → ℂ),
    ContDiffOn ℝ ∞ J V → ContDiffOn ℝ ∞ S V → ContDiffOn ℝ ∞ φ V →
    (∀ z ∈ V \ C, φ z = 0) →
    ∀ h : ℝ,
      ContDiff ℝ ∞ (amplitude V J S φ h) ∧
      tsupport (amplitude V J S φ h) ⊆ C ∧
      ∀ (a : E m) (b : E k),
        Integrable (fun p => amplitude V J S φ h (a,p) * kernel b h p) ∧
        (∫ p, amplitude V J S φ h (a,p) * kernel b h p) =
          ∫ p in {p | (a,p) ∈ V},
            J (a,p) * Complex.exp (Complex.I * ↑(h * S (a,p))) * φ (a,p) * kernel b h p := by sorry

end OMA.S_mo_272053
