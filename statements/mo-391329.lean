import Mathlib

/-!
# Fourier transform on the half-integer lattice

Source: https://mathoverflow.net/questions/391329
Credit: @harryxo

The question asks how the transform on the half-integer lattice splits into its integer
and noninteger terms, what happens upon adding $2π$ to the frequency, and over what
interval the inverse Fourier integral is taken.

Formalization notes:
* The index $j : ℤ$ represents the point $j/2$. The indices $2j$ and $2j+1$ represent
  the integer and noninteger half-integer points respectively.
* The angular input from the first coordinate of the question is held fixed. The
  hypothesis of absolute summability makes the sums and their rearrangement well-defined.
* The forward kernel has the negative sign from the question. The inverse kernel has
  the positive sign, with normalized Lebesgue measure over one period of length $4π$.
-/

namespace OMA.S_mo_391329

noncomputable def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

noncomputable def term (f : ℤ → ℂ) (j : ℤ) (θ : ℝ) : ℂ :=
  phase (-(j : ℝ) / 2 * θ) * f j

noncomputable def transform (f : ℤ → ℂ) (θ : ℝ) : ℂ := ∑' j, term f j θ

noncomputable def evenPart (f : ℤ → ℂ) (θ : ℝ) : ℂ := ∑' j : ℤ, term f (2 * j) θ

noncomputable def oddPart (f : ℤ → ℂ) (θ : ℝ) : ℂ := ∑' j : ℤ, term f (2 * j + 1) θ

theorem main : ∀ f : ℤ → ℂ, Summable (fun j => ‖f j‖) →
    (∀ θ, transform f θ = evenPart f θ + oddPart f θ) ∧
    Function.Periodic (transform f) (4 * Real.pi) ∧
    Function.Periodic (evenPart f) (2 * Real.pi) ∧
    (∀ θ, oddPart f (θ + 2 * Real.pi) = -oddPart f θ) ∧
    (∀ m : ℤ, ((4 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ θ in 0..(4 * Real.pi), phase ((m : ℝ) / 2 * θ) * transform f θ) = f m) := by
  sorry

end OMA.S_mo_391329
