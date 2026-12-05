import Mathlib

/-! # Discrete Fourier transform for composition of differential operators on a grid
Source: https://mathoverflow.net/questions/344405

On a finite periodic additive grid, a constant-coefficient stencil is diagonal in
Fourier space.  The source equation also permits grid-dependent convection and
diffusion coefficients; those are represented here by a coefficient kernel
`K x a`, and the exact Fourier formula displays the resulting mode coupling.
Finally, common additive forcing cancels from the difference of two updates,
without any translation-invariance assumption.
-/
namespace OMA.S_mo_344405
noncomputable section

variable {G : Type} [Fintype G] [AddCommGroup G]

def dft (χ u : G → ℂ) : ℂ := ∑ x, χ x * u x

def stencil (c u : G → ℂ) : G → ℂ := fun x => ∑ a, c a * u (x + a)

def gridStencil (K : G → G → ℂ) (u : G → ℂ) : G → ℂ :=
  fun x => ∑ a, K x a * u (x + a)

def symbol (c χ : G → ℂ) : ℂ := ∑ a, c a * χ (-a)

theorem main : ∀ (χ : G → ℂ), χ 0 = 1 → (∀ x y, χ (x+y) = χ x * χ y) →
  (∀ c u, dft χ (stencil c u) = symbol c χ * dft χ u) ∧
  (∀ c d u, dft χ (stencil c (stencil d u)) =
    symbol c χ * symbol d χ * dft χ u) ∧
  (∀ (K : G → G → ℂ) u, dft χ (gridStencil K u) =
    ∑ a, ∑ y, χ (y-a) * K (y-a) a * u y) ∧
  (∀ (A : (G → ℂ) → (G → ℂ)) (f u v : G → ℂ),
    dft χ ((A u + f) - (A v + f)) = dft χ (A u - A v)) := by sorry

end
end OMA.S_mo_344405
