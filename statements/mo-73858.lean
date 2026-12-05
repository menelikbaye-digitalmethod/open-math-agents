import Mathlib

/-! # Is tensor product flat with respect to the Hitchin connection?
https://mathoverflow.net/questions/73858

We test the universal assertion in the elliptic-curve case, the U(1)
character torus in genus one. In the standard theta trivialization, along
τ = it (t > 0), the level-k automorphy conditions are f(z+1)=f(z) and
f(z+it)=exp(π k t - 2π i k z) f(z). Expanding in exp(2π i n z) gives
`Theta` below. The Hitchin connection in this model is the theta heat
connection ∂τ - (4πik)⁻¹ ∂z², giving the coefficientwise equation
`Horizontal` along this path. Multiplication of sections is convolution
of their Fourier coefficients. A failure along the path for heat-parallel
theta sections disproves the asserted compatibility of the connections.
-/
namespace OMA.S_mo_73858

abbrev Family := ℝ → ℤ → ℂ

def Theta (k : ℕ) (f : Family) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ n : ℤ,
    f t (n + (k : ℤ)) = (Real.exp (-Real.pi * t * (2 * (n : ℝ) + k)) : ℂ) * f t n

def Horizontal (k : ℕ) (f : Family) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ n : ℤ,
    HasDerivAt (fun s : ℝ => f s n)
      ((-(Real.pi * (n : ℝ)^2 / (k : ℝ)) : ℝ) * f t n) t

noncomputable def multiply (f g : Family) : Family := fun t n => ∑' m : ℤ, f t m * g t (n - m)

theorem main : ∀ (a b : ℕ), 0 < a → 0 < b → ∀ f g : Family,
    Theta a f → Horizontal a f → Theta b g → Horizontal b g →
    Horizontal (a + b) (multiply f g) := by sorry
end OMA.S_mo_73858
