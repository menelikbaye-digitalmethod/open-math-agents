import Mathlib

/-!
The three-dimensional outgoing Helmholtz resolvent estimate.
Source: https://mathoverflow.net/questions/341476
Credit: @RGerhardt-Pressmind

We use compactly supported smooth test functions, dense in L^(4/3), and the fixed-energy outgoing convolution kernel. Boundedness on this class is equivalent to existence of the bounded extension. The constant is an ordinary finite nonnegative real.
-/
namespace OMA.S_mo_341476

open MeasureTheory
abbrev E := EuclideanSpace ℝ (Fin 3)
def test (f : E → ℂ) := ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f
noncomputable def core (f : E → ℂ) (x y : E) : ℂ :=
  Complex.exp (Complex.I * (‖x-y‖ : ℝ)) / ((4*Real.pi*‖x-y‖:ℝ):ℂ) * f y
noncomputable def damp (n : ℕ) (x y : E) : ℝ := Real.exp ((-‖x-y‖)*(1/((n:ℝ)+1)))
noncomputable def reg (n : ℕ) (f : E → ℂ) (x : E) : ℂ := ∫ y:E, (damp n x y:ℂ)*core f x y
noncomputable def out (f : E → ℂ) (x : E) : ℂ := ∫ y:E, core f x y

theorem main : ∃ K : NNReal, ∀ f : E → ℂ, test f → eLpNorm (out f) 4 volume ≤ K*eLpNorm f (4/3) volume := by
  sorry

end OMA.S_mo_341476
