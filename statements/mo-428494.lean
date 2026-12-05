import Mathlib

/-!
# Extrema of the real analytic Eisenstein series

Source: https://mathoverflow.net/questions/428494
Credit: Sudharsan Rajendiran

For `z` in the upper half plane and real `s > 1` let
`E(s, z) = ∑_{(m,n) ≠ (0,0)} y^s / |m z + n|^(2s)` (`y = Im z`), an `SL(2,ℤ)`-invariant function.
The asker's observation O2, supported by numerics, is that for real `s > 1` the only critical
points of `E(s, ·)` in the fundamental domain are `z = i` and `z = e^(πi/3)`, that `z = i` is a
saddle point, and that `z = e^(πi/3)` is the global minimum. Question Q1 asks whether this is
true. We state O2 as the claim.

Formalization conventions:
* `E s` is a function `ℂ → ℝ` given by the `tsum` over `ℤ × ℤ` (summable for `s > 1` and
  `Im z > 0`); only its values on the upper half plane matter.
* By `SL(2,ℤ)`-invariance, the statement about critical points in the fundamental domain is
  stated on the whole upper half plane: every point where the real Fréchet derivative of `E s`
  vanishes is `SL(2,ℤ)`-equivalent to `i` or to `e^(πi/3)`.
* A saddle point is a critical point that is neither a local minimum nor a local maximum.
-/

namespace OMA.S_mo_428494

/-- The real analytic Eisenstein series `E(s, z)`. -/
noncomputable def E (s : ℝ) (z : ℂ) : ℝ :=
  ∑' p : ℤ × ℤ, if p = 0 then 0 else z.im ^ s / ‖(p.1 : ℂ) * z + (p.2 : ℂ)‖ ^ (2 * s)

/-- The point `e^(πi/3)`. -/
noncomputable def rho : ℂ := Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)

/-- `z` is the image of `w` under some element of `SL(2,ℤ)`. -/
def SLEquiv (z w : ℂ) : Prop :=
  ∃ a b c d : ℤ, a * d - b * c = 1 ∧ z = ((a : ℂ) * w + b) / ((c : ℂ) * w + d)

theorem main :
    ∀ s : ℝ, 1 < s →
      (∀ z : ℂ, 0 < z.im → fderiv ℝ (E s) z = 0 →
        SLEquiv z Complex.I ∨ SLEquiv z rho) ∧
      (fderiv ℝ (E s) Complex.I = 0 ∧ ¬ IsLocalMin (E s) Complex.I ∧
        ¬ IsLocalMax (E s) Complex.I) ∧
      (∀ z : ℂ, 0 < z.im → E s rho ≤ E s z) := by
  sorry

end OMA.S_mo_428494
