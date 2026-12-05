import Mathlib

/-!
Title: Chain rule for fractional derivative defined via Fourier transform
Source: https://mathoverflow.net/questions/142570

A Fourier multiplier of order one half has multiplier m(ξ) satisfying
m(ξ)^2 = iξ.  The usual pointwise chain rule would already fail on
complex exponentials: squaring an exponential doubles its frequency,
whereas the ordinary chain rule would multiply the multiplier by two.
-/
namespace OMA.S_mo_142570

theorem main :
    ¬ ∃ (D : (ℝ → ℂ) → ℝ → ℂ) (m : ℝ → ℂ),
      (∀ ξ : ℝ, (m ξ) ^ 2 = Complex.I * (ξ : ℂ)) ∧
      (∀ (ξ x : ℝ),
        D (fun t => Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ))) x =
          m ξ * Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ))) ∧
      D (fun t => (Complex.exp (Complex.I * (t : ℂ))) ^ 2) 0 =
        2 * Complex.exp (Complex.I * (0 : ℂ)) *
          D (fun t => Complex.exp (Complex.I * (t : ℂ))) 0 := by
  sorry

end OMA.S_mo_142570
