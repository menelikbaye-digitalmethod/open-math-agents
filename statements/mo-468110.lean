import Mathlib

/-!
# Solving $\psi_{xxx} + (u(x) - (ik)^3))\psi = 0$ for $x > 0$, $k \in \mathbb C$, and $u(x)$ smooth

Source: https://mathoverflow.net/questions/468110
Credit: @pankajarm

What is stated: the question quotes the claim (Treharne and Fokas) that for x > 0 the ODE
psi''' + (u(x) - (ik)^3) psi = 0 has a solution given by the Volterra integral equation
psi(x,k) = f(x,k) + (1 / (3 k^2)) * int_0^x (sum_{m=0}^{2} alpha^m e^{i alpha^m k (x - xi)} u(xi))
psi(xi,k) d xi, with f(x,k) = e^{i alpha^j k x}, 0 <= j <= 2, alpha = exp(2 pi i / 3), and asks
(first question) how this is derived. `main` is the claim to be derived: for every continuous
real potential u, every complex k different from 0, every j in {0, 1, 2} and every continuous
psi : R -> C that satisfies the integral equation for all x >= 0, the function psi is three
times differentiable at every x > 0 in the sense that its third derivative there satisfies
psi'''(x) + (u(x) - (ik)^3) psi(x) = 0.
Reading choices: psi is a function of the real variable x with k fixed; the integral is the
interval integral from 0 to x; the three-term sum is written out with alpha^0 = 1; u is only
assumed continuous (smoothness and decay at infinity are not needed); psi is taken continuous on
all of R but the integral equation is assumed only for x >= 0, so its values for x < 0 play no
role; derivatives are `deriv` of functions R -> C, and the proof shows they are genuine
derivatives (psi is three times differentiable on x > 0), not junk values; k = 0 is excluded
because of the factor 1 / (3 k^2).
Asks left out: existence and uniqueness of a solution of the Volterra equation, and the second
question (whether the kernel is separable).
How it is settled: proved in the proof file by writing e^{c (x - xi)} = e^{c x} e^{-c xi},
differentiating three times with the fundamental theorem of calculus, and using
1 + alpha + alpha^2 = 0 and alpha^3 = 1 (variation of parameters).
-/

namespace OMA.S_mo_468110

open Complex

/-- The primitive cube root of unity `exp (2 pi i / 3)`. -/
noncomputable def alpha : ℂ := cexp (2 * Real.pi * I / 3)

theorem main :
    ∀ (u : ℝ → ℝ) (k : ℂ) (j : Fin 3) (ψ : ℝ → ℂ),
      Continuous u → k ≠ 0 → Continuous ψ →
      (∀ x : ℝ, 0 ≤ x →
        ψ x = cexp (I * alpha ^ (j : ℕ) * k * x) +
          1 / (3 * k ^ 2) * ∫ ξ in (0 : ℝ)..x,
            (cexp (I * k * (x - ξ)) + alpha * cexp (I * alpha * k * (x - ξ)) +
              alpha ^ 2 * cexp (I * alpha ^ 2 * k * (x - ξ))) * (u ξ : ℂ) * ψ ξ) →
      ∀ x : ℝ, 0 < x →
        deriv (deriv (deriv ψ)) x + ((u x : ℂ) - (I * k) ^ 3) * ψ x = 0 := by sorry

end OMA.S_mo_468110
