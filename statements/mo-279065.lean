import Mathlib

/-!
Source: https://mathoverflow.net/questions/279065
Credit: @joaonevess

The question asks:
In a quantum-information-theoretic context, I've encountered the problem
of integrating over $r \in [0,1]$, the function
$$r^{2d-1} \, {}_2F_1(-d/2,d/2;(d+2)/2;r^2)
  (1-\varepsilon^2 r^2)^{d/2},$$
where the parameters $d \geq 1$ and $0<\varepsilon<1$.

The sole posted answer supplies the displayed Gamma and regularized
hypergeometric formula by integration by parts. The theorem gives that
formula throughout the stated parameter range. The third Gauss
parameter is (d+2)/2 from the requested integrand. The question's
motivating endpoint displays instead print 1+2/d.

The variable d is real, with even and odd integer d among its special
values. Powers with real exponents use Real.rpow, squares of real
arguments use natural powers, and integration is the interval Lebesgue
integral. The Gauss function is Mathlib's ordinary hypergeometric
function. The regularized three-upper, two-lower series uses the
rising Pochhammer factors and Gamma of each shifted lower parameter
in the denominator.

At d = 4, exact rational evaluation of the terminating series gave
1/30 − (31/630) ε² + (13/672) ε⁴, matching the example in the question.
-/

namespace OMA.S_mo_279065

open MeasureTheory

noncomputable def regThree (a b c d e z : ℝ) : ℝ :=
  ∑' n : ℕ, (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
    (ascPochhammer ℝ n).eval c / ((n.factorial : ℝ) * Real.Gamma (d + n) * Real.Gamma (e + n)) *
      z ^ n

theorem main : ∀ d ε : ℝ, 1 ≤ d → 0 < ε → ε < 1 →
    let a := d / 2
    (∫ r in (0 : ℝ)..1, r ^ (2 * d - 1) * ₂F₁ (-a) a ((d + 2) / 2) (r ^ (2 : ℕ)) *
      (1 - ε ^ (2 : ℕ) * r ^ (2 : ℕ)) ^ a) =
    -(Real.Gamma (a + 1) ^ 2 * Real.Gamma d *
      (Real.Gamma (d + 1) ^ 2 * regThree (-a) a d (a + 1) (3 * d / 2 + 1) (ε ^ (2 : ℕ)) -
        2 * ₂F₁ (-a) a ((d + 2) / 2) (ε ^ (2 : ℕ)))) / (2 * Real.Gamma (d + 1) ^ 2) := by
  sorry

end OMA.S_mo_279065

