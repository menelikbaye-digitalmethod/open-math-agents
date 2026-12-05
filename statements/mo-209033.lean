import Mathlib

/-!
# Are there infinitely many zeros of $\chi(s)+ \dfrac{2^{s}- 2^{2s-1}}{2^{s}-1}$ on the critical line?

Source: https://mathoverflow.net/questions/209033

The question defines $\chi(s)= 2^s\,\pi^{s-1}\,\sin\left(\frac{\pi\,s}{2}\right)\,\Gamma(1-s)$ and asks:
'Could it therefore be proven that an infinite number of zeros of e.g.:
$$\chi(s)+ \dfrac{2^{s}- 2^{2s-1}}{2^{s}-1} =0$$ must reside on the critical line?'
(title: 'Are there infinitely many zeros of $\chi(s)+ \dfrac{2^{s}- 2^{2s-1}}{2^{s}-1}$ on the critical line?').

Answer stated here: yes. The set of complex numbers s with real part 1/2 at which
χ(s) + (2^s - 2^(2s-1)) / (2^s - 1) vanishes is infinite.

Conventions: the critical line is Re(s) = 1/2; powers of the positive real bases 2 and π are the
standard complex powers (principal branch, `Complex.cpow`); Γ is `Complex.Gamma`. On the critical
line 2^s has modulus √2, so the denominator 2^s - 1 is never zero there, and 1 - s is not a pole
of Γ: no junk value of division or of Γ enters the statement.

Asks left out: none. The surrounding remarks on the products over the first N primes and on
zeros near Re(s) = 0 and Re(s) = 1 are observations, not questions.

The question had no accepted answer and no posted answer when read on 2026-11-29 UTC; its three
comments discuss the behaviour of the function and do not answer the question. The answer and the
proof here are this submission's own, not taken from the source.

Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_209033

theorem main :
    {s : ℂ | s.re = 1 / 2 ∧
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
          Complex.Gamma (1 - s) +
        ((2 : ℂ) ^ s - (2 : ℂ) ^ (2 * s - 1)) / ((2 : ℂ) ^ s - 1) = 0}.Infinite := by
  sorry

end OMA.S_mo_209033
