import Mathlib

/-!
Source: https://mathoverflow.net/questions/287569
Credit: @joaonevess

The question asks:
> Consider $f(x)$, a rapidly decreasing function, such that $\int_0^{\infty} f(x)=0$
> and for $x$ near zero: $f(x)=O(x^a)$ (wit $a>0$).
> Can we interchange the sum and integral and write as below:
> $\int_0^{\infty}\sum_{n=1}^{\infty} f(nx)
> = \sum_{n=1}^{\infty} \int_0^{\infty} f(nx) =0$

Rapid decrease on the positive half-line is the bound $f(x)=O(x^{-m})$ at
positive infinity for each natural $m$. The bound at zero uses the right-hand
limit and a positive real exponent. Integrals are Lebesgue integrals on the
positive half-line, with integrability required for the given integral of $f$.
The series are indexed by the naturals shifted up by one.

The posted answer argues against interchanging the sum and integral. The
accompanying disproof gives a direct smooth counterexample
$f(x)=e^{-x}-3e^{-2x}+2e^{-4x}$. Each scaled function is integrable with
integral zero, and the pointwise series on the positive half-line converges
to a strictly positive function bounded by $e^{-x}$. Thus the integral of
the sum exists and is positive, whereas the sum of the integrals is zero.
-/

open scoped Topology
open Filter Set MeasureTheory Asymptotics

namespace OMA.S_mo_287569

theorem main :
    ∀ f : ℝ → ℝ,
      (∀ m : ℕ, f =O[atTop] (fun x : ℝ => x ^ (-(m : ℝ)))) →
      (∃ a : ℝ, 0 < a ∧ f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ a)) →
      IntegrableOn f (Ioi 0) →
      (∫ x in Ioi 0, f x) = 0 →
      (∫ x in Ioi (0 : ℝ), ∑' n : ℕ, f (((n : ℝ) + 1) * x)) =
        (∑' n : ℕ, ∫ x in Ioi (0 : ℝ), f (((n : ℝ) + 1) * x)) ∧
      (∑' n : ℕ, ∫ x in Ioi (0 : ℝ), f (((n : ℝ) + 1) * x)) = 0 := by
  sorry

end OMA.S_mo_287569
