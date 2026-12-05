import Mathlib

/-!
The question asks about Möbius inversion for infinite sums and uniform convergence. This file states
the finite Möbius inversion formula it extends: g(n) = Σ_{d ∣ n} f(d) for all n > 0 exactly when
f(n) = Σ_{de = n} μ(d)·g(e) for all n > 0.

Source: https://mathoverflow.net/questions/200524
-/

namespace OMA.S_mo_200524

/-- Möbius inversion for integer-valued functions on the positive integers. -/
theorem main : ∀ f g : ℕ → ℤ, (∀ n > 0, ∑ i ∈ n.divisors, f i = g n) ↔
    ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * g x.2 = f n := by
  sorry

end OMA.S_mo_200524
