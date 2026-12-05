import Mathlib

/-!
The question asks how to compute the Mertens function M(x) = Σ_{n ≤ x} μ(n) in less than linear
time. Such algorithms rest on the classical identity stated here, Möbius inversion:
Σ_{d ∣ n} f(d) = g(n) for all n ≥ 1 exactly when Σ_{ab = n} μ(a) g(b) = f(n) for all n ≥ 1.

Source: https://mathoverflow.net/questions/237308
-/

namespace OMA.S_mo_237308

/-- Möbius inversion. -/
theorem main : ∀ f g : ℕ → ℝ, (∀ n > 0, ∑ i ∈ n.divisors, f i = g n) ↔
    ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.fst : ℝ) * g x.snd = f n := by
  sorry

end OMA.S_mo_237308
