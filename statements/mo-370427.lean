import Mathlib

/-!
# When does Matiyasevich's theorem kick in?

Source: https://mathoverflow.net/questions/370427
Credit: @zarnab222-dev

For equations in one variable the source asserts that Hilbert's tenth problem is decidable:
given f(x) = a_d x^d + ... + a_0 with integer coefficients, this equation admits an integer
solution if and only if f(k) = 0 for some divisor k of a_0, so the algorithm reduces to factoring
a_0 and then checking f(k) for each k | a_0.
This states that equivalence for every polynomial f with integer coefficients: f has an integer
root if and only if some integer k dividing the constant coefficient a_0 is a root (when a_0 = 0
every integer divides a_0 and both sides hold with k = 0).
-/

namespace OMA.S_mo_370427

theorem main : ∀ f : Polynomial ℤ,
    (∃ x : ℤ, f.eval x = 0) ↔ ∃ k : ℤ, k ∣ f.coeff 0 ∧ f.eval k = 0 := by
  sorry

end OMA.S_mo_370427
