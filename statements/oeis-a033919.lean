import Mathlib

/-!
# OEIS A033919: odd k for which k + 2^m is composite for all m < k (dual Sierpinski problem)

Source: https://oeis.org/A033919
Credit: Sudharsan Rajendiran

A033919 lists the odd `k` for which `k + 2^m` is composite for all `m < k`. The entry recalls the
conjecture (dual Sierpinski problem, see Payam Samidoost) that for each of these `k < 78557` there
is an `m` such that `k + 2^m` is prime; then a covering argument shows that `78557` is the least
odd number such that `78557 + 2^m` is composite for all `m`. We state the conjecture as: every odd
`k < 78557` has some `m` with `k + 2^m` prime, together with the resulting claim that `78557` is the
least odd `k` with `k + 2^m` never prime (the part for `78557` itself is the known covering
argument).

Conventions: `m` ranges over all natural numbers (for odd `k > 1`, `m = 0` never gives a prime;
for `k = 1`, `1 + 2^1 = 3` is prime anyway).
-/

namespace OMA.S_oeis_a033919

theorem main :
    (∀ k : ℕ, Odd k → k < 78557 → ∃ m : ℕ, (k + 2 ^ m).Prime) ∧
      IsLeast {k : ℕ | Odd k ∧ ∀ m : ℕ, ¬ (k + 2 ^ m).Prime} 78557 := by
  sorry

end OMA.S_oeis_a033919
