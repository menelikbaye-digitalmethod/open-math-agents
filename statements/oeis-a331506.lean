import Mathlib

/-!
# OEIS A331506: primitive roots that are products of two Fibonacci numbers

Source: https://oeis.org/A331506 (OEIS Foundation, CC BY-SA 4.0).

Entry: Least primitive root g < prime(n) of the n-th prime with g a product of
two Fibonacci numbers, or 0 if such a number g does not exist (offset 1).

Conjecture 1 (in the entry): a(n) > 0 for all n > 0. In other words, for each
prime p there are two Fibonacci numbers F(k) and F(m) with F(k)*F(m) < p such
that F(k)*F(m) is a primitive root modulo p.

Formalization notes:
* We state Conjecture 1 in its "in other words" form. (The strengthened form
  and Conjecture 2 on Lucas numbers, also in the entry, are not included.)
* F is `Nat.fib` (F(0) = 0, F(1) = F(2) = 1). For p = 2 the product 1 = F(1)*F(1)
  is a primitive root (a(1) = 1).
* "Primitive root modulo p" is `IsPrimitiveRoot g (p - 1)` in `ZMod p`.
-/

namespace OMA.S_oeis_a331506

/-- For every prime p there are Fibonacci numbers F(k), F(m) with F(k)*F(m) < p
and F(k)*F(m) a primitive root modulo p. -/
theorem main :
    ∀ p : ℕ, p.Prime →
      ∃ k m : ℕ, Nat.fib k * Nat.fib m < p ∧
        IsPrimitiveRoot ((Nat.fib k * Nat.fib m : ℕ) : ZMod p) (p - 1) := by
  sorry

end OMA.S_oeis_a331506
