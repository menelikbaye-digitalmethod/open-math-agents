import Mathlib

/-!
# Discrete logarithm and the sequence a(n) = (g^n mod p)^(p-1) mod p^2

Source: https://mathoverflow.net/questions/390480
Credit: @zarnab222-dev

The source defines a(n) = (g^n mod p)^(p-1) mod p^2, where mod is the reduction operator with values
in [0, p-1] (respectively [0, p^2 - 1]), and lists among its properties: a(n) is periodic with period
divisor of p-1. This states that property as a(n + (p-1)) = a(n) for every n, for a prime p and an
integer g not divisible by p (the setting of discrete logarithms modulo p). It restricts to natural
numbers g and n >= 0, where g^n needs no inverse modulo p.
-/

namespace OMA.S_mo_390480

/-- The sequence a(n) = (g^n mod p)^(p-1) mod p^2. -/
def a (p g n : ℕ) : ℕ := (g ^ n % p) ^ (p - 1) % p ^ 2

theorem main : ∀ p g : ℕ, p.Prime → ¬ p ∣ g → ∀ n : ℕ, a p g (n + (p - 1)) = a p g n := by
  sorry

end OMA.S_mo_390480
