import Mathlib

/-!
# OEIS A346387: a cyclic sum of reciprocals of products ≡ 0 (mod p^2)

Source: https://oeis.org/A346387 (OEIS Foundation, CC BY-SA 4.0).

Entry: Number of permutations f of {1,...,prime(n)-1} with
f(prime(n)-1) = prime(n)-1 and f(prime(n)-2) = prime(n)-2 such that
1/(f(1)*f(2)) + 1/(f(2)*f(3)) + ... + 1/(f(prime(n)-2)*f(prime(n)-1)) +
1/(f(prime(n)-1)*f(1)) == 0 (mod prime(n)^2).

Conjecture (Zhi-Wei Sun): a(n) > 0 for all n > 2. In other words, for any
prime p > 3, there is a permutation f of {1,...,p-1} with f(p-1) = p-1 and
f(p-2) = p-2 such that 1/(f(1)*f(2)) + ... + 1/(f(p-1)*f(1)) == 0 (mod p^2).

Formalization notes:
* We state the "in other words" form.
* {1,...,p-1} is modelled by `Fin (p - 1)`, the element i standing for i + 1,
  so f(i+1) = τ i + 1. The conditions f(p-1) = p-1 and f(p-2) = p-2 say that τ
  fixes the indices p - 2 and p - 3.
* All values lie in 1..p-1, so every product f(i)f(i+1) is prime to p and the
  congruence of rationals modulo p^2 is the vanishing of the sum of inverses in
  `ZMod (p ^ 2)`. The cyclic sum pairs index i with `finRotate (p - 1) i`.
-/

namespace OMA.S_oeis_a346387

/-- For every prime p > 3 there is such a permutation of {1,...,p-1}. -/
theorem main :
    ∀ p : ℕ, p.Prime → 3 < p →
      ∃ τ : Equiv.Perm (Fin (p - 1)),
        (∀ i : Fin (p - 1), (i : ℕ) = p - 2 → (τ i : ℕ) = p - 2) ∧
        (∀ i : Fin (p - 1), (i : ℕ) = p - 3 → (τ i : ℕ) = p - 3) ∧
        ∑ i : Fin (p - 1),
          ((((τ i : ℕ) + 1) * ((τ (finRotate (p - 1) i) : ℕ) + 1) : ℕ) : ZMod (p ^ 2))⁻¹ = 0 := by
  sorry

end OMA.S_oeis_a346387
