import OMAStatements.S_oeis_a282410

-- Reduction oeis-a282410.R1 of A282410: a(n) = binomial(2*p-1, p-1) modulo p^5, where p = prime(n).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a282410: primes up to 1000, and the open tail

The target says no prime `p` has `C(2p - 1, p - 1) ≡ 1 (mod p^5)` (McIntosh's conjecture). The congruence holds
mod `p^3` for every prime `p ≥ 5` (Wolstenholme), and mod `p^4` exactly for the Wolstenholme primes (16843 and
2124679 are the known ones). This splits the target at `p = 1000`.

* `H1` (finite, provable): every prime `p ≤ 1000`. The kernel computes
  `C(2p - 1, p - 1) = (2p - 1)! / ((p - 1)! p!)` with native factorials for all 168 primes.
* `H2` (the open tail): every prime `p > 1000`. Ruling out a mod-`p^5` solution for all `p` is open.

`main` combines them by cases on `p`.
-/

namespace OMA.R_oeis_a282410_R1

/-- Primes up to 1000. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≤ 1000 → Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1

/-- Primes above 1000. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 1000 < p → Nat.choose (2 * p - 1) (p - 1) % p ^ 5 ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282410.main := by
  intro h1 h2 p hp
  by_cases hle : p ≤ 1000
  · exact h1 p hp hle
  · exact h2 p hp (by omega)

end OMA.R_oeis_a282410_R1
