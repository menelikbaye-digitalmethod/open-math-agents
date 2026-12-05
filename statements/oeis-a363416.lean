import Mathlib

/-!
# A363416: a(n) = 1/sqrt(5) * the imaginary part of Product_{k = 0..n} 1 + k*sqrt(-5).

Source: https://oeis.org/A363416
Credit: @Squee451

Data (offset 0): 0, 1, 3, -24, -240, 1890, 40446, -311472, -12038544, 86898420, 5614173180, ...

Conjecture (in the entry's comments; the entry is by Peter Bala, Jun 01 2023): "Type 1: primes p
that do not divide any element of the sequence {a(n)}. We conjecture that in this case, unlike in
A105750, the set of type 1 primes is empty; that is, every prime p divides some term of this
sequence."

Conventions.
* The product is taken in the ring ℤ[sqrt(-5)], Mathlib's `ℤ√(-5)`, whose elements are pairs
  `⟨x, y⟩ = x + y*sqrt(-5)`; "1/sqrt(5) * the imaginary part" is the second coordinate `im`.
* The term `a(0) = 0` is divisible by every prime, which would make the literal sentence empty, so
  the statement asks for a term of positive index: for every prime `p` there is `n ≥ 1` with
  `p ∣ a(n)`. (For example 2 divides a(3) = -24, 3 divides a(2) = 3 and 5 divides a(4) = -240.)
* The entry's other conjectures (the classification of type 2 and type 3 primes and the
  asymptotics of the valuations) are not part of this statement.
-/

namespace OMA.S_oeis_a363416

/-- `a(n)`: the `sqrt(-5)`-coordinate of `∏_{k=0}^{n} (1 + k*sqrt(-5))`. -/
def a (n : ℕ) : ℤ := (∏ k ∈ Finset.range (n + 1), (⟨1, (k : ℤ)⟩ : ℤ√(-5))).im

theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ (p : ℤ) ∣ a n := by
  sorry

end OMA.S_oeis_a363416
