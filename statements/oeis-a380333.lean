import Mathlib

/-!
# A380333: Where prime race 8m+3 vs. 8m+7 is tied.

Source: https://oeis.org/A380333
Credit: @PastaPastaPasta

The sequence lists the primes lying on the y-axis of the Cartesian grid of A379643, i.e. the
primes `p` with `pi_{8,3}(p) = pi_{8,7}(p)`.

Conjecture (stated in A380333): there is no prime on the negative y-axis of that grid, meaning
that no prime `p` satisfies `pi_{8,3}(p) - pi_{8,7}(p) = 0` and `pi_{8,5}(p) - pi_{8,1}(p) < 0`,
where `pi_{m,b}(x)` is the number of primes `≤ x` congruent to `b` modulo `m`.

Formalization notes:
* `primeCountingMod x m b` is `pi_{m,b}(x)`: the number of primes `q ≤ x` with `q % m = b`.
* The differences are taken in `ℤ`, exactly as written in the source.
-/

namespace OMA.S_oeis_a380333

/-- `pi_{m,b}(x)`: the number of primes `q ≤ x` with `q ≡ b (mod m)`. -/
def primeCountingMod (x m b : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun q => q.Prime ∧ q % m = b)).card

/-- The A380333 conjecture: no prime `p` has `pi_{8,3}(p) - pi_{8,7}(p) = 0` and
`pi_{8,5}(p) - pi_{8,1}(p) < 0`. -/
theorem main : ¬ ∃ p : ℕ, p.Prime ∧
    (primeCountingMod p 8 3 : ℤ) - primeCountingMod p 8 7 = 0 ∧
    (primeCountingMod p 8 5 : ℤ) - primeCountingMod p 8 1 < 0 := by
  sorry

end OMA.S_oeis_a380333
