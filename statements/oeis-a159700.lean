import Mathlib

/-!
# A159700: Number of pairs of twin primes p, q with p < q - 2 and p + q = 2n.

Source: https://oeis.org/A159700
Credit: @thatoneguy006

Name: Number of different pairs of primes p,q such that : p<(q-2), p is a twin prime of p-2 or
p+2 and q is a twin prime of q-2 or q+2, 2*n=p+q. Offset 1.

The conjecture stated here, from the entry:

  conjecture : for n>2104 there is at least one such pair of primes p+q=2*n

Definitions. A twin prime is a prime p such that p - 2 or p + 2 is prime (A001097, the support
of A164292, as in the Haskell program of the entry). a(n) counts the p with p twin prime,
q = 2n - p twin prime and p < q - 2; each pair is counted once by its smaller element. With
this definition a(1..34) is the data of the entry, and the last n <= 2104 with a(n) = 0 is
n = 2104.
-/

namespace OMA.S_oeis_a159700

/-- `p` is a twin prime: `p` is prime and `p - 2` or `p + 2` is prime. -/
def IsTwinPrime (p : ℕ) : Prop := p.Prime ∧ ((2 ≤ p ∧ (p - 2).Prime) ∨ (p + 2).Prime)

instance : DecidablePred IsTwinPrime := fun p => by unfold IsTwinPrime; infer_instance

/-- A159700(n): the number of twin primes `p` with `2n - p` a twin prime and `p < (2n - p) - 2`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 1)).filter (fun p =>
    IsTwinPrime p ∧ IsTwinPrime (2 * n - p) ∧ p + 2 < 2 * n - p)).card

/-- The conjecture: `a(n) ≥ 1` for every `n > 2104`. -/
theorem main : ∀ n : ℕ, 2104 < n → 1 ≤ a n := by
  sorry

end OMA.S_oeis_a159700
