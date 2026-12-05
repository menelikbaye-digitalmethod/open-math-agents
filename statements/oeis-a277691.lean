import Mathlib

/-!
# A277691: Smallest k such that (k+i)*prime(n)# - 1 is prime for i = 0, 1, 2, 3, 4 with
prime(n)# = A002110 (n) the n-th primorial, n>1.

Source: https://oeis.org/A277691
Credit: @Mingjaam

The source conjectures: for all n > 1, there exists an integer k to get 5 primes in
arithmetic progression starting with k*prime(n)# - 1.

Reading used here: "prime(n)#" is the n-th primorial A002110(n), the product of the
first n primes, and the 5 primes in arithmetic progression are
(k), (k+1), ..., (k+4) times that primorial, each minus 1 (common difference equal
to the primorial), as in the source's example (a(3) = 12: 359, 389, 419, 449, 479
are (12+i)*30 - 1 with 30 = 2*3*5 = prime(3)#). "Exists an integer k" is read
literally over the integers (k <= 0 gives non-positive terms, hence never prime, so
this is the same as k >= 1).
-/

namespace OMA.S_oeis_a277691

/-- The n-th primorial: the product of the first n primes (A002110). -/
noncomputable def primorial (n : ℕ) : ℕ := (Finset.range n).prod (fun i => Nat.nth Nat.Prime i)

theorem main : ∀ n : ℕ, 1 < n →
    ∃ k : ℤ, ∀ i : Fin 5,
      0 < k * (primorial n : ℤ) - 1 + (i : ℤ) * (primorial n : ℤ) ∧
      Nat.Prime (Int.natAbs (k * (primorial n : ℤ) - 1 + (i : ℤ) * (primorial n : ℤ))) := by
  sorry

end OMA.S_oeis_a277691
