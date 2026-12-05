import Mathlib

/-!
# A225855: divisibility of the excess of evil over odious multiples

Source: https://oeis.org/A225855 (OEIS Foundation, CC BY-SA 4.0)
Credit: @harryxo

For each positive n, count the nonnegative multiples of n strictly below 2^n,
with weight +1 when the binary digit sum is even and -1 when it is odd.
The entry asks whether the resulting integer at n = 2^i p is a multiple of
p^(2^i) for i > 0 and p prime.

Formalization notes
* The integer weights are powers of -1, indexed by the binary digit sum.
* The sum uses the strict cutoff in the entry name. The PARI loop includes
  2^n when n divides it, accounting for the tabulated value -1 in place of
  0 at powers of two. The statement retains all primes, including p = 2.
-/

namespace OMA.S_oeis_a225855

/-- The signed count of multiples of n below 2^n. -/
def a (n : ℕ) : ℤ :=
  ∑ m ∈ (Finset.range (2 ^ n)).filter (fun m => n ∣ m), (-1 : ℤ) ^ (Nat.digits 2 m).sum

theorem main : ∀ i p : ℕ, 0 < i → p.Prime →
    (p : ℤ) ^ (2 ^ i) ∣ a (2 ^ i * p) := by
  sorry

end OMA.S_oeis_a225855
