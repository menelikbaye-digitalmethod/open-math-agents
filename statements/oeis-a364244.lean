import Mathlib

/-!
# A364244: a(n) = A143007(2*n-1, n-1) for n >= 1.

Source: https://oeis.org/A364244
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A364244 (Peter Bala, Jul 16 2023), first comment: We
conjecture that the present sequence satisfies the same supercongruences.

Conventions:
* The sequence has offset 1 (data 1, 25, 1441, 107353, 9073501, 826861993, 79219824685,
  7865844936025, 802198564524325, 83532710607121525, 8844234718023010681, 949244022625120188265,
  ...).
* A143007(n, k) = Sum_(i=0..n) C(n,i)^2 * C(n+k-i, n)^2 (helper `T`; this formula reproduces the
  data of A143007). a(n) = T(2n-1, n-1) for n >= 1 (helper `a`).
* The same supercongruences: a(n p^r) == a(n p^(r-1)) (mod p^(3r)) for all primes p >= 5 and
  positive integers n, r (`Nat.ModEq`; n p^(r-1) >= 1, so only the range n >= 1 of the sequence is
  used).
-/

namespace OMA.S_oeis_a364244

/-- A143007(n, k) = Sum_(i=0..n) C(n,i)^2 C(n+k-i, n)^2, the crystal ball numbers of A_n x A_n. -/
def T (n k : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 * ((n + k - i).choose n) ^ 2

/-- a(n) = T(2n-1, n-1). -/
def a (n : ℕ) : ℕ := T (2 * n - 1) (n - 1)

/-- The conjecture recorded in A364244. -/
theorem main : ∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a364244
