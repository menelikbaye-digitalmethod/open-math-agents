import Mathlib

/-!
# A364243: a(n) = A108625(2*n-1, n-1) for n >= 1.

Source: https://oeis.org/A364243
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A364243 (Peter Bala, Jul 16 2023), first comment: We
conjecture that the present sequence satisfies the same supercongruences.

Conventions:
* The sequence has offset 1 (data 1, 13, 271, 6637, 176251, 4914427, 141573251, 4174790893,
  125288929171, 3811804637263, 117248436333601, 3638993432201563, ...).
* A108625(n, k) = Sum_(i=0..n) C(n,i)^2 * C(n+k-i, n) (helper `T`; this formula reproduces the
  data of A108625). a(n) = T(2n-1, n-1) for n >= 1 (helper `a`).
* The same supercongruences: a(n p^r) == a(n p^(r-1)) (mod p^(3r)) for all primes p >= 5 and
  positive integers n, r (`Nat.ModEq`; n p^(r-1) >= 1, so only the range n >= 1 of the sequence is
  used).
-/

namespace OMA.S_oeis_a364243

/-- A108625(n, k) = Sum_(i=0..n) C(n,i)^2 C(n+k-i, n) (crystal balls of A_n). -/
def T (n k : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), (n.choose i) ^ 2 * (n + k - i).choose n

/-- a(n) = T(2n-1, n-1). -/
def a (n : ℕ) : ℕ := T (2 * n - 1) (n - 1)

/-- The conjecture recorded in A364243. -/
theorem main : ∀ p n r : ℕ, p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
    a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a364243
