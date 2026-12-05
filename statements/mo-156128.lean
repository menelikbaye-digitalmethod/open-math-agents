import Mathlib

/-!
# Should I expect to see numbers this smooth?

Source: https://mathoverflow.net/questions/156128
Credit: @zarnab222-dev

For the k-th primorial P_k the question compares the number of totatives of P_k in (0, x]
with the predicted number x phi(P_k)/P_k, and tabulates the numerator N_k, where N_k / P_k is
the maximum difference over all x in (0, P_k) between the actual count and the expected value:
N_1, ..., N_5 = 1, 4, 28, 318, 5820. This states the table for k <= 5 (the entries for
k = 6, ..., 9 are not stated). The difference is actual minus expected, scaled by P_k:
dev P x = P * count(x) - x * phi(P). It is taken at integers x = 1, ..., P - 1: the count is
constant between consecutive integers while the expected value increases, so the supremum of
actual minus expected over real x in (0, P) is attained at an integer. P_k is primorial p_k,
the product of the primes up to the k-th prime p_k.
-/

namespace OMA.S_mo_156128

/-- Number of totatives of `n` in `[1, x]`. -/
def cnt (n x : ℕ) : ℕ := ((Finset.Icc 1 x).filter (fun t => Nat.Coprime t n)).card

/-- `n * cnt n x - x * φ(n)`, the scaled difference between actual and expected counts. -/
def dev (n x : ℕ) : ℤ := (n : ℤ) * (cnt n x : ℤ) - (x : ℤ) * (Nat.totient n : ℤ)

theorem main : ∀ e ∈ [(2, 1), (3, 4), (5, 28), (7, 318), (11, 5820)],
    (∃ x ∈ Finset.Icc 1 (primorial e.1 - 1), dev (primorial e.1) x = e.2) ∧
    (∀ x ∈ Finset.Icc 1 (primorial e.1 - 1), dev (primorial e.1) x ≤ e.2) := by
  sorry

end OMA.S_mo_156128
