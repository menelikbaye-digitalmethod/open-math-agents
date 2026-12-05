import Mathlib

/-!
# OEIS A088082: indices n where A088081 increases

Source: https://oeis.org/A088082
Credit: Sudharsan Rajendiran

A088082 lists the indices `n` of terms in A088081 such that `A088081(n+1) > A088081(n)`, where
A088081(n) (offset 1) is the smallest prime `prime(k)` such that for every `r = 1` to `n` there exist
`i, j` with `k >= j > i` and `prime(j) - prime(i) == 0 (mod r)`. The entry conjectures that `n + 1`
is a prime for every term `n`.

Conventions: the condition on `prime(k)` is that for every `r` in `[1, n]` there are primes `q < q'`
with `q' <= prime(k)` and `r` dividing `q' - q` (with `q = prime(i)`, `q' = prime(j)`). A088081(n) is
the infimum of the primes with this property; `n` is a term of A088082 iff `n >= 1` and
`A088081(n) < A088081(n+1)`. The conjecture is stated for all such `n`.
-/

namespace OMA.S_oeis_a088082

/-- For every `r` in `[1, n]`, two primes `q < q' <= p` have `r ∣ q' - q`. -/
def Good (p n : ℕ) : Prop :=
  ∀ r ∈ Finset.Icc 1 n, ∃ q q' : ℕ, q.Prime ∧ q'.Prime ∧ q < q' ∧ q' ≤ p ∧ r ∣ q' - q

/-- A088081(n): the smallest prime `p` with `Good p n`. -/
noncomputable def A088081 (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ Good p n}

theorem main : ∀ n : ℕ, 1 ≤ n → A088081 n < A088081 (n + 1) → (n + 1).Prime := by
  sorry

end OMA.S_oeis_a088082
