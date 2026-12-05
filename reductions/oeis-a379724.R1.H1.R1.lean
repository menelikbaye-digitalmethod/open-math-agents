import OMAReductions.R_oeis_a379724_R1

/-!
# Step `oeis-a379724.R1.H1`: almost perfect numbers, split by `ω(k)`

Context: OEIS A379724 (Mersenne primes minus 1). This step is the almost-perfect-number
conjecture: if `k ≥ 2` and `σ(k) = 2k - 1`, then `k` is a power of two. We split on the number of
distinct prime factors `ω(k) = k.primeFactors.card`.

* `H1`: `ω(k) ≤ 2`. Here the conjecture holds by elementary means. If `k = 2^a p^b` with `p` an
  odd prime and `b ≥ 1`, then with `X = 2^(a+1)` the equation `σ(k) = 2k - 1` becomes
  `(X - p)(p^b - 1) = 0`, so `p = X` would be even. If `k` is odd with `ω(k) ≤ 2`, then
  `σ(k)/k < ∏_{q ∣ k} q/(q - 1) ≤ (3/2)(5/4) = 15/8`, so `8(2k - 1) ≤ 15k` and `k ≤ 8`, and no
  odd `3 ≤ k ≤ 8` works.
* `H2`: `ω(k) ≥ 3` (the open remainder).
-/
-- Credit: @givanse

namespace OMA.R_oeis_a379724_R1_H1_R1

/-- At most two distinct prime factors. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k.primeFactors.card ≤ 2 →
    OMA.S_oeis_a379724.sigma k = 2 * k - 1 → ∃ q : ℕ, k = 2 ^ q

/-- At least three distinct prime factors (the open remainder). -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → 3 ≤ k.primeFactors.card →
    OMA.S_oeis_a379724.sigma k = 2 * k - 1 → ∃ q : ℕ, k = 2 ^ q

theorem main : H1 → H2 → OMA.R_oeis_a379724_R1.H1 := by
  intro h1 h2 k hk h
  rcases le_or_gt k.primeFactors.card 2 with hc | hc
  · exact h1 k hk hc h
  · exact h2 k hk hc h

end OMA.R_oeis_a379724_R1_H1_R1
