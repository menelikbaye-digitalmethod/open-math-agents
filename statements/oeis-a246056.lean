import Mathlib

/-!
# A246056: G.f. Sum_{n>=0} x^n/(1-2x)^(2n+1) [Sum_k C(n,k)^2 2^k x^k] [Sum_k C(n,k)^2 3^k x^k].

Source: https://oeis.org/A246056
Credit: @thatoneguy006

The conjecture stated here, from the entry:

  Conjecture: a(n) == 1 (mod 3) when n = 2*A005836(k) for k >= 0, and a(n) == 0 (mod 3)
  otherwise, where A005836 gives numbers whose base-3 representation contains no 2.

Definitions.
* a(n), offset 0, is given by the formula of the entry
  a(n) = Sum_{k=0..[n/2]} 3^k * Sum_{j=0..n-2k} C(n-k, k+j)^2 * C(k+j, j)^2 * 2^j,
  which agrees with the g.f. of the name (checked coefficientwise for n <= 15) and gives the
  data 1, 3, 16, 99, 681, 4950, 37303, ...
* n = 2*A005836(k) for some k means: n is even and the base-3 digits of n/2 are all 0 or 1.
-/

namespace OMA.S_oeis_a246056

/-- A246056 by the closed formula of the entry. -/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), 3 ^ k *
    ∑ j ∈ Finset.range (n - 2 * k + 1),
      (n - k).choose (k + j) ^ 2 * (k + j).choose j ^ 2 * 2 ^ j

/-- `m` is a term of A005836: its base-3 representation contains no digit 2. -/
def NoTwo (m : ℕ) : Prop := ∀ d ∈ Nat.digits 3 m, d ≠ 2

/-- The conjecture: `a(n) ≡ 1 (mod 3)` if `n = 2m` with `m` in A005836, and `a(n) ≡ 0 (mod 3)`
otherwise. -/
theorem main : ∀ n : ℕ,
    ((Even n ∧ NoTwo (n / 2)) → a n % 3 = 1) ∧ (¬ (Even n ∧ NoTwo (n / 2)) → a n % 3 = 0) := by
  sorry

end OMA.S_oeis_a246056
