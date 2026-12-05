import Mathlib

/-!
# OEIS A357512: a(n) = Sum_{k=0..n} k^5 C(n,k)^2 C(n+k,k)^2

Source: https://oeis.org/A357512
Credit: Sudharsan Rajendiran

A357512(n) (offset 0) is `Sum_{k=0..n} k^5 C(n,k)^2 C(n+k,k)^2`. Peter Bala conjectured that
`a(n-1) ≡ 0 (mod n^4)` for all `n` congruent to `1` or `5` modulo `6`. More generally, for `m ≥ 2`
let `u_m(n) = Sum_{k=0..n} k^(2m+1) C(n,k)^2 C(n+k,k)^2`; the entry conjectures that there is a
finite set of primes `P(m)` such that `u_m(n-1) ≡ 0 (mod n^4)` for all odd `n` not divisible by
any element of `P(m)` (with `P(2) = {3}` for the present sequence). We state the general
existence claim and the specific claim for A357512 as a conjunction. (The entry also lists
suggested sets `P(3), ..., P(10)`; these are examples from computation and are not included; we
note that numerically `u_9(4)` is not divisible by `5^4`, so the listed `P(9) = {3}` appears to be
too small.)

Conventions: everything is in `ℕ`; for `n ≥ 1`, `n - 1` is the usual predecessor.
-/

namespace OMA.S_oeis_a357512

/-- `u_m(n) = Sum_{k=0..n} k^(2m+1) C(n,k)^2 C(n+k,k)^2`. -/
def u (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), k ^ (2 * m + 1) * Nat.choose n k ^ 2 * Nat.choose (n + k) k ^ 2

/-- A357512(n) = Sum_{k=0..n} k^5 C(n,k)^2 C(n+k,k)^2. -/
def a (n : ℕ) : ℕ := u 2 n

theorem main :
    (∀ m : ℕ, 2 ≤ m → ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧
      ∀ n : ℕ, Odd n → (∀ p ∈ P, ¬ p ∣ n) → n ^ 4 ∣ u m (n - 1)) ∧
    (∀ n : ℕ, (n % 6 = 1 ∨ n % 6 = 5) → n ^ 4 ∣ a (n - 1)) := by
  sorry

end OMA.S_oeis_a357512
