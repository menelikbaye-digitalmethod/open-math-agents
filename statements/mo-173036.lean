import Mathlib

/-!
# A primality test for generalized Fermat numbers (2p)^(2^n) + 1

Source: https://mathoverflow.net/questions/173036
Credit: @jarrettbranch

The question asks for a proof or a counterexample of the claim: *Let
P_m(x) = 2^{-m}·((x-√(x^2-4))^m + (x+√(x^2-4))^m). Let F_{p,n} = (2p)^{2^n}+1 where p is a prime
number greater than 5, and n ≥ 2. Let S_i = P_{2p}(S_{i-1}) with S_0 = P_{p^2}(8), then F_{p,n} is
prime iff S_{2^n-2} ≡ 0 (mod F_{p,n}).* (The asker verified it for `p ∈ [7, 5000]`, `n ∈ [2, 10]`.)

Conventions:
* With `α, β = (x ± √(x^2-4))/2`, `P_m(x) = α^m + β^m` is the Lucas polynomial (twice a Chebyshev
  polynomial at `x/2`): `P_0 = 2`, `P_1 = x`, `P_{m+2} = x P_{m+1} - P_m`. It has integer
  coefficients, so the `S_i` are integers. They are computed in `ℤ`, and the congruence is
  divisibility by `F_{p,n}`.
* `main` states the claim as posed (the "proof" alternative of the question).
-/

namespace OMA.S_mo_173036

/-- `P m x = 2^{-m}((x-√(x²-4))^m + (x+√(x²-4))^m)`, via its integer recurrence. -/
def P : ℕ → ℤ → ℤ
  | 0, _ => 2
  | 1, x => x
  | m + 2, x => x * P (m + 1) x - P m x

/-- `S p i`: `S_0 = P_{p²}(8)`, `S_i = P_{2p}(S_{i-1})`. -/
def S (p : ℕ) : ℕ → ℤ
  | 0 => P (p ^ 2) 8
  | i + 1 => P (2 * p) (S p i)

/-- The generalized Fermat number `F_{p,n} = (2p)^(2^n) + 1`. -/
def F (p n : ℕ) : ℕ := (2 * p) ^ (2 ^ n) + 1

/-- The claim of mo-173036: for primes `p > 5` and `n ≥ 2`, `F_{p,n}` is prime iff
`S_{2^n - 2} ≡ 0 (mod F_{p,n})`. -/
theorem main : ∀ p n : ℕ, p.Prime → 5 < p → 2 ≤ n → ((F p n).Prime ↔ (F p n : ℤ) ∣ S p (2 ^ n - 2)) := by
  sorry

end OMA.S_mo_173036
