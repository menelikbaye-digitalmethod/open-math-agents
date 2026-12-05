import Mathlib

/-!
# Bounding coefficients in the extended Pascal triangle

Source: https://mathoverflow.net/questions/103986
Credit: @marcusbuffett

Question (MathOverflow 103986, 2012). Let `M(n,d)` be the largest coefficient in the expansion of
`(1 + x + x^2 + ... + x^n)^d`, and let `C(n,d)` be the largest multinomial coefficient
`binom(d; k_0, k_1, ..., k_n)` with `k_0 + ... + k_n = d`. The asker wants to bound `M(n,d)` by
`C(n,d)` times a constant that does not depend on `d`, and proposes that
`M(n,d) ≤ binom(n+1, ⌊(n+1)/2⌋) C(n,d)` should work.

`main` states that the proposed bound is false: it does not hold for all `n` and `d`.

Conventions:
* `M n d` is the maximum of the coefficients of `(∑_{i=0}^{n} X^i)^d ∈ ℕ[X]` in degrees
  `0, ..., n d` (the polynomial has degree `n d`).
* `C n d` is the maximum of `Nat.multinomial` over the tuples `k : Fin (n+1) → ℕ` with
  `∑ k = d`, i.e. over `Finset.Nat.antidiagonalTuple (n+1) d`.
-/

namespace OMA.S_mo_103986

/-- The largest coefficient of `(1 + x + ... + x^n)^d`. -/
noncomputable def M (n d : ℕ) : ℕ :=
  (Finset.range (n * d + 1)).sup fun k =>
    ((∑ i ∈ Finset.range (n + 1), (Polynomial.X : Polynomial ℕ) ^ i) ^ d).coeff k

/-- The largest multinomial coefficient `binom(d; k_0, ..., k_n)` with `k_0 + ... + k_n = d`. -/
def C (n d : ℕ) : ℕ :=
  (Finset.Nat.antidiagonalTuple (n + 1) d).sup fun k => Nat.multinomial Finset.univ k

/-- The proposed bound `M(n,d) ≤ binom(n+1, ⌊(n+1)/2⌋) C(n,d)` fails for some `n` and `d`. -/
theorem main : ¬ ∀ n d : ℕ, M n d ≤ (n + 1).choose ((n + 1) / 2) * C n d := by
  sorry

end OMA.S_mo_103986
