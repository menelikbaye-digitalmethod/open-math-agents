import Mathlib

/-!
# OEIS A327593: repdigits in a base that is a power of two greater than 2

Source: https://oeis.org/A327593
Credit: Sudharsan Rajendiran

A327593 lists the numbers `m` for which there is an integer `b`, a power of two `> 2` with
`1 < b < m`, such that `m` is a base-`b` repdigit. The entry states two conjectures:
1. with `c(n) = A001220(n) - 1` (Wieferich primes minus 1), the sequence is a supersequence of `c`;
2. the sequence is a supersequence of A240719, the numbers `k` with `2^k ≡ 1 (mod (k+1)^2)`.
We state both, as a conjunction.

Conventions: the bases are `b = 2^e` with `e ≥ 2`; `m` is a base-`b` repdigit if all its base-`b`
digits (`Nat.digits b m`) are equal. A Wieferich prime is a prime `p` with `p^2 ∣ 2^(p-1) - 1`,
written as `2^(p-1) ≡ 1 [MOD p^2]`. A240719 has offset 1 and its terms are positive.
-/

namespace OMA.S_oeis_a327593

/-- `m` is a base-`2^e` repdigit for some `e ≥ 2` with `2^e < m`. -/
def InSeq (m : ℕ) : Prop :=
  ∃ e : ℕ, 2 ≤ e ∧ 2 ^ e < m ∧ ∃ d : ℕ, ∀ x ∈ Nat.digits (2 ^ e) m, x = d

theorem main :
    (∀ p : ℕ, p.Prime → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] → InSeq (p - 1)) ∧
    (∀ k : ℕ, 1 ≤ k → 2 ^ k ≡ 1 [MOD (k + 1) ^ 2] → InSeq k) := by
  sorry

end OMA.S_oeis_a327593
