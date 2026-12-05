import Mathlib

/-!
# Is the lcm of the cycle lengths of the binary shuffle permutation its longest cycle length?

Source: https://mathoverflow.net/questions/303943 (asked on MathOverflow, cross-posted from MSE)

For `n ≥ 1` and `k ≥ 0` let `b` be the largest odd natural number `c` with `c 2^k ≤ n` and put
`s(k) = (b + 1)/2`. Every `x ∈ {1, ..., n}` is written as `x = a 2^k` with `a` odd, and
`f(x) = s(0) + ... + s(k-1) + (a + 1)/2`, `σ(x) = n + 1 - f(x)`. This `σ` is a permutation of
`{1, ..., n}` (a card shuffle). Among other things the asker asks: is the least common multiple of
all the cycle lengths of `σ` equal to the maximal cycle length?

Formalization notes:
* `σ n` is defined on all of `ℕ`; only its values on `{1, ..., n}` matter. The exponent `k` of
  `x` is the largest `k ≤ x` with `2^k ∣ x`, and `b` is the largest odd `c ≤ n` with `c 2^k ≤ n`
  (both via `Nat.findGreatest`; for the `k` used in `f` such a `c` exists).
* The cycle length of `x` is `Function.minimalPeriod (σ n) x`.
* `main` states that the answer is yes for every `n ≥ 1`.
-/

namespace OMA.S_mo_303943

/-- `s(k) = (b + 1)/2` where `b` is the largest odd `c` with `c 2^k ≤ n`. -/
def s (n k : ℕ) : ℕ := (Nat.findGreatest (fun c => Odd c ∧ c * 2 ^ k ≤ n) n + 1) / 2

/-- The exponent of `2` in `x`. -/
def v2 (x : ℕ) : ℕ := Nat.findGreatest (fun k => 2 ^ k ∣ x) x

/-- `f(x) = s(0) + ... + s(k-1) + (a + 1)/2` for `x = a 2^k`, `a` odd. -/
def f (n x : ℕ) : ℕ := (∑ i ∈ Finset.range (v2 x), s n i) + (x / 2 ^ v2 x + 1) / 2

/-- The shuffle permutation `σ(x) = n + 1 - f(x)`. -/
def σ (n : ℕ) (x : ℕ) : ℕ := n + 1 - f n x

/-- Claim: for every `n ≥ 1`, the lcm of the cycle lengths of `σ` on `{1, ..., n}` equals the
maximal cycle length. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (Finset.Icc 1 n).lcm (Function.minimalPeriod (σ n)) =
      (Finset.Icc 1 n).sup (Function.minimalPeriod (σ n)) := by
  sorry

end OMA.S_mo_303943
