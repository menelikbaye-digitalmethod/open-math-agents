import Mathlib

/-!
# Removing convex sets that are unions of other convex sets from a large combinatorial enumeration

Source: https://mathoverflow.net/questions/434721
Credit: @yhay81

The question recalls: an addition chain for `n` is a sequence of integers
`1 = a_0 < a_1 < ... < a_r = n` with `a_i = a_j + a_k`, `i > j ≥ k ≥ 0`; `r` is its length, and
`l(n)` is the length of the shortest addition chain for `n`. The small step count is
`s(n) = l(n) - λ(n)` with `λ(n) = ⌊log₂ n⌋`. It then states: if `s(n) = 0` we have `n = 2^a`;
with `s(n) = 1` we have `n = 2^a + 2^b`, `a > b ≥ 0`, and says these cases follow from simple
limits on `n`.

Stated here, for `n ≥ 1` (`λ(n)` is `Nat.log 2 n`):
* every addition chain for `n` has length at least `λ(n)` (so `s(n) ≥ 0`);
* `s(n) = 0`, that is `l(n) = λ(n)`, holds exactly when `n` is a power of `2`;
* every `n = 2^a + 2^b` with `a > b ≥ 0` has `s(n) = 1`, that is `l(n) = λ(n) + 1`.

Not stated here: the converse of the last item (that `s(n) = 1` forces `n = 2^a + 2^b`), the
four cases of `s(n) = 2`, the `s(n) = 3` enumeration, and the convexity questions the source
actually asks.

`l(n)` is `sInf` of the set of lengths of addition chains for `n`.
-/

namespace OMA.S_mo_434721

/-- `a 0, ..., a r` is an addition chain for `n` of length `r`: `a 0 = 1`, `a r = n`, the
sequence is strictly increasing, and each `a i` with `1 ≤ i ≤ r` is `a j + a k` with
`i > j ≥ k ≥ 0`. -/
def IsAddChain (n r : ℕ) (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a r = n ∧ (∀ i < r, a i < a (i + 1)) ∧
    ∀ i, 1 ≤ i → i ≤ r → ∃ j k, k ≤ j ∧ j < i ∧ a i = a j + a k

/-- `l(n)`, the length of a shortest addition chain for `n`. -/
noncomputable def chainLength (n : ℕ) : ℕ :=
  sInf {r | ∃ a, IsAddChain n r a}

/-- Addition chains have length at least `⌊log₂ n⌋`, `s(n) = 0` exactly for powers of `2`, and
`s(2^a + 2^b) = 1` for `a > b ≥ 0`. -/
theorem main :
    (∀ n r a, IsAddChain n r a → Nat.log 2 n ≤ r) ∧
      (∀ n, 1 ≤ n → (chainLength n = Nat.log 2 n ↔ ∃ e, n = 2 ^ e)) ∧
      ∀ e f, f < e → chainLength (2 ^ e + 2 ^ f) = Nat.log 2 (2 ^ e + 2 ^ f) + 1 := by
  sorry

end OMA.S_mo_434721
