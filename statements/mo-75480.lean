import Mathlib

/-!
# MO 75480: Range of the least witness function

Source: https://mathoverflow.net/questions/75480
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `W(n)` be the function on the positive odd composite numbers giving the least positive `b`
such that `n` is not a `b`-strong pseudoprime. `W(n)` exists and its range is unbounded; it cannot
take values that are nontrivial powers (a strong pseudoprime to base `c` is one to base `c^k`).
Known values of the range include 2, 3, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 19, 22, 23, 26, 29,
31, 34, 37, 38, 41, 43, 46, 47 (e.g. `W(2047) = 3`, `W(1373653) = 5`, `W(25326001) = 7`,
`W(3215031751) = 11`). The poster expects that all values other than proper powers are in the
range. We state this: every `m ≥ 2` that is not a proper power is `W(n)` for some odd composite `n`.

Conventions:
* For odd `n > 1` write `n - 1 = 2^s d` with `d` odd. `n` is a `b`-strong pseudoprime (passes the
  strong test to base `b`) when `b^d ≡ 1 (mod n)` or `b^(2^r d) ≡ -1 (mod n)` for some `0 ≤ r < s`;
  we compute in `ZMod n`, with `s = (n - 1).factorization 2` and `d = (n - 1) / 2^s`.
* `W(n) = m` is stated relationally: `n` fails the test to base `m` and passes it to every base
  `1 ≤ b < m` (base `1` always passes, so `W(n) ≥ 2`).
* `m` is a proper power when `m = c^k` for some `c` and `k ≥ 2`. Since `W(n) ≥ 2`, the conjecture
  is about `m ≥ 2`.
-/

namespace OMA.S_mo_75480

/-- `n` passes the strong probable prime test to base `b`. -/
def StrongPass (n b : ℕ) : Prop :=
  let s := (n - 1).factorization 2
  let d := (n - 1) / 2 ^ s
  (b : ZMod n) ^ d = 1 ∨ ∃ r < s, (b : ZMod n) ^ (2 ^ r * d) = -1

/-- `m` is the least witness of `n`: the least positive base to which `n` fails the test. -/
def IsLeastWitness (n m : ℕ) : Prop :=
  ¬ StrongPass n m ∧ ∀ b, 1 ≤ b → b < m → StrongPass n b

/-- Every `m ≥ 2` that is not a proper power is the least witness of some odd composite `n`. -/
theorem main : ∀ m : ℕ, 2 ≤ m → (¬ ∃ c k : ℕ, 2 ≤ k ∧ c ^ k = m) →
    ∃ n : ℕ, Odd n ∧ 1 < n ∧ ¬ n.Prime ∧ IsLeastWitness n m := by
  sorry

end OMA.S_mo_75480
