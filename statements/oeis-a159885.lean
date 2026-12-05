import Mathlib

/-!
# OEIS A159885: a binary-weight reformulation of the Collatz conjecture

Source: https://oeis.org/A159885
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

For `n ≥ 1`, let `f(2n+1) = (3n+2)/A006519(3n+2)` and let `f^k` be the `k`-th iteration of `f`.
Then `a(n)` is the least `k` such that `A000120(f^k(2n+1)) ≤ A000120(n)`
(`2, 1, 2, 6, 1, 1, 2, 3, 3, 1, 1, 4, …`). Conjecture: `a(n)` exists for every `n ≥ 1`
(the entry notes this is equivalent to the Collatz `3x+1` conjecture).

Conventions:
* A006519(m) is the highest power of `2` dividing `m`, so `f(2n+1)` is the odd part of
  `3n+2 = (3(2n+1)+1)/2`. Here `f` is defined on all of `ℕ` by
  `f m = oddPart (3 * (m / 2) + 2)`; on odd `m = 2n+1` this is the entry's `f`, and odd numbers
  are mapped to odd numbers, so all iterates of `2n+1` are odd.
* `oddPart t = t / 2^(t.factorization 2)`.
* A000120(x) is the binary weight (number of `1`s in binary): `(Nat.digits 2 x).sum`.
* "`a(n)` exists" means: some `k ≥ 0` satisfies the inequality (`k = 0` never does, since the
  weight of `2n+1` exceeds that of `n` by one).
-/

namespace OMA.S_oeis_a159885

/-- The odd part of `t`. -/
def oddPart (t : ℕ) : ℕ :=
  t / 2 ^ t.factorization 2

/-- The map `f(2n+1) = (3n+2)/A006519(3n+2)`, extended to all of `ℕ`. -/
def f (m : ℕ) : ℕ :=
  oddPart (3 * (m / 2) + 2)

/-- A000120: the binary weight. -/
def binWeight (x : ℕ) : ℕ :=
  (Nat.digits 2 x).sum

/-- For every `n ≥ 1` some iterate `f^k(2n+1)` has binary weight at most that of `n`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, binWeight (f^[k] (2 * n + 1)) ≤ binWeight n := by
  sorry

end OMA.S_oeis_a159885
