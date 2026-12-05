import Mathlib

/-!
# OEIS A197877: smallest m such that A096535(m) = n

Source: https://oeis.org/A197877
Credit: Sudharsan Rajendiran

A197877(n) is the smallest number `m` such that A096535(m) = n, where A096535 is defined by
`a(0) = a(1) = 1` and `a(n) = (a(n-1) + a(n-2)) mod n`. The entry refers to the first conjecture
in A096535 (Klaus Brockhaus): all numbers appear infinitely often, i.e. for every `k ≥ 0` and every
frequency `f > 0` the value `k` occurs at least `f` times. (In particular A197877 is defined for
all `n`.) We state: for every `k`, the set of indices `i` with A096535(i) = k is infinite.

Conventions: A096535 is defined by structural recursion on `ℕ`, with `a (n + 2)` computed
modulo `n + 2`.
-/

namespace OMA.S_oeis_a197877

/-- A096535: `a(0) = a(1) = 1`, `a(n) = (a(n-1) + a(n-2)) mod n`. -/
def A096535 : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (A096535 (n + 1) + A096535 n) % (n + 2)

theorem main : ∀ k : ℕ, Set.Infinite {i : ℕ | A096535 i = k} := by
  sorry

end OMA.S_oeis_a197877
