import Mathlib

/-!
# OEIS A333819: least q > 0 with phi(q) + phi(r) = 2n

Source: https://oeis.org/A333819
Credit: Sudharsan Rajendiran

A333819(n) is the least integer `q > 0` such that for some integer `r`, `φ(q) + φ(r) = 2n` (offset 1).
Paul Erdős and Leo Moser conjectured that for any even number `2n` there exist integers `q`
and `r` with `φ(q) + φ(r) = 2n`, where `φ` is Euler's totient function; this is exactly the
statement that the sequence is defined for every `n`. We state it for every `n ≥ 1`.

Conventions: `q` and `r` are positive integers and `φ` is `Nat.totient`.
-/

namespace OMA.S_oeis_a333819

theorem main : ∀ n ≥ 1, ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  sorry

end OMA.S_oeis_a333819
