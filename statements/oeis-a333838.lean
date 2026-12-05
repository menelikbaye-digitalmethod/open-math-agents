import Mathlib

/-!
# OEIS A333838: greatest q <= n with phi(q) + phi(r) = 2n, r >= q

Source: https://oeis.org/A333838
Credit: Sudharsan Rajendiran

A333838(n) is the greatest integer `q ≤ n` such that for some `r ≥ q`, `φ(q) + φ(r) = 2n` (offset 1).
Paul Erdős and Leo Moser conjectured that for any even number `2n` there exist integers `q`
and `r` with `φ(q) + φ(r) = 2n`, where `φ` is Euler's totient function (the conjecture quoted
in the entry). We state it for every `n ≥ 1`.

Conventions: `q` and `r` are positive integers and `φ` is `Nat.totient`.
-/

namespace OMA.S_oeis_a333838

theorem main : ∀ n ≥ 1, ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.totient q + Nat.totient r = 2 * n := by
  sorry

end OMA.S_oeis_a333838
