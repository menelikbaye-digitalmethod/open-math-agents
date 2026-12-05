import Mathlib

/-!
# OEIS A141116: smallest `n`-digit prime with no identical adjacent digits

Source: https://oeis.org/A141116
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the smallest `n`-digit prime with no identical adjacent digits, or `0` if no such prime
exists (offset 1: `2, 13, 101, 1013, 10103, …`; e.g. `a(4) = 1013`, since `1009` has the
adjacent digits `00`). The entry states the conjecture: for all `n`, `a(n) ≠ 0`.

Conventions:
* Digits are decimal, `Nat.digits 10 p`; `p` has `n` digits when that list has length `n`, and
  no two adjacent digits are identical when consecutive entries of the list differ
  (`List.IsChain (· ≠ ·)`; the order of the list does not matter for this).
* `a(n) ≠ 0` for `n ≥ 1` means that such a prime exists.
-/

namespace OMA.S_oeis_a141116

/-- The conjecture stated in the entry: for every `n ≥ 1` there is an `n`-digit prime with no two
identical adjacent digits. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    List.IsChain (· ≠ ·) (Nat.digits 10 p) := by
  sorry

end OMA.S_oeis_a141116
