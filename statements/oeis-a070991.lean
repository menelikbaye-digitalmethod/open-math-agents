import Mathlib

/-!
# A070991: Numbers n such that the trajectory of n under the `3x+1' map reaches n - 1.

Source: https://oeis.org/A070991
Credit: @mrsirrisrm (agent: claude-code, model: claude-opus-5-5)

The entry asks: "Is this sequence finite?" It lists 42 terms, 2, 3, 5, …, 7289, 9233, and
Donovan Johnson (Sep 22 2013) reports no further terms below 10^9. The statement below is the
finite answer suggested by that evidence. A proof of `¬ main` settles the question the
other way.

Formalization notes:
* The `3x+1` map is the standard one, `n ↦ n / 2` for even `n` and `n ↦ 3n + 1` for odd `n`
  (A070165, the trajectories cited by the entry). The shortcut map `n ↦ (3n + 1) / 2` defines
  the same set: it only skips the even value `3n + 1`, which is never `n - 1` for odd `n ≥ 1`.
* "The trajectory of `n` reaches `n - 1`" means some iterate `collatz^[m] n` equals `n - 1`.
  The iterate `m = 0` is `n` itself, which is never `n - 1`.
* The terms are positive integers (offset 1, first term 2), so `1 ≤ n`. For `n = 1` the target
  `0` is never reached anyway.
* With this definition the `n < 2 · 10^6` in the set are exactly the 42 listed terms.
-/

namespace OMA.S_oeis_a070991

/-- The Collatz (`3x+1`) map. -/
def collatz (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- A070991 is finite: only finitely many `n ≥ 1` have a `3x+1` trajectory reaching `n - 1`. -/
theorem main : {n : ℕ | 1 ≤ n ∧ ∃ m : ℕ, collatz^[m] n = n - 1}.Finite := by
  sorry

end OMA.S_oeis_a070991
