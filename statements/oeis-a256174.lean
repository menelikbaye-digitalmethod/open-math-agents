import Mathlib

/-!
# OEIS A256174: boomerang fractions

Source: https://oeis.org/A256174
Credit: Sudharsan Rajendiran

A256174 (Boomerang Fractions): starting with 1, on the first step add `1/n`, and on subsequent
steps either add `1/n` or take the reciprocal; `a(n)` is the minimal number of steps needed to
return to 1 (offset 2). Chai Wah Wu (Apr 2015) notes that `a(b(b+1)) <= 2(b+1)` and that an
exhaustive search shows `a(b(b+1)) = 2(b+1)` for `b <= 12`, supporting the conjecture that this is
true for all `b`. We state: for every `b >= 1`, `a(b(b+1)) = 2(b+1)`.

Conventions: a sequence of steps is a list `w : List Bool` (`true` = add `1/n`, `false` = take
the reciprocal), applied left to right starting from `1 : ℚ` by `run n w`; the first step must be
an addition. `a n` is the `sInf` of the lengths of nonempty such lists returning to `1` (the set is
nonempty since `a(n) <= n^2`, as the entry explains). All values stay positive, so the reciprocal
of `0` never occurs.
-/

namespace OMA.S_oeis_a256174

/-- Apply the steps `w` starting from 1: `true` adds `1/n`, `false` takes the reciprocal. -/
def run (n : ℕ) (w : List Bool) : ℚ :=
  w.foldl (fun x op => if op then x + 1 / (n : ℚ) else x⁻¹) 1

/-- A256174(n): the minimal number of steps returning to 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k | ∃ w : List Bool, w.length = k ∧ w.head? = some true ∧ run n w = 1}

theorem main : ∀ b : ℕ, 1 ≤ b → a (b * (b + 1)) = 2 * (b + 1) := by
  sorry

end OMA.S_oeis_a256174
