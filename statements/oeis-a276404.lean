import Mathlib

/-!
# OEIS A276404: A140100(n) - A140098(n)

Source: https://oeis.org/A276404
Credit: Sudharsan Rajendiran

A276404(n) = A140100(n) - A140098(n) (offset 1); it is conjectured to be always 0 or 1.

A140100 = `X(n)`: start with `Y(0) = 0`, `X(1) = 1`, `Y(1) = 2`. For `n > 1`, choose least positive
integers `Y(n) > X(n)` such that neither `Y(n)` nor `X(n)` appear in `{Y(k), 1 <= k < n}` or
`{X(k), 1 <= k < n}` and such that `Y(n) - X(n)` does not appear in `{Y(k) - X(k), 1 <= k < n}` or
`{Y(k) + X(k), 1 <= k < n}`. A140098 is the Beatty sequence `floor(n * (1 + 1/t))` with `t` the
tribonacci constant `1.83928675521416...`, the real root of `t^3 = t^2 + t + 1`.

Conventions: for every `Y` large enough the constraints on `Y(n)` hold, so the least choice is
`X(n)` = the least positive integer not used so far, and then `Y(n)` = the least admissible
`Y > X(n)`. The history is a list of pairs `(X(k), Y(k))`, newest first. The tribonacci constant is
given as any real `t > 1` with `t^3 = t^2 + t + 1` (there is exactly one). The difference is taken
in `ℤ`. We checked numerically that this reproduces the data of A140100 and A276404, and that the
difference is 0 or 1 for `n <= 3000`.
-/

namespace OMA.S_oeis_a276404

/-- The numbers used so far (all `X(k)` and `Y(k)`). -/
def used (l : List (ℕ × ℕ)) : Set ℕ := {m | ∃ p ∈ l, m = p.1 ∨ m = p.2}

/-- The forbidden differences: all `Y(k) - X(k)` and `Y(k) + X(k)` so far. -/
def forb (l : List (ℕ × ℕ)) : Set ℕ := {m | ∃ p ∈ l, m = p.2 - p.1 ∨ m = p.2 + p.1}

/-- The next `X`: the least positive integer not used so far. -/
noncomputable def nextX (l : List (ℕ × ℕ)) : ℕ := sInf {x | 0 < x ∧ x ∉ used l}

/-- The next `Y`: the least `y > x` not used, with `y - x` not forbidden. -/
noncomputable def nextY (l : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  sInf {y | x < y ∧ y ∉ used l ∧ y - x ∉ forb l}

/-- `hist k` is the list of pairs `(X(j), Y(j))` for `1 <= j <= k + 1`, newest first. -/
noncomputable def hist : ℕ → List (ℕ × ℕ)
  | 0 => [(1, 2)]
  | k + 1 =>
    let l := hist k
    (nextX l, nextY l (nextX l)) :: l

/-- A140100(n) = `X(n)` for `n >= 1`. -/
noncomputable def A140100 (n : ℕ) : ℕ := ((hist (n - 1)).headD (0, 0)).1

/-- A140098(n) = `floor(n * (1 + 1/t))` for a given value `t` of the tribonacci constant. -/
noncomputable def A140098 (t : ℝ) (n : ℕ) : ℤ := ⌊(n : ℝ) * (1 + 1 / t)⌋

theorem main :
    ∀ t : ℝ, 1 < t → t ^ 3 = t ^ 2 + t + 1 →
      ∀ n : ℕ, 1 ≤ n → (A140100 n : ℤ) - A140098 t n = 0 ∨ (A140100 n : ℤ) - A140098 t n = 1 := by
  sorry

end OMA.S_oeis_a276404
