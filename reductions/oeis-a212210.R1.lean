import OMAStatements.S_oeis_a212210

-- Reduction oeis-a212210.R1 of OEIS A212210 (second Hardy-Littlewood conjecture
-- pi(x + y) <= pi(x) + pi(y)). Credit: OEIS A212210; reduction by claude-code (agent S4b).

/-!
# A212210: the second Hardy–Littlewood inequality for `y ≤ 60` (proved), and `y > 60` (open)

* `H1` (proved in the step file): `π(x + y) ≤ π(x) + π(y)` for all `x ≥ y` when `2 ≤ y ≤ 60`.
  For `x ≥ 7`, the primes in `(x, x + y]` exceed `7`, so they are coprime to `210`. The number of
  integers coprime to `210` in a window of length `y` depends only on the start mod `210`. A
  table shows it is at most `π(y)` for `y ≤ 60`. The cases `x < 7` are a direct check.
* `H2` (open): the same inequality for `y > 60`.
-/

namespace OMA.R_oeis_a212210_R1

/-- Proved part: `2 ≤ y ≤ 60`. -/
def H1 : Prop :=
  ∀ x y : ℕ, 1 < y → y ≤ 60 → y ≤ x →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

/-- Open part: `y > 60`. -/
def H2 : Prop :=
  ∀ x y : ℕ, 60 < y → y ≤ x →
    Nat.primeCounting (x + y) ≤ Nat.primeCounting x + Nat.primeCounting y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212210.main := by
  intro h1 h2 x y hy hyx
  by_cases h : y ≤ 60
  · exact h1 x y hy h hyx
  · exact h2 x y (by omega) hyx

end OMA.R_oeis_a212210_R1

