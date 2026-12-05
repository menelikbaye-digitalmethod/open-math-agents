import Mathlib

namespace OMA.S_oeis_a398795

def trace (q : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, x => (x, 0)
  | n+1, x =>
    let r := x % 2
    let z := if r = 0 then x / 2 else (q*x+1) / 2
    let t := trace q n z
    (t.1, t.2 + r)

def mergingCount (q n : ℕ) : ℕ :=
  ((List.range (2^n)).filter fun r => decide (trace q n r = trace q n (r+1))).length

/-- The affine extension of the two same-parity branches. Growth on a
branch is the change in the difference between inputs on that branch. -/
def branch (q : ℕ) (odd : Bool) (x : ℚ) : ℚ :=
  if odd then (q*x+1)/2 else x/2

def meanChange (q : ℕ) (x y : ℚ) : ℚ :=
  ((branch q false y - branch q false x) + (branch q true y - branch q true x)) / 2

theorem main :
    (∀ q : ℕ, ∀ x y : ℚ, x ≠ y →
      meanChange q x y = ((1 + (q : ℚ))/4) * (y-x) ∧
      (meanChange q x y = y-x ↔ q = 3)) ∧
    (∃ n : ℕ, 1 ≤ n ∧ mergingCount 5 n < mergingCount 7 n ∧
      mergingCount 7 n < mergingCount 3 n) := by
  sorry

end OMA.S_oeis_a398795
