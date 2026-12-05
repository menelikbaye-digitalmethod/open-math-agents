import Mathlib

/-! Source: https://mathoverflow.net/questions/467403 -/

open Set

namespace OMA.S_mo_467403

abbrev ExpSum := List (ℝ × ℝ)

noncomputable def eval (L : ExpSum) (t : ℝ) : ℝ :=
  (L.map fun p => p.1 * Real.exp (p.2 * t)).sum

def mul (L R : ExpSum) : ExpSum :=
  L.flatMap fun p => R.map fun q => (p.1 * q.1, p.2 + q.2)

noncomputable def scale (c : ℝ) (L : ExpSum) : ExpSum :=
  L.map fun p => (c * p.1, p.2)

def powers (L : ExpSum) : ℕ → ExpSum
  | 0 => [(1, 0)]
  | k + 1 => mul (powers L k) L

noncomputable def integralTerm (a b : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 * (if p.2 = 0 then b - a else
    (Real.exp (p.2 * b) - Real.exp (p.2 * a)) / p.2)

noncomputable def terms (A B : ExpSum) (M a b : ℝ) (k : ℕ) : ℝ :=
  ((mul (scale M⁻¹ (mul A B))
    (powers ((1, 0) :: scale (-M⁻¹) (mul B B)) k)).map (integralTerm a b)).sum

/-- A ratio of two exponential sums on a zero-free compact interval has a
convergent series whose terms are finite sums of elementary expressions. -/
theorem main : ∀ (A B : ExpSum) (a b : ℝ), a ≤ b →
    (∀ t ∈ Icc a b, eval B t ≠ 0) →
    ∃ M > 0, HasSum (terms A B M a b) (∫ t in a..b, eval A t / eval B t) := by sorry

end OMA.S_mo_467403
