import Mathlib

namespace OMA.S_mo_429059

def Liouville (n : ℕ) : ℤ := (-1 : ℤ) ^ n.primeFactorsList.length

/-- With the cutoffs from part (b), every prime factor of `n` must lie in
the interval from the roughness cutoff to the smoothness cutoff. -/
def SmoothAndRough (n : ℕ) : Prop :=
  3 ≤ n ∧ ∀ p : ℕ, p.Prime → p ∣ n →
    Real.exp ((Real.log (n : ℝ)) ^ ((1 : ℝ) / 4)) ≤ (p : ℝ) ∧
    (p : ℝ) ≤ (n : ℝ) ^ (1 / Real.log (Real.log (n : ℝ)))

/-- The infinitude question for each Liouville sign in part (b) of
Helfgott's post. This also implies the infinitude statements with only
the smoothness condition in part (a).
Source: https://mathoverflow.net/questions/429059/average-of-lambdan1-for-n-smooth-or-smooth-and-rough-what-follows -/
theorem main :
    Set.Infinite {n : ℕ | SmoothAndRough n ∧ Liouville (n + 1) = 1} ∧
    Set.Infinite {n : ℕ | SmoothAndRough n ∧ Liouville (n + 1) = -1} := by
  sorry

end OMA.S_mo_429059
