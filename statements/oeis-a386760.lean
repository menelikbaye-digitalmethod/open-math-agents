import Mathlib

/-!
# Tuenter's bounded-deviation conjecture for A386760

For k ≥ 2, A386760 gives the exact rotation coding for the integers k
where Lucas L(k) has more decimal digits than Fibonacci F(k).
A386758 and A060384 give the corresponding separate digit-length formulas.
We count the hit at k=j+2 at its one-based rank among indices at least two.

Sources: https://oeis.org/A386760, https://oeis.org/A386758, https://oeis.org/A060384.
Credit: Hans J. H. Tuenter (conjecture).
-/
namespace OMA.S_oeis_a386760

noncomputable def alpha : ℝ := Real.log Real.goldenRatio / Real.log 10
noncomputable def beta : ℝ := Real.log 5 / (2*Real.log 10)

def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n+2 => lucas n + lucas (n+1)

/-- A positive power of ten separates the two numbers exactly when their
positive decimal digit lengths differ. The actual index is j+2. -/
def hit (j : ℕ) : Prop :=
  ∃ d : ℕ, Nat.fib (j+2) < 10^(d+1) ∧ 10^(d+1) ≤ lucas (j+2)

noncomputable def count (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter hit).card

theorem main : ∃ c : ℝ, ∀ j : ℕ, hit j →
    |((j:ℝ)+2) - (count (j+1):ℝ)/beta| < c := by sorry

end OMA.S_oeis_a386760
