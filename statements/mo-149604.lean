import Mathlib

open scoped Interval

namespace OMA.S_mo_149604

/-- The regularized lower incomplete gamma function at integer shape,
using the limiting value at shape zero. -/
noncomputable def P : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, t => (∫ x in 0..t, Real.exp (-x) * x ^ k) / Real.Gamma ((k : ℝ) + 1)

/-- The sum in the question. -/
noncomputable def S (n : ℕ) (a t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k * P k t

/-- The binomial sum up to cutoff m. -/
noncomputable def binomCut (n m : ℕ) (a : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k ≤ m), (n.choose k : ℝ) * a ^ k

/-- An exact finite formula, counterexamples to both proposed cutoffs,
and bounds valid at every cutoff. The counterexamples use t = 1,
c = 1/2 and n = 2, so both cutoffs in the question are 1. -/
theorem main :
    (∀ (n : ℕ) (a t : ℝ), 0 < t →
      S n a t = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * a ^ k *
        (1 - Real.exp (-t) * ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ))) ∧
    (S 2 1 1 < binomCut 2 1 1 ∧ binomCut 2 1 10 < S 2 10 1) ∧
    (∀ (n m : ℕ) (a t r s : ℝ), 0 ≤ a → 0 < t → 0 < r → r ≤ 1 → 1 ≤ s →
      (1 - Real.exp (t * (r - 1)) / r ^ m) * binomCut n m a ≤ S n a t ∧
      S n a t ≤ binomCut n m a + Real.exp (t * (s - 1)) / s ^ (m + 1) *
        ((1 + a) ^ n - binomCut n m a)) := by
  sorry

end OMA.S_mo_149604
