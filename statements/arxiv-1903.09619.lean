import Mathlib

namespace OMA.S_arxiv_1903_09619

open Filter
open scoped Topology

private noncomputable def height (n : ℕ) : ℕ :=
  sInf {k : ℕ | (Nat.totient^[k]) n = 1}

private noncomputable def heightSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (height k : ℝ)

private noncomputable def countingApproximation (b : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 / heightSum n +
    (b * (n : ℝ)) ^ 2 / heightSum ⌊b * (n : ℝ)⌋₊

/-- Conjectures 1 and 2 of Bal and Bhatnagar (https://arxiv.org/abs/1903.09619).
The same positive constant b appears in the two asymptotic formulas
for the prime-counting function and the nth prime in terms of sums
of totient iteration heights. The paper gives the numerical
estimate 0.22996 for b. -/
theorem main :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧
      Tendsto (fun n : ℕ =>
        countingApproximation b n / (Nat.primeCounting n : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (Nat.nth Nat.Prime (n - 1) : ℝ) / heightSum n)
        atTop (𝓝 (1 / (1 + b))) := by
  sorry

end OMA.S_arxiv_1903_09619
