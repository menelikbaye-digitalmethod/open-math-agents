import Mathlib
/-! # Berry-Esseen result for triangular arrays
https://mathoverflow.net/questions/154666

Counterexample to unconditional convergence: row n+1 consists of n+1 independent
Bernoulli trials. Their sum has the binomial probability mass function. -/
namespace OMA.S_mo_154666
open Filter Topology
noncomputable def p (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)^2
noncomputable def cdf (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n+2), if ((k : ℝ) - (n+1) * p n) / Real.sqrt ((n+1)*p n*(1-p n)) ≤ x then (Nat.choose (n+1) k : ℝ) * p n ^ k * (1-p n)^(n+1-k) else 0
 theorem main : ¬ Tendsto (fun n => cdf n 0) atTop (𝓝 (1/2 : ℝ)) := by sorry
end OMA.S_mo_154666
