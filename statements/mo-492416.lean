import Mathlib

/-!
# Null space of infinite-dimensional matrix

Source: https://mathoverflow.net/questions/492416
Credit: @pankajarm

What is stated: for the concrete system in the question, with
`c_{a,b}(n) = 2^a * binom(n,a) - 2^b * binom(n,b)`, the sequence `f(n) = (1/3)^n` is a (nonzero)
solution: for all `a, b` the series `sum_{n ≥ 0} c_{a,b}(n) * f(n)` converges and its sum is `0`.
Reading choices: the infinite sum is read as `HasSum` over the natural numbers in the reals
(unconditional convergence to the stated value). The question takes `a, b` positive integers; the
statement holds for all natural `a, b`, zero included, which contains the asked range. The question
asks `what is f(n)?` and says a nontrivial solution exists; the statement exhibits one in closed
form. Each of the sums `sum_n 2^a * binom(n,a) / 3^n` equals `3/2`, independent of `a`.
Asks left out: uniqueness of `f` is not claimed (for positive `a, b` the value `f(0)` is free in any
case), and the general questions (a criterion for a general infinite matrix, other sequences
`c_{a,b}`) are not covered.
How it is settled: proved in the proof file from the negative binomial series
`sum_n binom(n+k,k) r^n = 1/(1-r)^(k+1)` at `r = 1/3`.
-/

namespace OMA.S_mo_492416

theorem main : ∀ a b : ℕ,
    HasSum (fun n : ℕ => ((2 : ℝ) ^ a * (n.choose a : ℝ) - (2 : ℝ) ^ b * (n.choose b : ℝ))
      * (1 / 3 : ℝ) ^ n) 0 := by sorry

end OMA.S_mo_492416
