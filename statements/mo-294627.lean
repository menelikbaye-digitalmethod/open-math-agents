import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Question on a generalized Dirichlet series

Source: https://mathoverflow.net/questions/294627
Credit: @yhay81

The source considers `S(x) = ∑_{(n,m) ∈ ℤ²} e^{-x √(n² + m²)}` and states: "It is not hard to show
that this series converges for `x > 0`." That claim is stated here: for every real `x > 0` the
family `(n, m) ↦ e^{-x √(n² + m²)}` over `ℤ × ℤ` is summable (the terms are positive, so this is
absolute convergence, independent of the order of summation).

Not stated here: the source's question of solving `2 S(2x) = S(x)`, and its claimed equivalence
with `∑_{gcd(n,m)=1} 1/(1 + e^{x √(n²+m²)}) = 1`.
-/

namespace OMA.S_mo_294627

/-- The lattice sum `∑_{(n,m) ∈ ℤ²} e^{-x √(n² + m²)}` converges for every `x > 0`. -/
theorem main :
    ∀ x : ℝ, 0 < x →
      Summable (fun q : ℤ × ℤ => Real.exp (-x * Real.sqrt ((q.1 : ℝ) ^ 2 + (q.2 : ℝ) ^ 2))) := by
  sorry

end OMA.S_mo_294627
