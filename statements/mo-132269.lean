import Mathlib

/-!
# An elementary expression for `₃F₂(1, 1, 9/4; 2, 2; -1)`

Source: https://mathoverflow.net/questions/132269
Credit: @jarrettbranch

Let `S = Σ_{n≥1} (-1)^n Γ(5/4 + n)/(n^2 Γ(n))` (`= -(5/16) Γ(1/4) ₃F₂(1, 1, 9/4; 2, 2; -1)`). The
asker conjectures
*`S = (Γ(1/4)/16) (8·8^{1/4} - 16 - ln((24 √(69708 + 49291√2) + 3168√2 + 4481)/4096)
+ arctan(24 √(49291√2 - 13260)/6913))`*.

Conventions:
* The terms are of size `n^{-3/4}`, so the series converges only conditionally; `S` is the limit of
  the partial sums `Σ_{n=1}^N`. `Γ` is `Real.Gamma`, `ln` is `Real.log`, `8^{1/4}` is a real power.
* `main` states that the partial sums tend to the conjectured value.
-/

namespace OMA.S_mo_132269

open Filter Topology

/-- The `n`-th term of `S`. -/
noncomputable def term (n : ℕ) : ℝ :=
  (-1) ^ n * Real.Gamma (5 / 4 + n) / ((n : ℝ) ^ 2 * Real.Gamma n)

/-- The conjectured closed form. -/
noncomputable def closedForm : ℝ :=
  Real.Gamma (1 / 4) / 16 * (8 * (8 : ℝ) ^ ((1 : ℝ) / 4) - 16 -
    Real.log ((24 * Real.sqrt (69708 + 49291 * Real.sqrt 2) + 3168 * Real.sqrt 2 + 4481) / 4096) +
    Real.arctan (24 * Real.sqrt (49291 * Real.sqrt 2 - 13260) / 6913))

/-- The conjecture of mo-132269. -/
theorem main : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, term n) atTop (𝓝 closedForm) := by
  sorry

end OMA.S_mo_132269
