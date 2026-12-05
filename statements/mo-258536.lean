import Mathlib

/-!
# The Kasteleyn-Temperley-Fisher numbers K_r(n): the stated example K_1(n) = 1

The question defines, for r >= 1 and n >= 1,
`K_r(n) = prod_{l_1=1}^n ... prod_{l_r=1}^n (4 cos^2(pi l_1/(2n+1)) + ... + 4 cos^2(pi l_r/(2n+1)))`
and states as an example that `K_1(n) = 1`.

Formalized here: the definition of `K_r(n)` (as a product over all tuples `(l_1,...,l_r)` in
`{1,...,n}^r`) and the example `K_1(n) = 1` for every `n`. The asymptotics asked about for `r >= 3`,
and the quoted asymptotic `K_2(n) ~ exp(4 G n^2 / pi)`, are not formalized.

Source: https://mathoverflow.net/questions/258536
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_258536

/-- `K_r(n)`: the product over all `(l_1, ..., l_r) ∈ {1..n}^r` of
`4 cos²(π l_1/(2n+1)) + ... + 4 cos²(π l_r/(2n+1))`. -/
noncomputable def K (r n : ℕ) : ℝ :=
  ∏ l ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc 1 n),
    ∑ j : Fin r, 4 * Real.cos (Real.pi * (l j : ℝ) / (2 * n + 1)) ^ 2

theorem main : ∀ n : ℕ, K 1 n = 1 := by sorry

end OMA.S_mo_258536
