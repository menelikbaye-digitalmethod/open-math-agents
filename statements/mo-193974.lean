import Mathlib

/-!
# For which rational values of $c$ and $d$ are the numbers $\sin(\pi c)$, $\sin(\pi d)$ and $1$ linearly dependent over $\mathbb{Q}$?

Source: https://mathoverflow.net/questions/193974
Credit: @faddat

The question asks: 'For which rational values of c and d are the numbers sin(pi c), sin(pi d) and 1
linearly dependent over Q?' and then poses the precise

'Question 2: If we restrict to rational values 0 < c, d < 1/2 and demand c, d != 1/6, do we achieve
such a rational dependence only if c = d?'

We formalise Question 2 exactly as asked. The rational numbers `c d : ℚ` are cast to `ℝ` inside
`Real.sin (Real.pi * c)`. Linear dependence over `ℚ` of the three real numbers `sin (π c)`,
`sin (π d)`, `1` is spelled out as the existence of rational coefficients `p q r`, not all zero, with
`p * sin (π c) + q * sin (π d) + r * 1 = 0`. The asked claim is that, for rational `c, d` strictly
between `0` and `1/2` and both different from `1/6`, such a dependence forces `c = d`.
-/

namespace OMA.S_mo_193974

/-- Question 2: for rational `0 < c, d < 1/2` with `c, d ≠ 1/6`, a `ℚ`-linear dependence between
`sin (π c)`, `sin (π d)` and `1` occurs only if `c = d`. -/
theorem main : ∀ c d : ℚ, 0 < c → c < 1 / 2 → 0 < d → d < 1 / 2 → c ≠ 1 / 6 → d ≠ 1 / 6 →
    (∃ p q r : ℚ, (p ≠ 0 ∨ q ≠ 0 ∨ r ≠ 0) ∧
      (p : ℝ) * Real.sin (Real.pi * (c : ℝ)) + (q : ℝ) * Real.sin (Real.pi * (d : ℝ)) + (r : ℝ) = 0) →
    c = d := by
  sorry

end OMA.S_mo_193974
