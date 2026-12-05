import Mathlib

/-!
# Proving that a quotient of hypergeometric functions is smaller than a certain function

Source: https://mathoverflow.net/questions/353602 (Rafa, 26 February 2020)
Credit: @sobrien032

Question (MathOverflow 353602). The asker writes: "Im trying to prove that
$\forall w \in (0,1), \forall k \in \left(0,\frac{1}{5}\right)$:
$$h_k(w) = \left[\frac{_2F_1\left(\frac{3}{2},1+\frac{1}{k};\frac{1}{2}+\frac{1}{k};\frac{1-w}{1+w} \right) }{_2F_1\left(\frac{1}{2},1+\frac{1}{k};\frac{1}{2}+\frac{1}{k};\frac{1-w}{1+w} \right) } \cdot \frac{1}{1+w}\left(\frac{k}{k-1} + w(1-w) \right)\right] -1 <0 $$"
and then "Numerically I can see that the function between square brackets actually fulfills that
$\forall w \in (0,1), \forall k \in \left(0,\frac{1}{5}\right)$:
$$ h_k(w)+1 < \frac{1-w}{2} < \frac{1}{2}$$
Of course if you can prove the second identity you obviously have the first (and room to spare)."

`main` states the affirmative answer to both claims: for every real `w ∈ (0,1)` and every real
`k ∈ (0,1/5)`, (1) `h_k(w) < 0`, the inequality the asker is trying to prove, and (2) the chain
`h_k(w) + 1 < (1-w)/2 < 1/2`, the stronger inequality the asker observed numerically (its
second link `(1-w)/2 < 1/2` is elementary but is stated as written).

Definitions and conventions:
* `₂F₁(a, b; c; x)` is Mathlib's Gauss hypergeometric function `ordinaryHypergeometric a b c x`,
  the sum of the series `∑ₙ (a)ₙ (b)ₙ / ((c)ₙ n!) xⁿ`, with the rising factorials `(a)ₙ` given by
  `ascPochhammer`. All parameters and the argument are real (`𝕂 = 𝔸 = ℝ`), because every
  quantity in the question is real.
* No junk values occur. For `w ∈ (0,1)` the argument `z = (1-w)/(1+w)` lies in `(0,1)`, inside
  the radius of convergence `1`. The parameters `3/2, 1/2, 1 + 1/k, 1/2 + 1/k` are positive,
  so the Gauss series converges and Mathlib's value is its sum. The denominator series has
  constant term `1` and nonnegative terms, so it is at least `1`, and the quotient is a genuine
  quotient. Also `1 + w ≠ 0` and `k - 1 ≠ 0` on the stated ranges.
* `h k w` is the displayed formula verbatim: the quotient of the two `₂F₁` values, times
  `1/(1+w)`, times `(k/(k-1) + w(1-w))`, minus `1` (the bracket is everything before `- 1`).
* The ranges are the open intervals `(0,1)` and `(0,1/5)` (`Set.Ioo`), and all inequalities are
  strict, as in the question.
* Not stated: the limit `lim_{k → 0} (h_k(w) + 1) = (1-w)/2` and the expansion of the quotient
  in powers of `k`, which the asker reports having proved already (background, not the claim
  asked about); and monotonicity of `h_k(w)` in `k`, which is only mentioned as an approach the
  asker could not complete.
-/

namespace OMA.S_mo_353602

/-- The function `h_k(w)` of the question:
`₂F₁(3/2, 1+1/k; 1/2+1/k; (1-w)/(1+w)) / ₂F₁(1/2, 1+1/k; 1/2+1/k; (1-w)/(1+w))
  · (1/(1+w)) · (k/(k-1) + w(1-w)) - 1`. -/
noncomputable def h (k w : ℝ) : ℝ :=
  ordinaryHypergeometric (3 / 2 : ℝ) (1 + 1 / k) (1 / 2 + 1 / k) ((1 - w) / (1 + w)) /
      ordinaryHypergeometric (1 / 2 : ℝ) (1 + 1 / k) (1 / 2 + 1 / k) ((1 - w) / (1 + w)) *
    (1 / (1 + w) * (k / (k - 1) + w * (1 - w))) - 1

/-- For all `w ∈ (0,1)` and `k ∈ (0,1/5)`: `h_k(w) < 0`, and `h_k(w) + 1 < (1-w)/2 < 1/2`. -/
theorem main : ∀ w : ℝ, w ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℝ, k ∈ Set.Ioo (0 : ℝ) (1 / 5) →
    h k w < 0 ∧ (h k w + 1 < (1 - w) / 2 ∧ (1 - w) / 2 < 1 / 2) := by
  sorry

end OMA.S_mo_353602
