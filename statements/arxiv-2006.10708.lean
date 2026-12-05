import Mathlib

/-!
# The counting identity for the sawtooth function on a symmetric point set

Source: https://arxiv.org/abs/2006.10708, Lemma 2 (Stefan Steinerberger, "Polynomials with Zeros
on the Unit Circle: Regularity of Leja Sequences")

Let f(x) = 1/2 - {x}, where {x} is the fractional part, a 1-periodic function. Let
x_1, ..., x_N be a symmetric set in [0, 1]: N is even and the points come in consecutive pairs
with x_{2k+2} = 1 - x_{2k+1}. Then for every 0 < x < 1 the sum of f(x - x_k) over 1 ≤ k ≤ N equals
the number of indices k with x_k ≤ x, minus N x.

Modelling notes. The paper indexes the points from 1, so its pairs are (x_1, x_2), (x_3, x_4), ...;
here the points are `x 0, ..., x (2 * m - 1)` with `x (2 * k + 1) = 1 - x (2 * k)` for `k < m`,
and N = 2 * m. As in the paper the points are counted with multiplicity (by index), so a pair may
be the doubled point 1/2, and the count uses the non-strict inequality `x k ≤ t`, which is the
version valid also when `t` is one of the points. The paper's point sets lie in the unit interval
`[0, 1]`, which is the first hypothesis. This is an auxiliary lemma proved in the paper; the
paper's open questions on the regularity of Leja sequences are not what is stated here.
-/

namespace OMA.S_arxiv_2006_10708

/-- The 1-periodic sawtooth function `f(x) = 1/2 - {x}` of the paper. -/
noncomputable def f (x : ℝ) : ℝ := 1 / 2 - Int.fract x

theorem main : ∀ (m : ℕ) (x : ℕ → ℝ),
    (∀ i < 2 * m, x i ∈ Set.Icc (0 : ℝ) 1) →
    (∀ k < m, x (2 * k + 1) = 1 - x (2 * k)) →
    ∀ t : ℝ, 0 < t → t < 1 →
      ∑ k ∈ Finset.range (2 * m), f (t - x k) =
        (((Finset.range (2 * m)).filter (fun k => x k ≤ t)).card : ℝ) - (2 * m : ℕ) * t := by
  sorry

end OMA.S_arxiv_2006_10708
