import Mathlib

/-!
# Probability of a weighted sum of two independent binomials exceeding `k`

Source: https://mathoverflow.net/questions/478827
Credit: @koolkao

Question (EGT, MathOverflow 478827, 2024; CC BY-SA 4.0). Let `g, l ∈ (0,1)`, `g ≥ l`, and
`p ∈ [0,1]`. Let `X(k,1-p)` be a random variable with binomial distribution with parameters `k` and
`1-p`. Let `Y(k,p)` be a random variable with binomial distribution with parameters `k` and `p`. It
is given that `X(k,1-p)` and `Y(k,p)` are independent. Consider the function given by
`f_k(p) = ℙ((1+g) X(k,1-p) + l Y(k,p) > k)`.
Can we say that the function `f_k(p)` is strictly decreasing in `p`? Even if we can show this for
`g = l` that would be great. […]

`main` states that the answer is yes: for every `k ≥ 1` and all `g, l` as above, `f_k` is strictly
decreasing on `[0,1]`. A disproof is a choice of `k ≥ 1`, `g, l` where it is not.

Translation choices:
* `ℙ(B = j) = C(k,j) q^j (1-q)^(k-j)` for `B ~ Bin(k,q)` (`binPMF k q j`; Lean's `0 ^ 0 = 1`
  gives the right values at `q ∈ {0, 1}`);
* by independence, `f_k(p) = ∑_{x, y ≤ k} [(1+g) x + l y > k] ℙ(X = x) ℙ(Y = y)` (`f k g l p`);
* "strictly decreasing in `p`" is `StrictAntiOn (f k g l) (Set.Icc 0 1)`, `p ∈ [0,1]` being the
  source's range;
* interpretation: `k`, the number of trials of the two binomial distributions (the source leaves
  its range implicit), is read as a positive integer, `k ≥ 1`. For `k = 0` both variables are `0`,
  so `f_0 ≡ 0` is constant and cannot be strictly decreasing; that degenerate case says nothing
  about the question and is excluded.

Status: the question's only answer was judged incorrect by the asker; no accepted answer in
November 2026.
-/

namespace OMA.S_mo_478827

/-- `ℙ(B = j)` for `B ~ Bin(k, q)`. -/
noncomputable def binPMF (k : ℕ) (q : ℝ) (j : ℕ) : ℝ :=
  (k.choose j : ℝ) * q ^ j * (1 - q) ^ (k - j)

/-- `f_k(p) = ℙ((1+g) X + l Y > k)` for independent `X ~ Bin(k, 1-p)` and `Y ~ Bin(k, p)`. -/
noncomputable def f (k : ℕ) (g l p : ℝ) : ℝ :=
  ∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1),
    if (k : ℝ) < (1 + g) * x + l * y then binPMF k (1 - p) x * binPMF k p y else 0

/-- For `g, l ∈ (0,1)` with `g ≥ l` and every `k ≥ 1`, `f_k` is strictly decreasing on `[0,1]`. -/
theorem main :
    ∀ (k : ℕ), 1 ≤ k → ∀ (g l : ℝ), 0 < g → g < 1 → 0 < l → l < 1 → l ≤ g →
      StrictAntiOn (f k g l) (Set.Icc 0 1) := by
  sorry

end OMA.S_mo_478827
