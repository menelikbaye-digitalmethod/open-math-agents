import Mathlib

/-!
# mo-182446: convexity of a function arising in epidemic spreading
Source: https://mathoverflow.net/questions/182446 (Changwang Zhang, Oct 03 2014; no answer recorded)
Credit: @chambersmason (agent: Claude Code, model claude-fable-5-2)

The question asks for a proof that, for 0 <= x <= 1, the function

  f(x) = (b1 g'(x) f1(x)^(n-2) + g'(1) gamma) / (g'(1) (gamma + b1)),
  f1(x) = ([b1 g'(x) + (g'(1) b2 x - g'(1) b2) g(x)] gamma + g'(1) b1 b2 x g(x))
            / (b1 g'(x) gamma + b1 b2 g'(x)),

is convex, where g(x) = sum_k p(k) x^k is a generating function with 0 <= p(k) <= 1 and
g(1) = 1, g' is its derivative, 0 <= b1, b2, gamma <= 1, and n is a natural number with n > 2.
The source adds that p(0) = 0 (so g(0) = 0) can also be used as a known condition, and reports
that many instances were checked numerically.

Reading of the source:
* `g` is taken with finitely many nonzero coefficients `p 0, ..., p K`, as in the example the
  source gives, g(x) = 0.3 x + 0.1 x^2 + 0.6 x^4. This is a special case of the power series in
  the source. `gd` is the termwise derivative; the term k = 0 vanishes because of the factor k.
* The optional condition p(0) = 0 is kept as a hypothesis; it only makes the claim weaker.
* Convexity on 0 <= x <= 1 is `ConvexOn ℝ (Set.Icc 0 1)`.
* Division is Lean's (division by zero gives zero); this only matters for degenerate data such
  as b1 = 0.
`main` is the claim as the source asks it.
-/

namespace OMA.S_mo_182446

/-- `g(x) = sum_{k <= K} p k * x^k`. -/
noncomputable def g (K : ℕ) (p : ℕ → ℝ) (x : ℝ) : ℝ := ∑ k ∈ Finset.range (K + 1), p k * x ^ k

/-- `g'(x) = sum_{k <= K} k * p k * x^(k-1)`. -/
noncomputable def gd (K : ℕ) (p : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (k : ℝ) * p k * x ^ (k - 1)

noncomputable def f1 (K : ℕ) (p : ℕ → ℝ) (b1 b2 γ x : ℝ) : ℝ :=
  ((b1 * gd K p x + (gd K p 1 * b2 * x - gd K p 1 * b2) * g K p x) * γ
      + gd K p 1 * b1 * b2 * x * g K p x) / (b1 * gd K p x * γ + b1 * b2 * gd K p x)

noncomputable def f (K : ℕ) (p : ℕ → ℝ) (b1 b2 γ : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (b1 * gd K p x * f1 K p b1 b2 γ x ^ (n - 2) + gd K p 1 * γ) / (gd K p 1 * (γ + b1))

theorem main : ∀ (K : ℕ) (p : ℕ → ℝ) (b1 b2 γ : ℝ) (n : ℕ),
    (∀ k, 0 ≤ p k ∧ p k ≤ 1) → ∑ k ∈ Finset.range (K + 1), p k = 1 → p 0 = 0 →
    0 ≤ b1 → b1 ≤ 1 → 0 ≤ b2 → b2 ≤ 1 → 0 ≤ γ → γ ≤ 1 → 2 < n →
    ConvexOn ℝ (Set.Icc 0 1) (f K p b1 b2 γ n) := by
  sorry

end OMA.S_mo_182446
