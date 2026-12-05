import Mathlib

/-!
# Smooth majorant and minorant of the indicator of [0,1] (Lemma on smooth approximations, arXiv 1901.04855)

Source: https://arxiv.org/abs/1901.04855 (Aled Walker, Linear inequalities in primes, Section on smooth
functions, the Lemma labelled Lemma smooth approximations, the first lemma of that section)

> Let delta be a real number in the range 0 < delta < 1. Then there exist two smooth functions
> f^{+delta}, f^{−delta} : R -> [0,1], with f^{+delta}, f^{−delta} in C(delta), satisfying
> 1_{[delta, 1−delta]}(x) ≤ f^{−delta}(x) ≤ 1_{[0,1]}(x) ≤ f^{+delta}(x) ≤ 1_{[−delta, 1+delta]}(x)
> for all x in R.

Here, in the paper, for a compactly supported smooth F, Rad(F) is the smallest R with F supported on
[−R,R]^d, d_j(F) is the maximum over R^d of the absolute values of the partial derivatives of order j,
and C(P) is the set of those smooth functions F for which d(F), Rad(F), d_0(F), d_1(F), ... can be
bounded above by quantities that depend only on the elements of P.

What is stated: the lemma for every delta in (0,1). Since the two functions are chosen for each delta,
membership in C(delta) (bounds depending only on delta) is stated as: each function is smooth, has compact
support, and each of its derivatives is bounded on R. No explicit dependence of these bounds on delta
(such as a power of 1/delta) is claimed, as none is claimed in the lemma. That the values lie in [0,1]
follows from the displayed chain of inequalities.

Conventions: smooth = `ContDiff ℝ n` for every natural number n; the j-th derivative is `iteratedDeriv j`;
the indicator 1_A is `Set.indicator A (fun _ => 1)`; intervals are `Set.Icc` (for delta > 1/2 the
interval [delta, 1−delta] is empty, as in the source).
-/

namespace OMA.S_arxiv_1901_04855

theorem main : ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ fp fm : ℝ → ℝ,
      (∀ n : ℕ, ContDiff ℝ n fp) ∧ (∀ n : ℕ, ContDiff ℝ n fm) ∧
      HasCompactSupport fp ∧ HasCompactSupport fm ∧
      (∀ j : ℕ, ∃ B : ℝ, ∀ x, |iteratedDeriv j fp x| ≤ B) ∧
      (∀ j : ℕ, ∃ B : ℝ, ∀ x, |iteratedDeriv j fm x| ≤ B) ∧
      ∀ x : ℝ,
        (Set.Icc δ (1 - δ)).indicator (fun _ => (1 : ℝ)) x ≤ fm x ∧
        fm x ≤ (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ∧
        (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) x ≤ fp x ∧
        fp x ≤ (Set.Icc (-δ) (1 + δ)).indicator (fun _ => (1 : ℝ)) x := by
  sorry

end OMA.S_arxiv_1901_04855
