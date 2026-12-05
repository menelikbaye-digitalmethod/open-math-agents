import Mathlib

/-!
# A root with negative derivative everywhere is unique

Source: https://arxiv.org/abs/2008.08510 (Pooja Agarwal and Kavita Ramanan, Invariant states of
hydrodynamic limits of randomized load balancing networks, Lemma C.1, the elementary lemma of
Appendix C, Uniqueness of the Invariant State when d = 2)

> Let $b<\infty$ and let $f$ be a function on $[0,b]$ such that $f$ is continuously
> differentiable on $(0,b)$, $f(x)\neq 0$ for $x\in\{0,b\}$, has at least one root in $(0,b)$
> and the derivative of $f$ at every root in $(0,b)$ is negative, i.e.,
> $$ f(x)=0 \implies f'(x)<0,\qquad \forall x\in(0,b) .$$
> Then there exists a unique $x\in(0,b)$ such that $f(x)=0$.

What is stated: exactly the lemma. The function is given as a map `ℝ → ℝ`; only its values on
`[0, b]` enter the hypotheses (its values at `0` and `b`, and its behaviour on the open interval).

Conventions: `b` is a real number; the open interval `(0, b)` is `Set.Ioo 0 b`; continuously
differentiable on `(0, b)` is `ContDiffOn ℝ 1 f (Set.Ioo 0 b)`; since `(0, b)` is open, `f` is
differentiable at every point of it and `f'(x)` is `deriv f x`. Unique existence is `∃!`.
-/

namespace OMA.S_arxiv_2008_08510

theorem main :
    ∀ (b : ℝ) (f : ℝ → ℝ), ContDiffOn ℝ 1 f (Set.Ioo 0 b) → f 0 ≠ 0 → f b ≠ 0 →
      (∃ x ∈ Set.Ioo 0 b, f x = 0) →
      (∀ x ∈ Set.Ioo 0 b, f x = 0 → deriv f x < 0) →
      ∃! x, x ∈ Set.Ioo 0 b ∧ f x = 0 := by
  sorry

end OMA.S_arxiv_2008_08510
