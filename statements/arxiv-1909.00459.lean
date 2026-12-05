import Mathlib

/-!
# Near-subadditivity of f_p(x) = (1 + log₊^p x) x

Source: https://arxiv.org/abs/1909.00459 (Dariusz Buraczewski, Konrad Kolesko, Matthias Meiners,
Solutions to kinetic-type evolution equations: beyond the boundary case, Section 2 (Reduction to the
lattice case), the displayed inequality labelled f_p subadditive, used in the proof of the XlogX lemma)

> First, for $p > 0$ and $x \geq 0$, we define $f_p(x) \defeq (1+\log_+^px)x$
> and notice that $f_p$ is nearly submultiplicative [...]
> Similarly, $f_p$ is subadditive up to a multiplicative constant, namely,
> $$f_p(x+y) \leq 2(1+\log^p 2) (f_p(x)+f_p(y)) \quad \text{for all } x,y \geq 0.$$

What is stated: exactly the displayed claim, with the paper's quantifiers: for every real p > 0 and all
reals x, y ≥ 0, f_p(x + y) ≤ 2 (1 + (log 2)^p) (f_p(x) + f_p(y)).

Conventions: log₊ x = max(log x, 0) (the paper sets x₊ = max(x, 0)), which is Mathlib's
`Real.posLog x = max 0 (Real.log x)`; log₊^p x means (log₊ x)^p and log^p 2 means (log 2)^p, both as
real powers `Real.rpow` (the paper also uses log₊² X = (log₊ X)² and (log t)^p in the companion
function h_p). `Real.log` is the natural logarithm.
-/

namespace OMA.S_arxiv_1909_00459

/-- The paper's function f_p(x) = (1 + (log₊ x)^p) x. -/
noncomputable def f (p x : ℝ) : ℝ := (1 + Real.posLog x ^ p) * x

theorem main : ∀ p : ℝ, 0 < p → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    f p (x + y) ≤ 2 * (1 + Real.log 2 ^ p) * (f p x + f p y) := by
  sorry

end OMA.S_arxiv_1909_00459
