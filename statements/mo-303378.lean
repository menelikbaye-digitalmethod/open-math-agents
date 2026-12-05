import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Evaluation of q-Pochhammer series

Source: https://mathoverflow.net/questions/303378 (KDD, 22 June 2018).

For `|q| < 1`, define the q-Pochhammer symbols `(q; q)_n = ∏_{k=1}^n (1 - q^k)` (with `(q; q)_0 = 1`)
and `(q; q)_∞ = ∏_{k=1}^∞ (1 - q^k)`, the generating function `f_q(x) = ∑_{n=0}^∞ (q; q)_n x^n`,
and its reciprocal `g_q(x) = 1 / f_q(x)` for `|x| < 1`.

Answering the question (and correcting the reciprocal typo in the original post), as `x → 1⁻`:
1. `lim_{x → 1⁻} g_q'(x) = -1 / (q; q)_∞`, and
2. `lim_{x → 1⁻} g_q''(x) = -(2 / (q; q)_∞) * ∑_{k=1}^∞ q^k / ((q; q)_k * (1 - q^k))`.
-/

namespace OMA.S_mo_303378

/-- The finite q-Pochhammer symbol `(q; q)_n = ∏_{k=1}^n (1 - q^k)`. -/
def qPochhammer (q : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (1 - q ^ (k + 1))

/-- The infinite q-Pochhammer symbol `(q; q)_∞ = ∏_{k=1}^∞ (1 - q^k)`. -/
noncomputable def qPochhammerInf (q : ℝ) : ℝ :=
  ∏' k : ℕ, (1 - q ^ (k + 1))

/-- The generating function `f_q(x) = ∑_{n=0}^∞ (q; q)_n x^n`. -/
noncomputable def f (q x : ℝ) : ℝ :=
  ∑' n : ℕ, qPochhammer q n * x ^ n

/-- The reciprocal `g_q(x) = 1 / f_q(x)`. -/
noncomputable def g (q x : ℝ) : ℝ :=
  (f q x)⁻¹

/-- Limiting first and second derivatives of `g_q(x) = 1 / f_q(x)` as `x → 1⁻` for `|q| < 1`. -/
theorem main :
    ∀ q : ℝ, |q| < 1 →
      Filter.Tendsto (deriv (g q)) (nhdsWithin 1 (Set.Iio 1)) (nhds (-(qPochhammerInf q)⁻¹)) ∧
      Filter.Tendsto (deriv (deriv (g q))) (nhdsWithin 1 (Set.Iio 1))
        (nhds (-2 / qPochhammerInf q *
          ∑' k : ℕ, q ^ (k + 1) / (qPochhammer q (k + 1) * (1 - q ^ (k + 1))))) := by
  sorry

end OMA.S_mo_303378
