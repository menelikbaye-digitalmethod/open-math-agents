import Mathlib

/-!
# Quantile convergence

Source: https://mathoverflow.net/questions/154167
Credit: @joaonevess

The question. Let `X^1, …, X^n` be a sample of (not necessarily iid) random variables with
empirical distribution function `F^n(x) = (1/n) ∑_{i=1}^n 1{X^i ≤ x}`. Suppose `F^n(x) → F(x)`
in probability for all continuity points `x` of `F`, where `F` is a given cdf. With
`Q^n(p) = inf {x ∈ ℝ : F^n(x) ≥ p}` and `Q(p) = inf {x ∈ ℝ : F(x) ≥ p}`:

> Can we say that `Q^n(p) → Q(p)` in probability for all continuity points `p` of `Q`?

The top answer says yes (via almost surely convergent subsequences). `main` states the yes.
The proof given here is a direct one: if `x₁ < Q(p) < x₂` are continuity points of `F`, then
`F(x₁) < p < F(x₂)` (the second inequality uses the continuity of `Q` at `p`), and outside the
events `F^n(x₁) ≥ p`, `F^n(x₂) < p`, whose probabilities tend to `0`, one has
`x₁ ≤ Q^n(p) ≤ x₂`.

How it is read.
* The random variables live on a probability space `(Ω, P)` and are measurable. The sample of
  size `n` is `X n 0, …, X n (n-1)` (so `X n i` is `X^{i+1}` of the `n`-th sample). Allowing the
  sample to change with `n` (a triangular array) is the more general reading; a single sequence
  `X^1, X^2, …` is the special case `X n i = Y i`.
* `F^n(x)(ω) = #{i < n : X n i ω ≤ x} / n` (`empCdf`).
* A cdf `F` is the distribution function `cdf μ` of a probability measure `μ` on `ℝ`
  (Mathlib's `ProbabilityTheory.cdf`, `F(x) = μ(-∞, x]`).
* Convergence in probability is Mathlib's `TendstoInMeasure P · atTop ·`, the limits being the
  constants `F(x)` and `Q(p)`.
* `Q(p) = inf {x | p ≤ F x}` (`quantile`, a real `sInf`) is the quantile function on `(0, 1)`, the
  only range where it is finite; a continuity point of `Q` is a `p ∈ (0, 1)` with `Q` continuous
  at `p` (for `p` in the open interval this is the same as continuity of `Q` restricted to
  `(0, 1)`). `Q^n(p)` is `quantile (F^n) p` (for every `n ≥ 1` and `p ∈ (0, 1)` the set is
  nonempty and bounded below, so the `sInf` is the true infimum).
-/

namespace OMA.S_mo_154167

open MeasureTheory ProbabilityTheory Filter Set

noncomputable def empCdf {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (x : ℝ) : ℝ :=
  (((Finset.range n).filter (fun i => X n i ω ≤ x)).card : ℝ) / n

noncomputable def quantile (G : ℝ → ℝ) (p : ℝ) : ℝ := sInf {x : ℝ | p ≤ G x}

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → ℕ → Ω → ℝ), (∀ n i, Measurable (X n i)) →
    ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
    (∀ x, ContinuousAt (cdf μ) x →
      TendstoInMeasure P (fun n ω => empCdf X n ω x) atTop (fun _ => cdf μ x)) →
    ∀ p ∈ Ioo (0 : ℝ) 1, ContinuousAt (quantile (cdf μ)) p →
      TendstoInMeasure P (fun n ω => quantile (empCdf X n ω) p) atTop
        (fun _ => quantile (cdf μ) p) := by
  sorry

end OMA.S_mo_154167
