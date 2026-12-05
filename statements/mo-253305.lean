import Mathlib

/-!
# Maximum entropy distribution with constrained quantiles

Source: https://mathoverflow.net/questions/253305

A continuous probability distribution has a density `f` supported on `[a, b]`, and its CDF is known
at finitely many points: `CDF[f, v_i] = q_i` for `i = 1, ..., n`, where
`a < v_1 ≤ ⋯ ≤ v_n < b`. The question: how do we figure out the maximum entropy probability
distribution that satisfies these constraints?

The answer (the textbook one) is the *piecewise uniform* density. Put `v_0 = a`, `v_{n+1} = b`,
`q_0 = 0`, `q_{n+1} = 1`; on each piece `(v_i, v_{i+1}]` the density is the constant
`(q_{i+1} - q_i) / (v_{i+1} - v_i)`, i.e. the prescribed mass `q_{i+1} - q_i` of the piece is spread
uniformly over it. `main` states this precisely: under the hypothesis of the question (some
density realises the data), the piecewise uniform density `maxEntDensity`

1. satisfies all the constraints,
2. has entropy at least that of every density satisfying the constraints, and
3. is the only density with that entropy, up to equality almost everywhere.

## Conventions and reading choices

* Indices are 1-based as in the question: `v i` and `q i` are the data for `1 ≤ i ≤ n`
  (`v q : ℕ → ℝ`; their values at other indices are never used). `n = 0` (no constraint) is allowed.
  The hypotheses say `a < b` (the interval), `v_1 ≤ ⋯ ≤ v_n` (`MonotoneOn v (Set.Icc 1 n)`) and
  `a < v_i < b` for `1 ≤ i ≤ n`.
* A density is `f : ℝ → ℝ`, measurable, nonnegative, with `∫ f = 1` (Lebesgue integral; a function
  that is not integrable has integral `0` in Lean, so `∫ f = 1` forces integrability). No continuity
  of `f` is required: 'continuous distribution' is read as 'distribution with a density', which is
  also what makes a maximum exist (over continuous densities the supremum is not attained).
* 'Support is `[a, b]`' is read as: `f x = 0` for `x ∉ [a, b]` (the density lives on `[a, b]`).
  This is the largest class of competitors. When the data allow a distribution with full support
  (all prescribed masses positive), the piecewise uniform density has full support too, so the
  statement then also holds inside the class of fully supported densities.
* `CDF[f, x] = ∫_{(-∞, x]} f`, written `cdf f x`.
* The entropy is the differential entropy `-∫ f log f` (natural logarithm; another base only
  rescales it), written with `Real.negMulLog t = -t * log t` (so `0 log 0 = 0`). It takes values in
  `EReal`: `entropy f` is the integral when `x ↦ negMulLog (f x)` is integrable and `⊥ = -∞`
  otherwise. This is the true value for a feasible `f`: `negMulLog t ≤ 1/e` for `t ≥ 0` and `f`
  vanishes outside the bounded interval `[a, b]`, so the positive part of the integrand is always
  integrable and non-integrability means that the negative part has infinite integral.
* The last hypothesis `∃ f, IsFeasible a b n v q f` is the supposition of the question ('we have a
  distribution with density `f` and we know `CDF[f, v_i] = q_i`'); it makes the data consistent
  (`q` is nondecreasing with values in `[0, 1]`, and `q_i = q_{i+1}` when `v_i = v_{i+1}`).
* Where two consecutive breakpoints coincide the piece is empty (`Set.Ioc x x = ∅`); the division by
  zero in its constant is then irrelevant.
-/

open MeasureTheory

namespace OMA.S_mo_253305

/-- The cumulative distribution function of the density `f` at `x`: `CDF[f, x] = ∫_{-∞}^{x} f`. -/
noncomputable def cdf (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Set.Iic x, f t

/-- `f` is a probability density on `[a, b]` (measurable, nonnegative, vanishing outside `[a, b]`,
total mass `1`) with `CDF[f, v i] = q i` for `1 ≤ i ≤ n`. -/
def IsFeasible (a b : ℝ) (n : ℕ) (v q : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, x ∉ Set.Icc a b → f x = 0) ∧ (∫ x, f x) = 1 ∧
    ∀ i ∈ Finset.Icc 1 n, cdf f (v i) = q i

open Classical in
/-- The differential entropy `-∫ f log f` of `f`, in `EReal`: the integral of `negMulLog ∘ f` when
that function is integrable, and `⊥ = -∞` otherwise. -/
noncomputable def entropy (f : ℝ → ℝ) : EReal :=
  if Integrable (fun x => Real.negMulLog (f x)) then ((∫ x, Real.negMulLog (f x) : ℝ) : EReal)
  else ⊥

/-- The breakpoints `a = v_0, v_1, ..., v_n, v_{n+1} = b`: `knot a b n v 0 = a`,
`knot a b n v i = v i` for `1 ≤ i ≤ n`, and `knot a b n v i = b` for `i > n`. -/
def knot (a b : ℝ) (n : ℕ) (v : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then a else if i ≤ n then v i else b

/-- The cumulative probabilities `0 = q_0, q_1, ..., q_n, q_{n+1} = 1`: `cumProb n q 0 = 0`,
`cumProb n q i = q i` for `1 ≤ i ≤ n`, and `cumProb n q i = 1` for `i > n`. -/
def cumProb (n : ℕ) (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i ≤ n then q i else 1

/-- The piecewise uniform density: on the piece `(v_i, v_{i+1}]`, `0 ≤ i ≤ n` (with `v_0 = a`,
`v_{n+1} = b`, `q_0 = 0`, `q_{n+1} = 1`), it is the constant `(q_{i+1} - q_i) / (v_{i+1} - v_i)`;
outside `(a, b]` it is `0`. -/
noncomputable def maxEntDensity (a b : ℝ) (n : ℕ) (v q : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    Set.indicator (Set.Ioc (knot a b n v i) (knot a b n v (i + 1)))
      (fun _ => (cumProb n q (i + 1) - cumProb n q i) / (knot a b n v (i + 1) - knot a b n v i)) x

/-- **Maximum entropy density with prescribed CDF values.** If some density on `[a, b]` has
`CDF[f, v_i] = q_i` (`1 ≤ i ≤ n`, `a < v_1 ≤ ⋯ ≤ v_n < b`), then the piecewise uniform density is
such a density, it has maximal entropy among all of them, and every density with the same entropy
equals it almost everywhere. -/
theorem main : ∀ (a b : ℝ), a < b → ∀ (n : ℕ) (v q : ℕ → ℝ),
    MonotoneOn v (Set.Icc 1 n) →
    (∀ i ∈ Finset.Icc 1 n, a < v i ∧ v i < b) →
    (∃ f, IsFeasible a b n v q f) →
    IsFeasible a b n v q (maxEntDensity a b n v q) ∧
      (∀ f, IsFeasible a b n v q f → entropy f ≤ entropy (maxEntDensity a b n v q)) ∧
      (∀ f, IsFeasible a b n v q f → entropy f = entropy (maxEntDensity a b n v q) →
        f =ᵐ[volume] maxEntDensity a b n v q) := by
  sorry

end OMA.S_mo_253305
