import Mathlib

/-!
# A density function that matches the $k$ smallest elements of $n$ uniform samples

Source: https://mathoverflow.net/questions/280714
Credit: @joaonevess

The question:

> given positive integers $k$ and $n$ with $k<n$, does there exist a closed-form density $f$ on
> the unit interval such that, if I draw $k$ independent samples from $f$ (and then sort them
> left to right), the resulting points follow the same distribution as if I were to draw $n$
> samples uniformly from the unit interval, and take the $k$ smallest elements?

(The rest of the post is an apology and a remark on the literature on order statistics; it
makes no further claim.)

`main` is the claim that the answer is yes for every pair of positive integers `k < n`.

Which answer settles it: the top answer (score 1) says that this is not possible: for `n = 3`,
`k = 2` the smallest and the second smallest of three uniform samples have
`P(X_1 > t) = (1 - t)^3` and `P(X_2 ≤ t) = 3t^2 - 2t^3`, while for two samples of law `F`,
sorted, `P(Y_1 > t) = (1 - F(t))^2` and `P(Y_2 ≤ t) = F(t)^2`, and the two equations give
incompatible values of `F`. The second answer reaches the same conclusion for `n = 3, k = 2`.
So `main` is settled by `OMA.disproof`. (For `k = 1` such a density does exist, namely
`n (1 - x)^(n - 1)`; the claim fails for the pair `k = 2, n = 3`, which is not a degenerate
case.)

How the notions are read:
* A density on the unit interval is a measurable `f : ℝ → [0, ∞]` with
  `∫ over [0, 1] of f = 1`; one sample from `f` has the law `(Lebesgue on [0, 1]).withDensity f`.
  Only the values of `f` on `[0, 1]` matter. The word closed-form has no formal meaning and is
  not encoded: `main` asks for any density, which is weaker than asking for a closed-form one,
  so its refutation also refutes the existence of a closed-form density.
* Drawing `k` independent samples is the product measure `Measure.pi` on `Fin k → ℝ`; the uniform
  law on the unit interval is Lebesgue measure restricted to `[0, 1]`.
* Sorting from left to right: `sorted x = x ∘ Tuple.sort x`, the monotone rearrangement of the
  tuple `x` (Mathlib's `Tuple.monotone_sort`). The `k` smallest of the `n` uniform samples, from
  left to right, are the first `k` entries of the sorted `n`-tuple.
* Follow the same distribution: every measurable set `A` of `k`-tuples has the same probability
  under both random tuples. The probability of the event is the measure of the preimage of `A`
  (sorting is continuous, so these preimages are Borel sets).

Data check (Monte Carlo, not part of the file): with 400000 draws of three uniform samples,
the frequency of `min > 1/2` was `0.1248` (exact `1/8`) and the frequency of
`second smallest ≤ 1/2` was `0.4996` (exact `1/2`); a law with `(1 - F(1/2))^2 = 1/8` has
`F(1/2) = 0.646...`, and then `F(1/2)^2 = 0.418... ≠ 1/2`.
-/

namespace OMA.S_mo_280714

open MeasureTheory

/-- A sample sorted from left to right: its monotone rearrangement. -/
noncomputable def sorted {m : ℕ} (x : Fin m → ℝ) : Fin m → ℝ := x ∘ Tuple.sort x

/-- The `k` smallest elements of the sample `y`, from left to right. -/
noncomputable def smallest {n : ℕ} (k : ℕ) (hk : k ≤ n) (y : Fin n → ℝ) : Fin k → ℝ :=
  fun i => sorted y (Fin.castLE hk i)

/-- For all positive integers `k < n` there is a density `f` on `[0, 1]` such that `k`
independent samples from `f`, sorted, have the law of the `k` smallest of `n` independent
uniform samples on `[0, 1]`. -/
theorem main : ∀ k n : ℕ, 0 < k → ∀ hkn : k < n,
    ∃ f : ℝ → ENNReal, Measurable f ∧ ∫⁻ x in Set.Icc (0 : ℝ) 1, f x = 1 ∧
      ∀ A : Set (Fin k → ℝ), MeasurableSet A →
        Measure.pi (fun _ : Fin k => (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity f)
            {x | sorted x ∈ A} =
          Measure.pi (fun _ : Fin n => volume.restrict (Set.Icc (0 : ℝ) 1))
            {y | smallest k hkn.le y ∈ A} := by
  sorry

end OMA.S_mo_280714
