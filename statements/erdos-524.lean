import Mathlib

/-!
# Erdős Problem 524

Source: https://www.erdosproblems.com/524 ([Er61, p.253]; a problem of Salem and Zygmund [SaZy54])
Credit: @jwiedeman

## The problem

For any `t ∈ (0,1)` let `t = ∑_{k=1}^∞ ε_k(t) 2^{-k}` (where `ε_k(t) ∈ {0,1}`). What is the correct
order of magnitude (for almost all `t ∈ (0,1)`) for
  `M_n(t) = max_{x ∈ [-1,1]} |∑_{k ≤ n} (-1)^{ε_k(t)} x^k|`?

The source page records: Chung showed that, for almost all `t`, there exist infinitely many `n`
such that `M_n(t) ≪ (n / log log n)^{1/2}`. Erdős (unpublished) showed that for almost all `t` and
every `ε > 0` we have `lim_{n → ∞} M_n(t) / n^{1/2 - ε} = ∞`.

## Formalization notes

* `t` ranges over `(0,1)` with Lebesgue measure: "for almost all `t`" is
  `∀ᵐ t ∂(volume.restrict (Set.Ioo 0 1))`.
* The binary digit is `ε_k(t) = ⌊2^k t⌋ mod 2` (`k ≥ 1`). This is the digit of the expansion that
  does not end in all 1s; dyadic rationals (the only `t` with two expansions) form a null set, so
  the choice is irrelevant for an almost-everywhere statement.
* The sum `∑_{k ≤ n}` runs over `1 ≤ k ≤ n`, since the digits `ε_k` are indexed from `k = 1`.
* `M_n(t)` is written as `⨆ x ∈ [-1,1]`; the function is continuous on a compact interval and
  bounded by `n`, so this supremum is the maximum of the source.
* The question is open-ended (the correct order of magnitude is open, and the source gives no
  conjectured answer). As for other open-ended problems (cf. `erdos-585`), `main` states the
  bounds recorded on the source page:
  - Chung: there is an absolute constant `C` such that for almost all `t`, `M_n(t) ≤ C (n / log log n)^{1/2}`
    for infinitely many `n` (`∃ᶠ n in atTop`). The implicit constant in `≪` is read as absolute.
  - Erdős: for almost all `t` and every `ε > 0`, `M_n(t) / n^{1/2 - ε} → ∞`.
-/

namespace OMA.S_erdos_524

open MeasureTheory Filter Real

/-- The `k`-th binary digit `ε_k(t) ∈ {0,1}` of `t`, i.e. `⌊2^k t⌋ mod 2`. -/
noncomputable def digit (t : ℝ) (k : ℕ) : ℕ := ⌊(2 : ℝ) ^ k * t⌋₊ % 2

/-- `M_n(t) = max_{x ∈ [-1,1]} |∑_{1 ≤ k ≤ n} (-1)^{ε_k(t)} x^k|`. -/
noncomputable def M (n : ℕ) (t : ℝ) : ℝ :=
  ⨆ x ∈ Set.Icc (-1 : ℝ) 1, |∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ digit t k * x ^ k|

/-- Erdős Problem 524 (open-ended): the recorded almost-everywhere bounds on `M_n(t)`. -/
theorem main :
    (∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∃ᶠ n : ℕ in atTop, M n t ≤ C * ((n : ℝ) / Real.log (Real.log n)) ^ ((1 : ℝ) / 2)) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => M n t / (n : ℝ) ^ ((1 : ℝ) / 2 - ε)) atTop atTop) := by
  sorry

end OMA.S_erdos_524
