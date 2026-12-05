import Mathlib

/-!
# A sharp version of a Tauberian theorem

Source: https://mathoverflow.net/questions/470620
Credit: @faddat

The question recalls the Tauberian theorem: if `f(x) = ∑_{n ≥ 1} a_n x^n` converges for
`|x| < 1`, the limit `lim_{x → 1} (1 - x) f(x) = ℓ` exists and is finite, and the Tauberian
condition `-C ≤ a_n ≤ C` holds, then `σ_n := (a_1 + ... + a_n) / n → ℓ`. It then asks:

Is it true that under the same Tauberian condition, if
`a = liminf_{x → 1} (1 - x) f(x)`, `b = limsup_{x → 1} (1 - x) f(x)`,
`α = liminf σ_n`, `β = limsup σ_n`, then necessarily `a ≤ α ≤ β ≤ b`?

Formalisation choices.
* The sequence is `a : ℕ → ℝ`; only the terms `a n` with `n ≥ 1` are used, and the Tauberian
  condition `-C ≤ a n ≤ C` is assumed for `n ≥ 1`. Under this condition the power series
  converges for `|x| < 1` automatically, so that hypothesis is not repeated.
* `abelMean a x` is `(1 - x) f(x)` with `f(x) = ∑_{n ≥ 1} a_n x^n`, written as a `tsum` over
  `n : ℕ` of `a (n + 1) * x ^ (n + 1)`.
* `cesaroMean a n` is `σ_n = (a_1 + ... + a_n) / n`.
* Since `f` is only defined for `|x| < 1`, the limit `x → 1` is the limit from the left, i.e.
  along the filter `nhdsWithin 1 (Set.Iio 1)`; `liminf` and `limsup` are `Filter.liminf` and
  `Filter.limsup` of real-valued functions (all functions involved are bounded).
* `main` is the asked claim `a ≤ α ≤ β ≤ b` for every bounded real sequence.
-/

namespace OMA.S_mo_470620

/-- The Abel mean `(1 - x) f(x)`, where `f(x) = ∑_{n ≥ 1} a_n x^n`. -/
noncomputable def abelMean (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  (1 - x) * ∑' n : ℕ, a (n + 1) * x ^ (n + 1)

/-- The Cesaro mean `σ_n = (a_1 + ... + a_n) / n`. -/
noncomputable def cesaroMean (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 n, a i) / (n : ℝ)

/-- For every bounded real sequence, `a ≤ α ≤ β ≤ b` in the symbols of the question. -/
theorem main : ∀ (a : ℕ → ℝ) (C : ℝ), (∀ n : ℕ, 1 ≤ n → -C ≤ a n ∧ a n ≤ C) →
    Filter.liminf (abelMean a) (nhdsWithin 1 (Set.Iio 1)) ≤
        Filter.liminf (cesaroMean a) Filter.atTop ∧
      Filter.liminf (cesaroMean a) Filter.atTop ≤ Filter.limsup (cesaroMean a) Filter.atTop ∧
      Filter.limsup (cesaroMean a) Filter.atTop ≤
        Filter.limsup (abelMean a) (nhdsWithin 1 (Set.Iio 1)) := by
  sorry

end OMA.S_mo_470620
