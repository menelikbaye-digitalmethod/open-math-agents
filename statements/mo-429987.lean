import Mathlib

/-!
# Existence of a suitable smooth kernel

Source: https://mathoverflow.net/questions/429987
Credit: @faddat

The question: Denote by `H = L^2([0,1])` the Hilbert space of square integrable real valued
functions on the interval `[0,1]`. *Does there exist a nontrivial smooth real valued function
`k` on the unit interval such that the bounded linear operator `T : H → H` defined by
`T f (x) = ∫_0^x k(x-s) f(s) ds` is a normal operator?*

Formalisation choices.
* `H` is `MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Icc 0 1))`, the real Hilbert space of
  (classes of) square integrable functions for Lebesgue measure on `[0,1]`.
* `k : ℝ → ℝ` is smooth on the unit interval: `ContDiffOn ℝ n k (Set.Icc 0 1)` for every
  natural number `n`. Only the values of `k` on `[0,1]` enter the formula for `T`, since
  `0 ≤ x - s ≤ 1` for `0 ≤ s ≤ x ≤ 1`.
* `k` is nontrivial: it is non-zero at some point of `[0,1]` (a comment under the question
  confirms that `k = 0` is meant to be excluded).
* `T` is a bounded (continuous) linear operator on `H` given by the stated formula: for every
  `f`, the class `T f` is represented almost everywhere on `[0,1]` by
  `x ↦ ∫ s in 0..x, k (x - s) * f s`.
* `T` is normal: it commutes with its Hilbert space adjoint, `T† * T = T * T†`.

`main` states the asked existence claim. It is false: for a normal `T` one has
`⟪f, T g⟫ ≤ ‖T f‖ ‖g‖`; taking `f` the indicator of `[1 - ε, 1]` and `g(s) = k(1 - s)` gives a
left side of order `ε` and a right side of order `ε^(3/2)`, which forces `∫ k^2 = 0`.
-/

namespace OMA.S_mo_429987

/-- There is a smooth, not identically zero `k` on `[0,1]` whose Volterra convolution operator
`T f (x) = ∫ s in 0..x, k (x - s) * f s` on real `L²([0,1])` is normal. -/
theorem main : ∃ k : ℝ → ℝ, (∀ n : ℕ, ContDiffOn ℝ n k (Set.Icc 0 1)) ∧
    (∃ x ∈ Set.Icc (0 : ℝ) 1, k x ≠ 0) ∧
    ∃ T : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
          MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
        T f =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
          fun x => ∫ s in (0 : ℝ)..x, k (x - s) * f s) ∧
      ContinuousLinearMap.adjoint T * T = T * ContinuousLinearMap.adjoint T := by
  sorry

end OMA.S_mo_429987
