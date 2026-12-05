import Mathlib

/-! # Integral representation of solution of an elliptic PDE in divergence form
Source: https://mathoverflow.net/questions/393774

The proposed equality, tested on smooth one-dimensional domains `(a,b)` with
constant coefficient `c > 0`. The boundary measure is counting measure
(`ℋ⁰`), and the outward normals at `a,b` are `-1,1` respectively.
The Dirichlet Green function for `- (c G')' = δₓ` is specified by zero
endpoint values, continuity, constant flux on either side of the pole,
and a unit downward jump of the flux. Derivatives at the boundary and
on each side of the pole are taken from within the corresponding interval.
-/

namespace OMA.S_mo_393774
open Set MeasureTheory

theorem main :
    ∀ (a b x c : ℝ), a < x → x < b → 0 < c →
    ∀ (G : ℝ → ℝ) (p q : ℝ),
      ContinuousOn G (Icc a b) → G a = 0 → G b = 0 →
      (∀ y ∈ Icc a x, HasDerivWithinAt G (p / c) (Icc a x) y) →
      (∀ y ∈ Icc x b, HasDerivWithinAt G (q / c) (Icc x b) y) →
      p - q = 1 →
      ∀ (u : ℝ → ℝ) (j : ℝ),
        (∀ y ∈ Icc a b, HasDerivWithinAt u (j / c) (Icc a b) y) →
        u x = ∫ y in frontier (Ioo a b), u y * (if y = a then -p else q)
          ∂Measure.count := by
  sorry

end OMA.S_mo_393774
