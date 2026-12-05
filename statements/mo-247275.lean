import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.MeasureTheory.Group.Measure

/-!
# Weighted ergodic averages for a rotation

Source: https://mathoverflow.net/questions/247275/weighted-ergodic-averages-for-a-rotation
(Stéphane Laurent, 13 August 2016; CC BY-SA 4.0).
Credit: @dzako

Question: Let `a_{N,k} ≥ 0` (`N, k ∈ ℕ`) satisfy `∑_{k=0}^∞ a_{N,k} = 1` for every `N`. Let `T` be
the rotation of the circle `ℝ / ℤ` by an irrational angle `γ`, and define the weighted averages
  `S_N(f) = ∑_{k=0}^∞ a_{N,k} (f ∘ T^k)`
on `L²(ℝ / ℤ)`. Say that the weights `a_{N,k}` are *good* if `S_N(f) → ∫ f` in `L²` for every
`f ∈ L²(ℝ / ℤ)`.
Suppose that for every `b ∈ (0, 1)`,
  `lim_{N → ∞} ∑_{k : {kγ} ≤ b} a_{N,k} = b`,
where `{x}` denotes the fractional part `Int.fract x`. Must the weights `a_{N,k}` be good?

Conventions:
* The unit circle `ℝ / ℤ` is `AddCircle (1 : ℝ)`, equipped with its normalized probability Haar
  measure `haarAddCircle`.
* The `k`-th iterate of rotation by `γ` is `x ↦ x + ((k : ℝ) * γ : AddCircle (1 : ℝ))`, which is
  measure-preserving on `haarAddCircle` and acts on `L²` via `Lp.compMeasurePreserving`.
* The constant function `∫ f` in `L²` is `(∫ x, f x ∂haarAddCircle) • fourierLp 2 0` (since
  `fourierLp 2 0` is the constant function `1` in `L²`).
* `main` states the affirmative answer ("yes, condition (⋆) implies the weights are good").
-/

namespace OMA.S_mo_247275

open MeasureTheory Filter
open scoped Topology

/-- The normalized probability Haar measure on the unit circle `ℝ / ℤ`. -/
noncomputable abbrev circleHaar : Measure (AddCircle (1 : ℝ)) :=
  AddCircle.haarAddCircle

/-- The `k`-th iterate of rotation by `γ` on `ℝ / ℤ`. -/
noncomputable def rotPow (γ : ℝ) (k : ℕ) (x : AddCircle (1 : ℝ)) : AddCircle (1 : ℝ) :=
  x + (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))

/-- The weighted ergodic average `S_N(f) = ∑_{k=0}^∞ a_{N,k} (f ∘ T^k)` in `L²(ℝ / ℤ)`. -/
noncomputable def weightedAvg (γ : ℝ) (a : ℕ → ℕ → ℝ) (N : ℕ)
    (f : Lp ℂ 2 circleHaar) : Lp ℂ 2 circleHaar :=
  ∑' k : ℕ, (a N k : ℂ) •
    Lp.compMeasurePreserving (rotPow γ k)
      (MeasureTheory.measurePreserving_add_right circleHaar (((k : ℝ) * γ : ℝ) : AddCircle (1 : ℝ))) f

/-- If nonnegative normalized weights `a_{N,k}` satisfy `lim_{N → ∞} ∑_{{kγ} ≤ b} a_{N,k} = b`
for all `b ∈ (0, 1)`, then the weighted ergodic averages `S_N(f)` converge in `L²(ℝ / ℤ)` to
`∫ f` for every `f ∈ L²(ℝ / ℤ)`. -/
theorem main :
    ∀ (γ : ℝ), Irrational γ →
    ∀ (a : ℕ → ℕ → ℝ),
      (∀ N k : ℕ, 0 ≤ a N k) →
      (∀ N : ℕ, HasSum (a N) 1) →
      (∀ b ∈ Set.Ioo (0 : ℝ) 1,
        Tendsto (fun N => ∑' k : ℕ, if Int.fract ((k : ℝ) * γ) ≤ b then a N k else 0)
          atTop (𝓝 b)) →
      ∀ f : Lp ℂ 2 circleHaar,
        Tendsto (fun N => weightedAvg γ a N f) atTop
          (𝓝 ((∫ x, f x ∂circleHaar) • (fourierLp (T := (1 : ℝ)) 2 0))) := by
  sorry

end OMA.S_mo_247275
