import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Piecewise-linearity of solutions to two coupled integral optimization problems

Source: https://math.stackexchange.com/questions/2077302/property-of-solutions-to-two-correlated-optimization-problems

Given constants `v₀ > w₀ > 0` and `p > h > 0`, consider the coupled system for
`x* : [0, w₀] → ℝ ∪ {-∞}` and `y* : [0, v₀] → ℝ ∪ {-∞}` defined by
`x*_w = argmax_{x ≥ 0} G^s(x; w)` when a feasible `x ≥ 0` exists (else `-∞`),
and `y*_v = argmax_{y ≥ 0} G^c(y; v)` when a feasible `y ≥ 0` exists (else `-∞`),
where
`G^s(x; w) = (1 / v₀) ∫_0^{v₀} 1_{v + x - p - y*_v ≥ 0} [y*_v + p - h - x - w]^+ dv`
and
`G^c(y; v) = (1 / w₀) ∫_0^{w₀} 1_{y + p - h - x*_w - w ≥ 0} [x*_w + v - p - y]^+ dw`.

The question conjectures that on their non-negative domains, `x*_w` is linearly
decreasing in `w` truncated at `0` (`max (c - d * w) 0`) and `y*_v` is linearly
increasing in `v` truncated at `0` (`max (a + b * v) 0`).
-/

namespace OMA.S_mse_2077302

open scoped Interval

/-- The objective `G^s(x; w)` for the first optimization problem. -/
noncomputable def Gs (v₀ p h : ℝ) (yStar : ℝ → Option ℝ) (x w : ℝ) : ℝ :=
  (1 / v₀) * ∫ v in (0 : ℝ)..v₀,
    match yStar v with
    | none => 0
    | some yv => if 0 ≤ v + x - p - yv then max (yv + p - h - x - w) 0 else 0

/-- The objective `G^c(y; v)` for the second optimization problem. -/
noncomputable def Gc (w₀ p h : ℝ) (xStar : ℝ → Option ℝ) (y v : ℝ) : ℝ :=
  (1 / w₀) * ∫ w in (0 : ℝ)..w₀,
    match xStar w with
    | none => 0
    | some xw => if 0 ≤ y + p - h - xw - w then max (xw + v - p - y) 0 else 0

/-- Feasibility condition for `x*_w`: whether some `x ≥ 0` and `v ∈ [0, v₀]` satisfy the bounds. -/
def FeasibleX (v₀ p h : ℝ) (yStar : ℝ → Option ℝ) (w : ℝ) : Prop :=
  ∃ x ≥ 0, ∃ v ∈ Set.Icc (0 : ℝ) v₀, ∃ yv,
    yStar v = some yv ∧ yv + p - v ≤ x ∧ x ≤ yv + p - h - w

/-- Feasibility condition for `y*_v`: whether some `y ≥ 0` and `w ∈ [0, w₀]` satisfy the bounds. -/
def FeasibleY (w₀ p h : ℝ) (xStar : ℝ → Option ℝ) (v : ℝ) : Prop :=
  ∃ y ≥ 0, ∃ w ∈ Set.Icc (0 : ℝ) w₀, ∃ xw,
    xStar w = some xw ∧ xw - p + h + w ≤ y ∧ y ≤ xw - p + v

/-- A pair `(xStar, yStar)` solves the coupled optimization system. -/
def IsSolution (v₀ w₀ p h : ℝ) (xStar yStar : ℝ → Option ℝ) : Prop :=
  (∀ w ∈ Set.Icc (0 : ℝ) w₀,
    (¬ FeasibleX v₀ p h yStar w → xStar w = none) ∧
    (FeasibleX v₀ p h yStar w →
      ∃ x₀ ≥ 0, xStar w = some x₀ ∧
        ∀ x ≥ 0, Gs v₀ p h yStar x w ≤ Gs v₀ p h yStar x₀ w)) ∧
  (∀ v ∈ Set.Icc (0 : ℝ) v₀,
    (¬ FeasibleY w₀ p h xStar v → yStar v = none) ∧
    (FeasibleY w₀ p h xStar v →
      ∃ y₀ ≥ 0, yStar v = some y₀ ∧
        ∀ y ≥ 0, Gc w₀ p h xStar y v ≤ Gc w₀ p h xStar y₀ v))

/-- Conjecture from MSE 2077302: every solution `(xStar, yStar)` is truncated-linear on its
non-negative domain. -/
theorem main :
    ∀ v₀ w₀ p h : ℝ, 0 < w₀ → w₀ < v₀ → 0 < h → h < p →
    ∀ xStar yStar : ℝ → Option ℝ, IsSolution v₀ w₀ p h xStar yStar →
    ∃ a b c d : ℝ,
      (∀ w ∈ Set.Icc (0 : ℝ) w₀, ∀ x₀, xStar w = some x₀ → x₀ = max (c - d * w) 0) ∧
      (∀ v ∈ Set.Icc (0 : ℝ) v₀, ∀ y₀, yStar v = some y₀ → y₀ = max (a + b * v) 0) := by
  sorry

end OMA.S_mse_2077302
