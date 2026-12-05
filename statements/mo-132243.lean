import Mathlib

/-!
# Pointwise bounds on Hardy space functions with regular boundary behaviour

Source: https://mathoverflow.net/questions/132243

Let `S := {z : ℂ | 0 < z.im ∧ z.im < 1}` be the horizontal unit strip and `H²(S)` be the Hardy
space of holomorphic functions on `S` with uniformly bounded `L²(ℝ)` norms on horizontal lines
`y ↦ f (· + i y)` for `y ∈ (0, 1)`. Every `f ∈ H²(S)` satisfies the standard pointwise bound
`|f (x + i y)| ≤ c * ‖f‖_{H²} * d(y)^(-1/2)`, where `d(y) = min y (1 - y)` is the distance from
`x + i y` to `∂S`. The question asks whether stronger boundary regularity — such as continuous
extension to the closure of `S`, holomorphic continuation across `∂S`, or even being an entire
function — yields a better pointwise bound (such as uniform boundedness or `o(d(y)^(-1/2))`).

Answer stated here: no. Even restricting to entire functions (`Differentiable ℂ f`) belonging to
`H²(S)`:
1. There exists an entire function `f ∈ H²(S)` that is unbounded on `S`.
2. More sharply, for every function `w : ℝ → ℝ` with `w(t) → 0` as `t → 0⁺`, there exists an
   entire function `f ∈ H²(S)` violating `‖f z‖ ≤ C * |w(d(z))| * d(z)^(-1/2)` on `S` for every
   constant `C : ℝ`, where `d(z) = min z.im (1 - z.im)`.

Reading choices:
* The Hardy space `H²(S)` is formalized via `InH2Strip f`: `f` is holomorphic on the open strip
  `{z : ℂ | 0 < z.im ∧ z.im < 1}` and `⨆ y : Set.Ioo (0 : ℝ) 1, eLpNorm (fun x : ℝ => f (x + I * y)) 2 volume < ⊤`.
* Entire functions (`Differentiable ℂ f`) satisfy every stronger boundary regularity condition
  mentioned in the question (continuous extension to the closed strip, `C^∞` boundary values,
  holomorphic continuation to a neighborhood of the closed strip, and global analyticity).
-/

namespace OMA.S_mo_132243

open MeasureTheory
open scoped ENNReal

/-- `f` belongs to the Hardy space `H²(S)` on the horizontal strip
`S = {z : ℂ | 0 < z.im ∧ z.im < 1}`: `f` is holomorphic on `S` and the `L²(ℝ)` norms of its
horizontal slices `x ↦ f (x + i y)` are uniformly bounded over `y ∈ (0, 1)`. -/
def InH2Strip (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f {z : ℂ | 0 < z.im ∧ z.im < 1} ∧
    (⨆ y : Set.Ioo (0 : ℝ) 1,
      eLpNorm (fun x : ℝ => f ((x : ℂ) + Complex.I * (y : ℝ))) 2 volume) < ⊤

theorem main :
    (∃ f : ℂ → ℂ, Differentiable ℂ f ∧ InH2Strip f ∧
      ∀ M : ℝ, ∃ z : ℂ, 0 < z.im ∧ z.im < 1 ∧ M < ‖f z‖) ∧
    (∀ w : ℝ → ℝ, Filter.Tendsto w (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ InH2Strip f ∧
        ∀ C : ℝ, ∃ z : ℂ, 0 < z.im ∧ z.im < 1 ∧
          C * |w (min z.im (1 - z.im))| * (min z.im (1 - z.im)) ^ (-(1 : ℝ) / 2) < ‖f z‖) := by
  sorry

end OMA.S_mo_132243
