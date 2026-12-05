import Mathlib

/-!
# The smallest line slice of the Sierpiński carpet through a point

Source: David Hume, https://mathoverflow.net/questions/306651 (CC BY-SA).
Formalization credit: @brownjasonlee.

We take the supremum over the full closed square and the infimum over all
nonzero direction vectors, including the vertical direction. The product
metric is the sup metric on the plane, bi-Lipschitz equivalent to the
Euclidean metric. The simultaneous ternary coding permits both expansions
at endpoints. At each level it retains the eight noncentral subsquares.

The unrestricted supremum lies between log_3(2) and log_3(8/3). At every
interior point every line satisfies the lower bound. After discarding a
planar Lebesgue null set the upper bound improves to log_3((293/180)^2),
strictly below log_3(8/3). Manning–Simon and Liu–Xi–Zhao study fixed-slope
slices for typical intercepts. The unrestricted upper bound here instead
averages directions separately at each fixed point.
-/

namespace OMA.S_mo_306651
noncomputable section
section
open Set Real

abbrev Point := ℝ × ℝ

def carpet : Set Point := {z | ∃ a b : ℕ → Fin 3,
    ofDigits a = z.1 ∧ ofDigits b = z.2 ∧ ∀ m, a m ≠ 1 ∨ b m ≠ 1}

def line (z v : Point) : Set Point := {p | ∃ t : ℝ,
    p.1=z.1+t*v.1 ∧ p.2=z.2+t*v.2}
end

section
open Set Real
open scoped ENNReal NNReal

def exponent : ℝ≥0 := ⟨log 2 / log 3, by positivity⟩
end

section
open Set Real Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

def radialExp : ℝ≥0 := ⟨logb 3 (8/3), (logb_pos (by norm_num) (by norm_num)).le⟩
end

section
open Set Real MeasureTheory Filter
open scoped ENNReal NNReal Topology

def smallest (z : Point) : ℝ≥0∞ :=
  ⨅ v : {v : Point // v ≠ 0}, dimH (carpet ∩ line z v.val)

def worst : ℝ≥0∞ :=
  ⨆ z : {z : Point // z ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1}, smallest z.val
end

section
open Set Real MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

def vertExp : ℝ≥0 := ⟨logb 3 ((293/180:ℝ)^2), (logb_pos (by norm_num) (by norm_num)).le⟩
end

open Set MeasureTheory
open scoped ENNReal
theorem main : ((exponent : ℝ≥0∞) ≤ worst ∧ worst ≤ radialExp) ∧
    (∀ z ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, (exponent : ℝ≥0∞) ≤ smallest z) ∧
    (∀ᵐ z : Point, smallest z ≤ vertExp) ∧ vertExp < radialExp := by
  sorry

end
end OMA.S_mo_306651
