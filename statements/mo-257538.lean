import Mathlib

/-!
# A positive-coefficient power series on a compact smooth arc

Source: https://mathoverflow.net/questions/257538, by Raphael B.
Credit: @strickvl

The series consists of the monomials x*y^(k+1), all with coefficient one.
The real curve gamma on [0,1] is smoothly embedded and regular. It meets
the boundary of absolute convergence only at its final endpoint.
-/

namespace OMA.S_mo_257538
open Set Filter
open scoped ContDiff Topology

namespace PowerCurve

open scoped ContDiff Topology
open Filter
open Set

noncomputable def eta (t : ℝ) : ℝ := Real.smoothTransition (4*t-1)
noncomputable def gamma (t : ℝ) : ℝ × ℝ := (1-t,t*eta t)

end PowerCurve

namespace PowerSeriesEdge

def term (x y : ℝ) (k : ℕ) := x*y^(k+1)

noncomputable def value (x y : ℝ) := ∑' k, term x y k

def absDomain : Set (ℝ × ℝ) := {z | Summable (fun k => |term z.1 z.2 k|)}

end PowerSeriesEdge

open PowerCurve PowerSeriesEdge

noncomputable def along (t : ℝ) := value (gamma t).1 (gamma t).2

theorem main :
    (∀ (f : ℕ → (Icc (0:ℝ) 1) → ℝ), (∀ k, Continuous (f k)) →
      (∀ k x, 0 ≤ f k x) → (∀ x, Summable fun k => f k x) →
      LowerSemicontinuous (fun x => ∑' k, f k x)) ∧
    ContDiff ℝ ∞ gamma ∧ Topology.IsEmbedding gamma ∧ (∀ t, deriv gamma t ≠ 0) ∧
    gamma 0 = (1,0) ∧ gamma 1 = (0,1) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, (gamma t).1 ∈ Ico 0 1 ∧ (gamma t).2 ∈ Ico 0 1) ∧
    (∀ t ∈ Icc (0:ℝ) 1, gamma t ∈ absDomain ∧ 0 ≤ along t ∧ along t < 1) ∧
    (∀ t ∈ Ico (0:ℝ) 1, gamma t ∈ interior absDomain) ∧ gamma 1 ∉ interior absDomain ∧
    (∀ t ∈ Icc (0:ℝ) (1/4), along t = 0) ∧
    (∀ t ∈ Ico (1/2:ℝ) 1, along t = t) ∧ along 1 = 0 ∧
    Tendsto along (𝓝[<] 1) (𝓝 1) ∧ ¬ContinuousWithinAt along (Icc 0 1) 1 := by
  sorry

end OMA.S_mo_257538
