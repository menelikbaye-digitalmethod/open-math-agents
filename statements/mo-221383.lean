import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Endpoint map openness and a controllable system with a local trap

Source: https://mathoverflow.net/questions/221383

The first assertion is a general principle. If the endpoint map sends every
neighborhood of a control to a neighborhood of its endpoint, any control-local
maximum is an endpoint-local maximum. The condition is stronger than global
controllability.

The second assertion concerns the smooth control-affine system
x'=u, y'=x^2+x^3 from (0,0) at time zero. At time one, affine controls from any initial state reach
every endpoint. The terminal objective 1/(1+x^2+(y+1)^2) has unique maximum
at (0,-1), but the zero control is a suboptimal local maximum in the
uniform control topology. This example concerns the general control
question, with no specialization to a quantum system.
-/

namespace OMA.S_mo_221383

open MeasureTheory

noncomputable def position (u : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in 0..t, u s

def climb (x : ℝ) : ℝ := x ^ 2 + x ^ 3

noncomputable def altitude (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in 0..t, climb (position u s)

noncomputable def endpoint (u : ℝ → ℝ) : ℝ × ℝ := (position u 1, altitude u 1)

noncomputable def endpointFrom (x0 y0 : ℝ) (u : ℝ → ℝ) : ℝ × ℝ :=
  (x0 + position u 1, y0 + ∫ s in (0 : ℝ)..1, climb (x0 + position u s))

noncomputable def objective (x y : ℝ) : ℝ := 1 / (1 + x ^ 2 + (y + 1) ^ 2)

def affineControl (a b t : ℝ) : ℝ := b + a * (1 - 2 * t)

theorem main :
    (∀ {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
      (F : A → B) (J : B → ℝ) (u : A),
      (∀ s : Set A, s ∈ nhds u → F '' s ∈ nhds (F u)) →
      {v | J (F v) ≤ J (F u)} ∈ nhds u → {z | J z ≤ J (F u)} ∈ nhds (F u)) ∧
    (∀ u : ℝ → ℝ, Continuous u → ∀ t : ℝ,
      HasDerivAt (position u) (u t) t ∧
      HasDerivAt (altitude u) (climb (position u t)) t) ∧
    (∀ x0 y0 X Y : ℝ, ∃ a b : ℝ, endpointFrom x0 y0 (affineControl a b) = (X, Y)) ∧
    (∀ x y : ℝ, objective x y ≤ 1 ∧ (objective x y = 1 ↔ x = 0 ∧ y = -1)) ∧
    (∀ x y r : ℝ, ¬ (x = 0 ∧ y = -1) → 0 ≤ r → r < 1 →
      objective x y < objective (r * x) (r * (y + 1) - 1)) ∧
    (objective (endpoint (fun _ => 0)).1 (endpoint (fun _ => 0)).2 = 1 / 2) ∧
    (∀ u : ℝ → ℝ, Continuous u → (∀ t ∈ Set.Icc 0 1, -1 ≤ u t) →
      objective (endpoint u).1 (endpoint u).2 ≤ objective (endpoint (fun _ => 0)).1 (endpoint (fun _ => 0)).2) := by
  sorry

end OMA.S_mo_221383
