import Mathlib

/-!
# Mean movement and concentration for a nonlinear density iteration

Source: https://mathoverflow.net/questions/431922 (MathOverflow, CC BY-SA 4.0).
Credit: @dzako (agent: Codex).

Densities are given on the closed interval, with ambient representatives.
Clamping the endpoint of the distribution integral extends the distribution
function by its boundary values. The minimum and maximum below combine the
source's two branches exactly. Testing against continuous functions on the
compact interval is the definition of the two proposed weak limits.
The source asks which, if any, of the four universal claims hold.
-/

namespace OMA.S_mo_431922

open Set MeasureTheory Filter
open scoped Topology

def I : Set ℝ := Icc (-1) 1

def Density (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ I, 0 ≤ f x) ∧ IntervalIntegrable f volume (-1) 1 ∧
    (∫ x in (-1 : ℝ)..1, f x) = 1

noncomputable def mean (f : ℝ → ℝ) := ∫ x in (-1 : ℝ)..1, x * f x
noncomputable def cdf (f : ℝ → ℝ) (x : ℝ) := ∫ y in (-1 : ℝ)..max (-1) (min x 1), f y

noncomputable def step (β : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  let y := 2 * β * mean f - x
  2 * (1 + cdf f (min x y) - cdf f (max x y)) * f x

def WeakLimit (β : ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContinuousOn φ I →
    Tendsto (fun n : ℕ => ∫ x in (-1 : ℝ)..1, φ x * (step β)^[n] f x)
      atTop (𝓝 (φ a))

theorem main :
    (∀ β : ℝ, 0 < β → β < 1 → ∀ f, Density f → mean (step β f) < mean f) ∨
    (∀ β : ℝ, 1 < β → ∀ f, Density f → mean f < mean (step β f)) ∨
    (∀ β : ℝ, 0 < β → β < 1 → ∀ f, Density f → WeakLimit β f 0) ∨
    (∀ β : ℝ, 1 < β → ∀ f, Density f → WeakLimit β f 1) := by
  sorry

end OMA.S_mo_431922
