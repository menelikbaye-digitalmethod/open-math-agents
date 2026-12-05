import Mathlib
/-! # What is the generator of the heat semigroup on non-complete manifolds?
https://mathoverflow.net/questions/303308

A negative answer to the question the author explicitly offers as a sufficient
alternative: a null complement need not preserve the heat integral operator.
Take the complete Euclidean line and its open subset U = ℝ \ {0}. For every
positive time the minimal heat kernel on U sends the L² function 1_[1,2] to zero
on the negative ray, whereas the Euclidean Gaussian gives a strictly positive
value there. Thus this is an operator difference, not merely a difference at
exceptional points. The statement assumes the minimal fundamental solution as
the source does; it does not undertake a construction of heat kernels.

`Fundamental` spells out positivity, the classical equation ∂t k = ∂x² k,
and delta initial data. The derivative witnesses ensure that the derivatives in
the equation actually exist. `Minimal` is minimality among all nonnegative
fundamental solutions; the heat semigroup is characterized by this property,
not added as an axiom to the proof. No semigroup identity is needed for the
component-separation argument.
-/
namespace OMA.S_mo_303308
open MeasureTheory Set Filter
open scoped Topology
abbrev U : Set ℝ := {0}ᶜ
noncomputable def free (t x y : ℝ) := Real.exp (-(x-y)^2/(4*t)) / Real.sqrt (4*Real.pi*t)
abbrev Kernel := ℝ → ℝ → ℝ → ℝ
/-- The classical heat equation in one Euclidean dimension. -/
def HeatEquation (k : Kernel) : Prop := ∀ t > 0, ∀ x ∈ U, ∀ y ∈ U,
 deriv (fun s => k s x y) t = deriv (deriv (fun z => k t z y)) x
/-- Nonnegative fundamental solutions, with existing derivatives and delta initial data. -/
def Fundamental (k : Kernel) : Prop :=
 (∀ t > 0, ∀ x ∈ U, ∀ y ∈ U, 0 ≤ k t x y) ∧
 (∀ t > 0, ∀ x ∈ U, ∀ y ∈ U, ∃ a b : ℝ,
 HasDerivAt (fun s => k s x y) b t ∧ HasDerivAt (fun z => k t z y) a x ∧
 HasDerivAt (deriv (fun z => k t z y)) b x) ∧
 (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U → ∀ y ∈ U,
 Tendsto (fun t => ∫ x in U, k t x y * f x) (𝓝[>] 0) (𝓝 (f y))) ∧ HeatEquation k
/-- The minimal nonnegative fundamental solution on the punctured line. -/
def Minimal (k : Kernel) := Fundamental k ∧ ∀ h, Fundamental h → ∀ t > 0, ∀ x ∈ U, ∀ y ∈ U, k t x y ≤ h t x y
/-- Null complement does not imply equality of the heat integral operators. -/
theorem main : volume Uᶜ = 0 ∧ ∀ k, Minimal k → ∀ t > 0, ∀ x < 0,
 (∫ y in Icc (1:ℝ) 2, k t x y) < ∫ y in Icc (1:ℝ) 2, free t x y := by sorry
end OMA.S_mo_303308
