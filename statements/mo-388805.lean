import Mathlib

/-!
# Subdifferentiability can be dense and null on a compact convex Banach-space domain

Source: e.lipnowski, https://mathoverflow.net/questions/388805 (CC BY-SA 4.0).
The density theorem mentioned in the question is due to A. Brøndsted and
R. T. Rockafellar, Proc. Amer. Math. Soc. 16 (1965), 605–611.
Formalization: @thomasharvey94.

In real ℓ¹ take a positive box of widths 2⁻ⁿ/(n+1). On the box the objective
is the sum of the coordinates weighted by n+1, and it is +∞ elsewhere.
The set of subdifferentiability points is exactly the finitely supported
part of the box. It is dense and has measure zero for the full-support
product of the uniform measures on the coordinate intervals.
-/

namespace OMA.S_mo_388805
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

abbrev E := lp (fun _:ℕ=>ℝ) 1
abbrev UnitI := Icc (0:ℝ) 1
abbrev Cube := ℕ→UnitI
noncomputable instance : MeasurableSpace E := borel E
instance : BorelSpace E := ⟨rfl⟩

noncomputable def weight (n:ℕ) : ℝ := (1/2:ℝ)^n
noncomputable def width (n:ℕ) : ℝ := weight n/(n+1)
noncomputable def coord (n:ℕ) : E→L[ℝ]ℝ := lp.evalCLM ℝ (fun _:ℕ=>ℝ) 1 n
noncomputable def axis (n:ℕ) : ℝ→L[ℝ]E := lp.singleContinuousLinearMap ℝ (fun _:ℕ=>ℝ) 1 n
noncomputable def point (u:Cube) : E := ∑' n, axis n (width n*(u n:ℝ))
noncomputable def cost (u:Cube) : ℝ := ∑' n,weight n*(u n:ℝ)
noncomputable def value (x:E) : ℝ := ∑' n:ℕ,((n:ℝ)+1)*x n
def box : Set E := range point

def EventuallyZero (x:E) : Prop := ∃ N:ℕ,∀ n≥N, x n=0

noncomputable def energy (x:E) : WithTop ℝ := by
  classical
  exact if x∈box then (value x:WithTop ℝ) else ⊤

def SubdifferentiableAt (x:E) : Prop :=
  ∃ r:ℝ, energy x=(r:WithTop ℝ) ∧ ∃ L:E→L[ℝ]ℝ,
    ∀ y, ((r+L (y-x):ℝ):WithTop ℝ)≤energy y

noncomputable def cubeLaw : Measure Cube := Measure.infinitePi (fun _:ℕ=>(volume:Measure UnitI))
noncomputable def boxLaw : Measure E := cubeLaw.map point

theorem main : box.Nonempty ∧ IsCompact box ∧ (∀ x:E, energy x≠⊤ ↔ x∈box) ∧
  LowerSemicontinuous energy ∧ Convex ℝ {p:E×ℝ|energy p.1≤(p.2:WithTop ℝ)} ∧
  (∀ x:E, SubdifferentiableAt x ↔ x∈box ∧ EventuallyZero x) ∧
  box ⊆ closure {x:E|SubdifferentiableAt x} ∧
  IsProbabilityMeasure boxLaw ∧ boxLaw box=1 ∧
  (∀ U:Set E, IsOpen U → (U∩box).Nonempty → 0<boxLaw U) ∧
  boxLaw {x:E|SubdifferentiableAt x}=0 := by
  sorry

end OMA.S_mo_388805
