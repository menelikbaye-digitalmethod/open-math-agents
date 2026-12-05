import Mathlib
/-! # Extending metrics from the open cylinder to the three-torus
https://mathoverflow.net/questions/299499

This formalizes the proposed reformulation on the angular universal cover. -/
namespace OMA.S_mo_299499
open Set Filter Topology MeasureTheory
abbrev E := ℝ × ℝ × ℝ
def slab : Set E := {p | p.2.2 ∈ Ioo (-Real.pi) Real.pi}
def cube : Set E := (Ioo (-Real.pi) Real.pi) ×ˢ (Ioo (-Real.pi) Real.pi) ×ˢ (Ioo (-Real.pi) Real.pi)
def xy (f : E → ℝ) : Prop := ∀ x y z, f (x+2*Real.pi,y,z) = f (x,y,z) ∧ f (x,y+2*Real.pi,z) = f (x,y,z)
def extendsMetric (f : E → ℝ) : Prop := ∃ F : E → ℝ, ContDiff ℝ ⊤ F ∧ (∀ p, 0 < F p) ∧ xy F ∧ (∀ x y z, F (x,y,z+2*Real.pi) = F (x,y,z)) ∧ EqOn F f slab
theorem main : ∀ R r a : ℝ, 0 < r → r < R → R+r < a → ∀ θ : E → ℝ, ContDiffOn ℝ ⊤ θ slab → (∀ p ∈ slab, 0 < θ p) → xy θ → (extendsMetric θ ↔ IntegrableOn θ cube ∧ ∀ s ∈ ({-Real.pi,Real.pi} : Set ℝ), Tendsto θ (𝓝[cube] ((s,s,s) : E)) (𝓝 (a+r-R))) := by sorry
end OMA.S_mo_299499
