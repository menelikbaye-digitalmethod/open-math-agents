import Mathlib
/-! # When is maximal analytic continuation a Zariski open set?
https://mathoverflow.net/questions/423123

A section is recorded by its three fiber coordinates (its base coordinate is the identity).
Use the smooth hypersurface c = 0. A nonempty Zariski open in the punctured affine line
has finite complement there. -/
namespace OMA.S_mo_423123
open Set
abbrev Fiber := ℂ × ℂ × ℂ
def star : Set ℂ := {0}ᶜ
def Ext (U : Set ℂ) (f : ℂ → Fiber) (V : Set ℂ) : Prop :=
  IsOpen V ∧ U ⊆ V ∧ V ⊆ star ∧ ∃ g : ℂ → Fiber, AnalyticOnNhd ℂ g V ∧ (∀ z ∈ V, (g z).2.2 = 0) ∧ EqOn g f U

theorem main : ∃ (U : Set ℂ) (f : ℂ → Fiber), U.Nonempty ∧ IsConnected U ∧ Ext U f U ∧
    (¬ ∃ V, Ext U f V ∧ ∀ W, Ext U f W → W ⊆ V) ∧
    (¬ ∃ V, Ext U f V ∧ (star \ V).Finite) := by sorry
end OMA.S_mo_423123
