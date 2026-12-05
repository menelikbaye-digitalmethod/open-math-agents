import Mathlib
/-! # Tangent developable surface in ℝ³
A sufficient global parametrization criterion. https://mathoverflow.net/questions/159276 -/
namespace OMA.S_mo_159276
open scoped ContDiff
abbrev V := Fin 3 → ℝ
noncomputable def tangent (c : ℝ → V) (p : ℝ × ℝ) := c p.1 + p.2 • deriv c p.1
def surface (c : ℝ → V) : Set V := Set.range (tangent c) \ Set.range c
/-- Global regular surface patch: a smooth regular parametrization on an open plane domain, homeomorphic onto the given subset. -/
def RegularPatch (S : Set V) : Prop := ∃ (U : Set (ℝ × ℝ)) (f : ℝ × ℝ → V), IsOpen U ∧ f '' U = S ∧ Topology.IsEmbedding (fun p : U => f p.val) ∧ ContDiffOn ℝ ∞ f U ∧ ∀ p ∈ U, Function.Injective (fderiv ℝ f p)
theorem main : ∀ (c : ℝ → V), ContDiff ℝ ∞ c → Topology.IsEmbedding c → (∀ s, deriv c s ≠ 0) → IsClosed (Set.range c) → (∀ s a b : ℝ, a • deriv c s + b • deriv (deriv c) s = 0 → a = 0 ∧ b = 0) → Topology.IsEmbedding (fun p : (tangent c ⁻¹' (Set.range c)ᶜ) => tangent c p.val) → RegularPatch (surface c) := by sorry
end OMA.S_mo_159276
